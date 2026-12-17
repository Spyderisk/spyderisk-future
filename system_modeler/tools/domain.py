#!/usr/bin/env python3
"""A domain folder, and the workspace that is pinned to it.

A domain folder holds manifest.txt, the two parts of the domain model, and
generation_rules/.  The structural part declares the asset classes and the
relationships between them; the causal part declares everything that can happen
to them, and is stated over the structural part.  The structural stage reads the
structural part only; the causal stage reads both.

A workspace holds workspace.txt, which names its domain folder and, for each
part, the fingerprint of that part when the workspace was linked to it.  A part
is the model file of a stage and the rules of that stage, so a change to the
causal part leaves the structural fingerprint, and the structural model
generated under it, as they were.

As a program (used by pipeline.sh):

  domain.py init  WORKSPACE --domain DIR   write WORKSPACE/workspace.txt
  domain.py check WORKSPACE STAGE          verify the fingerprints STAGE depends on; print the domain dir
  domain.py models WORKSPACE STAGE         the domain model files STAGE reads, one per line
  domain.py haskell WORKSPACE STAGE        the Haskell files STAGE reads, one per line, if its manifest names them

STAGE is structural, causal, annotate or likelihood.  The last two read the whole
domain model.
"""

from __future__ import annotations

import argparse
import hashlib
import sys
from pathlib import Path

DOMAIN_HEADER = "spyderisk-domain 1"
WORKSPACE_HEADER = "spyderisk-workspace 1"
STAGES = ("structural", "causal")
# The parts a stage depends on.  The causal part is stated over the structural
# one, so the causal stage depends on both.
DEPENDS = {"structural": ("structural",),
           "causal": ("structural", "causal"),
           "annotate": ("structural", "causal"),
           "likelihood": ("structural", "causal")}


class Domain:
    """A domain folder: the model file of each part and its rules, in order."""

    def __init__(self, folder: Path):
        self.folder = Path(folder).resolve()
        self.manifest = self.folder / "manifest.txt"
        self.rules_dir = self.folder / "generation_rules"
        if not self.manifest.is_file():
            sys.exit(f"domain folder {self.folder}: manifest.txt not found")
        lines = [ln.split("#", 1)[0].split() for ln in
                 self.manifest.read_text(encoding="utf-8").splitlines()]
        lines = [ln for ln in lines if ln]
        if not lines or " ".join(lines[0]) != DOMAIN_HEADER:
            sys.exit(f"{self.manifest}: first line must be '{DOMAIN_HEADER}'")
        self.name = self.folder.name
        self.rules: dict[str, list[str]] = {s: [] for s in STAGES}
        self.models: dict[str, Path] = {}
        self.haskell: dict[str, Path] = {}
        for ln in lines[1:]:
            key, rest = ln[0], ln[1:]
            if key == "name" and len(rest) == 1:
                self.name = rest[0]
            elif key in STAGES and len(rest) == 1:
                self.rules[key].append(rest[0])
            elif key == "model" and len(rest) == 2 and rest[0] in STAGES \
                    and rest[0] not in self.models:
                self.models[rest[0]] = self.folder / rest[1]
                if not self.models[rest[0]].is_file():
                    sys.exit(f"{self.manifest}: model file {rest[1]} not found")
            elif key == "haskell" and len(rest) == 2 and rest[0] in STAGES \
                    and rest[0] not in self.haskell:
                self.haskell[rest[0]] = self.folder / rest[1]
                if not self.haskell[rest[0]].is_file():
                    sys.exit(f"{self.manifest}: haskell file {rest[1]} not found")
            else:
                sys.exit(f"{self.manifest}: cannot read line: {' '.join(ln)}")
        for s in STAGES:
            if s not in self.models:
                sys.exit(f"{self.manifest}: no 'model {s} FILE' line")
            for r in self.rules[s]:
                if not (self.rules_dir / r).is_file():
                    sys.exit(f"{self.manifest}: rule {r} is not in {self.rules_dir}")

    def rule_paths(self, stage: str) -> list[Path]:
        return [self.rules_dir / r for r in self.rules[stage]]

    def unlisted(self) -> list[str]:
        named = {r for s in STAGES for r in self.rules[s]}
        return sorted(p.name for p in self.rules_dir.glob("*.ttl") if p.name not in named)

    def model_paths(self, stage: str) -> list[Path]:
        """The domain model files a stage reads: its own part, and the parts it is stated over."""
        return [self.models[p] for p in DEPENDS[stage]]

    def haskell_paths(self, stage: str) -> list[Path]:
        """The Haskell files the Haskell engine reads for a stage: one for each part it depends on."""
        missing = [p for p in DEPENDS[stage] if p not in self.haskell]
        if missing:
            sys.exit(f"the domain model {self.name} has no 'haskell {missing[0]} FILE' line in its "
                     f"manifest, so the Haskell engine cannot run it")
        return [self.haskell[p] for p in DEPENDS[stage]]

    def part_files(self, part: str) -> list[Path]:
        """The files a part is made of, in a fixed order: its model file, its Haskell
        tables if it has them, then its rules."""
        return [self.models[part]] + ([self.haskell[part]] if part in self.haskell else []) \
            + self.rule_paths(part)

    def part_fingerprint(self, part: str) -> str:
        h = hashlib.sha256()
        for p in self.part_files(part):
            h.update(p.relative_to(self.folder).as_posix().encode() + b"\0")
            h.update(hashlib.sha256(p.read_bytes()).digest())
        return "sha256:" + h.hexdigest()

    def pins(self) -> dict[str, str]:
        """Every fingerprint a workspace records, by the name of its workspace.txt line."""
        return {f"fingerprint-{p}": self.part_fingerprint(p) for p in STAGES}


def read_workspace(ws: Path) -> tuple[Path, dict[str, str]]:
    f = ws / "workspace.txt"
    if not f.is_file():
        sys.exit(f"{ws} is not a workspace: no workspace.txt "
                 f"(create one with: pipeline.sh init {ws} --domain DIR)")
    fields: dict[str, str] = {}
    lines = [ln for ln in f.read_text(encoding="utf-8").splitlines()
             if ln.strip() and not ln.lstrip().startswith("#")]
    if not lines or lines[0].strip() != WORKSPACE_HEADER:
        sys.exit(f"{f}: first line must be '{WORKSPACE_HEADER}'")
    for ln in lines[1:]:
        k, _, v = ln.strip().partition(" ")
        fields[k] = v.strip()
    if "domain" not in fields:
        sys.exit(f"{f}: no 'domain' line")
    d = Path(fields["domain"])
    return (d if d.is_absolute() else (ws / d)).resolve(), fields


def check(ws: Path, stage: str) -> Domain:
    """The workspace's domain, if the parts `stage` depends on are the versions the workspace was linked to."""
    folder, fields = read_workspace(ws)
    dom = Domain(folder)
    now = dom.pins()
    wanted = [f"fingerprint-{p}" for p in DEPENDS[stage]]
    for k in wanted:
        if k not in fields:
            sys.exit(f"{ws}/workspace.txt: no '{k}' line")
        if now[k] != fields[k]:
            part = k.removeprefix("fingerprint-")
            sys.exit(f"{ws}: the {part} part of its domain model {folder} has changed since the "
                     f"workspace was linked to it ({fields[k][:19]}… then, {now[k][:19]}… now).\n"
                     f"A workspace is used with one version of its domain model only.")
    return dom


def init(ws: Path, domain: Path) -> None:
    dom = Domain(domain)
    ws.mkdir(parents=True, exist_ok=True)
    f = ws / "workspace.txt"
    if f.exists():
        sys.exit(f"{f} exists: a workspace is linked to its domain model once")
    try:
        ref = dom.folder.relative_to(ws.resolve())
    except ValueError:
        import os
        ref = Path(os.path.relpath(dom.folder, ws.resolve()))
    pins = "".join(f"{k:<24}{v}\n" for k, v in dom.pins().items())
    f.write_text(f"{WORKSPACE_HEADER}\ndomain                  {ref}\n{pins}", encoding="utf-8")
    print(f"{f}: linked to domain model {dom.name}")


def main(argv=None) -> None:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawTextHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    a = sub.add_parser("init"); a.add_argument("workspace", type=Path)
    a.add_argument("--domain", type=Path, required=True)
    for name in ("check", "models", "haskell"):
        c = sub.add_parser(name); c.add_argument("workspace", type=Path)
        c.add_argument("stage", choices=tuple(DEPENDS))
    args = ap.parse_args(argv)
    if args.cmd == "init":
        init(args.workspace, args.domain)
    elif args.cmd == "haskell":
        dom = check(args.workspace, args.stage)
        print("\n".join(str(p) for p in dom.haskell_paths(args.stage)))
    elif args.cmd == "models":
        dom = check(args.workspace, args.stage)
        print("\n".join(str(p) for p in dom.model_paths(args.stage)))
    else:
        print(check(args.workspace, args.stage).folder)


if __name__ == "__main__":
    main()
