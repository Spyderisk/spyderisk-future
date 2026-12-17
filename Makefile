# Spyderisk — build and documentation.
#
#   make build        compile the library and every executable
#   make test         run the specification suite
#   make doc          generate the API documentation into doc/
#   make doc-open     generate it and open the title page in a browser
#   make doc-coverage report per-module documentation coverage, worst first
#   make clean-doc    remove doc/
#   make clean        remove doc/ and dist-newstyle/
#
# The documentation is generated from the Haddock comments under modules/
# and cannot diverge from the code.  Its only hand-written part is the title
# page, doc-src/prologue.md, and `make doc` checks that against the module list
# before it will build.
#
# Haddock is followed by doc-src/DocInline.hs, which folds each declaration's
# source into that declaration's own entry: the `Source` link becomes a
# disclosure holding the definition, with every name in it linked to that
# name's documentation.
#
# `make doc` empties doc/ first.  Haddock rewrites every page from one
# invocation anyway, so nothing is lost -- but it does not delete, and a
# renamed module would otherwise leave its old page behind for ever.

CABAL   ?= cabal
BROWSER ?= xdg-open

DOCDIR  := doc
PKG     := spyderisk
VERSION := $(shell sed -n 's/^version:[[:space:]]*//p' $(PKG).cabal)

# Rendered by MathJax, so \( \) and \[ \] in Haddock comments become notation.
# Override to a vendored copy for an air-gapped build:
#   make doc MATHJAX=assets/tex-mml-chtml.js
MATHJAX ?= https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-mml-chtml.js

# Every module named in spyderisk.cabal, as a file path.  Derived, not listed,
# so a new module joins the documentation as soon as the build knows about it.
DOC_SOURCES := $(shell ./doc-src/sources.sh)

# GHC needs to be told where the source trees are and which language edition
# they are written in; these mirror spyderisk.cabal.
GHC_OPTS := $(addprefix --optghc=-i,modules/core/src modules/core/test modules/testkit/src \
              modules/turtle/src modules/turtle/test modules/loader/src modules/loader/test) \
            --optghc=-XGHC2021

HADDOCK_FLAGS := \
	--html \
	--hyperlinked-source \
	--quickjump \
	--mathjax=$(MATHJAX) \
	--title="Spyderisk $(VERSION) — code and specification" \
	--package-name=$(PKG) \
	--package-version=$(VERSION) \
	--prologue=doc-src/prologue.md \
	--odir=$(DOCDIR)

.PHONY: all build test bench demo examples doc doc-open doc-coverage clean-doc clean

all: build

build:
	$(CABAL) build --enable-tests all

test:
	@./doc-src/check-layers.sh
	@./doc-src/check-layers-selftest.sh
	$(CABAL) test

bench:
	$(CABAL) run -v0 spyderisk-bench

demo:
	$(CABAL) run -v0 spyderisk-demo

examples:
	$(CABAL) run -v0 spyderisk-examples

doc: $(DOCDIR)/index.html

# Haddock runs as a GHC frontend, so it needs the same package environment the
# compiler has: `cabal exec` supplies it, and the prior build supplies the
# dependencies.  One invocation covers every module's src/ and test/ together, which is what
# makes a link from a law to the test that checks it a real hyperlink.
$(DOCDIR)/index.html: $(DOC_SOURCES) doc-src/prologue.md doc-src/DocInline.hs $(PKG).cabal
	@./doc-src/check-index.sh
	@$(CABAL) build -v0 --enable-tests all
	@rm -rf $(DOCDIR)
	@mkdir -p $(DOCDIR)
	@$(CABAL) exec -v0 -- haddock \
		$(HADDOCK_FLAGS) \
		$$(./doc-src/interfaces.sh) \
		$(GHC_OPTS) \
		$(DOC_SOURCES) \
		2>&1 | tee $(DOCDIR)/build.log | grep -E '^ *[0-9]+%|^Warning' || true
	@$(CABAL) run -v0 spyderisk-doc-inline -- $(DOCDIR)
	@echo
	@echo "documentation written to $(DOCDIR)/index.html"
	@echo "undocumented exports and unresolved links: $(DOCDIR)/build.log"

doc-open: doc
	@$(BROWSER) $(DOCDIR)/index.html

# Worst-covered modules first: the work queue for documenting the code.
doc-coverage: doc
	@grep -E '^ *[0-9]+% ' $(DOCDIR)/build.log | sort -n
	@echo
	@echo "modules at 100%: $$(grep -cE '^ *100% ' $(DOCDIR)/build.log) of $$(grep -cE '^ *[0-9]+% ' $(DOCDIR)/build.log)"
	@echo "unresolved identifier links: $$(grep -c 'out of scope' $(DOCDIR)/build.log)  (must be 0)"
	@echo "ambiguous identifier links:  $$(grep -c 'is ambiguous' $(DOCDIR)/build.log)  (a type and its constructor share a name; Haddock links the type, which is what is meant)"

clean-doc:
	rm -rf $(DOCDIR)

clean: clean-doc
	$(CABAL) clean
