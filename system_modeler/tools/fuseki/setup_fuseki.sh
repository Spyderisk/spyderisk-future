#!/usr/bin/env bash
# Download Apache Jena Fuseki into this directory, verifying its SHA-512.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
V="${FUSEKI_VERSION:-6.2.0}"
[ -x "apache-jena-fuseki-$V/fuseki-server" ] && exit 0
T="apache-jena-fuseki-$V.tar.gz"
curl -sSLO "https://dlcdn.apache.org/jena/binaries/$T" || \
  curl -sSLO "https://archive.apache.org/dist/jena/binaries/$T"
curl -sSL "https://downloads.apache.org/jena/binaries/$T.sha512" \
  || curl -sSL "https://archive.apache.org/dist/jena/binaries/$T.sha512" > "$T.sha512"
sha512sum -c "$T.sha512"
tar xzf "$T" && rm -f "$T" "$T.sha512"
