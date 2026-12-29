#!/usr/bin/env bash
# From the repository root: bash verification/check.sh [core|all|MODULE]
set -euo pipefail
cd "$(dirname "$0")"
profile="${1:-core}"
imports=$(python3 checks/verify.py "$profile" --imports)

# Elan respects lean-toolchain. On fresh x86-64 Linux machines the pinned
# official release can also be used without installing a package manager.
if ! command -v lake >/dev/null; then
    if [[ "$(uname -sm)" != 'Linux x86_64' ]]; then
        echo 'Install elan for this platform and run again.' >&2
        exit 1
    fi
    release=lean-4.19.0-linux
    if [[ ! -x ".lake/$release/bin/lake" ]]; then
        mkdir -p .lake
        tmp=$(mktemp -d .lake/install.XXXXXX)
        trap 'rm -rf "$tmp"' EXIT
        curl --fail --location --retry 3 --silent --show-error \
          "https://github.com/leanprover/lean4/releases/download/v4.19.0/$release.tar.zst" \
          -o "$tmp/lean.tar.zst"
        echo "6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe  $tmp/lean.tar.zst" | sha256sum -c -
        tar --zstd -xf "$tmp/lean.tar.zst" -C "$tmp"
        mv "$tmp/$release" .lake/
    fi
    export PATH="$PWD/.lake/$release/bin:$PATH"
fi
lean --version | grep -F 'version 4.19.0,'
# The arguments are module names from the checked source inventory.
read -ra modules <<< "$imports"
lake exe cache get "${modules[@]}"
lake env python3 checks/verify.py "$profile"
