#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
# Verification script for DipolarFluid (Paper: Dipolar Quantum Droplets and Supersolids Obey
# Five Exact 3D Laws, No Trial Shape Needed, version 1).
set -euo pipefail

project_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
forbidden='sorry|admit|sorryAx|native_decide|implemented_by|extern|unsafe|debug[.]skipKernelTC|csimp'

scan_sources() {
    local source_dir=$1 status=0 failed=0
    # Scan all Lean files except RegistryChallenge.lean (which holds the intentional sorry stubs)
    (cd "$source_dir" && rg --hidden --no-ignore -n -w --glob '*.lean' \
        --glob '!.lake/**' --glob '!.git/**' --glob '!versions/**' \
        --glob '!RegistryChallenge.lean' "$forbidden" .) || status=$?
    if (( status == 0 )); then
        echo 'ERROR: proof hole or forbidden proof construct in local Lean sources.' >&2
        failed=1
    elif (( status != 1 )); then
        return "$status"
    fi
    # Check RegistryChallenge.lean for forbidden constructs other than sorry
    status=0
    (cd "$source_dir" && rg -n -w "${forbidden#sorry|}" RegistryChallenge.lean) || status=$?
    if (( status == 0 )); then
        echo 'ERROR: forbidden proof construct in RegistryChallenge.lean.' >&2
        failed=1
    elif (( status != 1 )); then
        return "$status"
    fi
    # Zero custom axioms anywhere in the project
    status=0
    (cd "$source_dir" && rg --hidden --no-ignore -n -w --glob '*.lean' \
        --glob '!.lake/**' --glob '!.git/**' --glob '!versions/**' '^\s*(private\s+)?axiom\b' .) || status=$?
    if (( status == 0 )); then
        echo 'ERROR: custom axiom declaration found in Lean sources.' >&2
        failed=1
    elif (( status != 1 )); then
        return "$status"
    fi
    return "$failed"
}

cd "$project_dir"
scan_sources .
lake build DipolarFluid RegistrySolution
lake env lean PrintAxioms.lean
echo 'PASS: project builds; source policy passes; zero custom axioms and zero proof holes.'
