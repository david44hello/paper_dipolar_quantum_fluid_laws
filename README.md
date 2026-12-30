# Dipolar Quantum Droplets and Supersolids Obey Five Exact 3D Laws, No Trial Shape Needed

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/DBZZM.MMWCZ  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25763138  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25763137

## Abstract

Magnetic atoms attract each other head to tail and repel each other side by side. Quantum gases of such atoms form self-bound droplets, density-modulated supersolids, and flat condensates that resist collapse, and many explanations of these states assume a Gaussian trial shape or small ripples. We prove five laws that need no trial shape. They hold for the standard energy functional of these gases, the three-dimensional extended Gross–Pitaevskii functional, with the Lee–Huang–Yang term for quantum fluctuations where stated. (1) With quantum fluctuations, less than one third of the kinetic energy of every free droplet that minimizes the energy lies along the dipole axis, and a droplet needs an explicit minimum number of atoms. As the ratio $`\varepsilon_{\mathrm{dd}}`$ of dipolar to contact strength decreases to $1$, the critical atom number, at fixed contact and fluctuation strengths, grows like $`(\varepsilon_{\mathrm{dd}}-1)^{-3}`$, up to at most the square root of a logarithm. (2) Without quantum fluctuations, a gas with $`\varepsilon_{\mathrm{dd}}>1`$ in an axisymmetric harmonic trap has no lowest energy. Yet a sufficiently flat trap holds a local minimizer up to an atom number that grows at least like the power $1/15$ of the trap aspect ratio, at fixed mean trap frequency and couplings. (3) With quantum fluctuations and $`\varepsilon_{\mathrm{dd}}>1`$, the uniform superfluid in a periodic box is the only ground state, against modulations of any size, at every mean density from an explicit value $`\rho_{\mathrm{eq}}`$ upward. Below $`\rho_{\mathrm{eq}}`$ it is no longer the ground state once the box is wide enough perpendicular to the dipoles. (4) For positive local minimizers, under stated regularity assumptions, we bound the lowest breathing and scissors frequencies from above, and we give a condition under which an axisymmetric state is unstable to tilting. (5) In a self-bound mixture of two gases with contact forces, the two density profiles, suitably weighted, must match up to an explicit error. For dipolar mixtures without quantum fluctuations we determine exactly when they mix, separate, or collapse. Three-dimensional simulations are consistent with all five laws, and we compare the laws with published chromium and dysprosium data.

## Contents

- `paper/dipolar_quantum_fluid_laws_v1.pdf`: the paper (v1, 37 pages).
- `paper/dipolar_quantum_fluid_laws_v1.tex`: its LaTeX source.
- `paper/fig1_droplet_law1.pdf, paper/fig2_pancake_law2.pdf, paper/fig3_supersolid_law3.pdf, paper/fig4_collective_law4.pdf, paper/fig5_binary_law5.pdf`: the figures.
- `lean/`: Lean 4 (`v4.37.1`) formalization (`RegistryChallenge.lean`, `RegistrySolution.lean`, `PrintAxioms.lean`, `CLAIM_MAP.tsv`, `WHAT_TO_READ.md`, `scripts/check.sh`).
- `LICENSE`: copyright and licensing terms.
- `SHA256SUMS`: checksums of the files.

## Lean 4 verification

Lean 4 source: https://github.com/david44hello/paper_dipolar_quantum_fluid_laws/tree/main/lean

The `lean/` folder contains a Lean 4 (`v4.37.1`) formalization of 19 compared statements (`10` unconditional and `9` conditional, no custom axioms) from the five laws of version 1 of the paper, checked with Lean 4, `nanoda`, and `lake comparator` (`RegistryChallenge.lean`, `RegistrySolution.lean`, `PrintAxioms.lean`, `CLAIM_MAP.tsv`, `WHAT_TO_READ.md`, and `scripts/check.sh`). This is a partial formalization: cited classical background results, one named external computer check (assumed and not proved in this repository), and several intermediate steps of this paper's own proof are supplied as explicit typed hypotheses rather than proved in this repository (summarized in [`lean/README.md`](https://github.com/david44hello/paper_dipolar_quantum_fluid_laws/blob/main/lean/README.md) and [`lean/WHAT_TO_READ.md`](https://github.com/david44hello/paper_dipolar_quantum_fluid_laws/blob/main/lean/WHAT_TO_READ.md); read each Lean declaration and its referenced definitions for every hypothesis).

## License

- The paper (`paper/`) and Lean 4 formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](https://github.com/david44hello/paper_dipolar_quantum_fluid_laws/blob/main/LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_dipolar_quantum_fluid_laws/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_dipolar_quantum_fluid_laws/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 17:46:56 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982205** (`2026-12-29 19:19:59 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_dipolar_quantum_fluid_laws/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_dipolar_quantum_fluid_laws/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (29 files: `lean/`) | RFC 3161 (DigiCert): `2026-12-30 00:40:32 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-30 00:40 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
