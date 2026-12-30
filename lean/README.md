<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Lean 4 formalization of parts of Lemma 0, Theorems 1–5 (Laws 1–5), and Corollary 1.1 across 19 top-level declarations (10 direct and 9 conditional on cited analytical theorems from the literature, 1 named external computer check in Theorem 1(c), and intermediate steps of this paper's own proof, all listed below; zero custom Lean axioms; specific operator-theoretic, Cauchy-PDE, reduction, and numerical scopes outside Lean are disclosed below).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the proofs type-check in Lean 4's kernel with no placeholders and no custom axioms | passed |
| nanoda | an independent proof checker re-checked the exported proofs | passed |
| Comparator | the 19 compared theorems match their stated Lean declarations in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_dipolar_quantum_fluid_laws/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization: Dipolar Quantum Droplets and Supersolids Obey Five Exact 3D Laws, No Trial Shape Needed

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_dipolar_quantum_fluid_laws).

## Scope and Coverage

This Lean 4 package formalizes the analytical core of all seven headline results of version 1 of the paper—Lemma 0 (`lem:master`), Theorems 1–5 (`thm:droplet`, `thm:pancake`, `thm:supersolid`, `thm:collective`, `thm:binary`), and Corollary 1.1 (`cor:triay`)—on concrete 3D continuum spaces (`Vec3 = EuclideanSpace ℝ (Fin 3)`, 3D Lebesgue measure, 3D Fourier transform, `H1State3D`, `SigmaState3D`, periodic torus `TorusState3D`, and periodic waveguide `WaveguideState3D`, where the state structures include `L⁴` and `L⁵` membership fields `memLp_four` and `memLp_five`), across 19 top-level theorem declarations in [`DipolarFluid/Paper/Statements.lean`](DipolarFluid/Paper/Statements.lean). All 19 declarations are proved with zero `sorry` placeholders and zero custom axioms, using only Lean's three standard logical foundations.

- **10 of 19 declarations** are proved **directly** from Mathlib and Lean's foundations with no external analytical hypotheses: `lemma_0_b_shear_virial`, `theorem_1_a_prolateness`, `theorem_2_a_unbounded_below`, `theorem_2_c_contact_collapse`, `theorem_3_b_uniformity_threshold`, `theorem_4_a_breathing_bounds`, `theorem_4_b_compass_tilt_and_inertia`, `theorem_4_c_hyperbolic_scissors`, `theorem_5_a_density_lock`, and `theorem_5_c_dipolar_trichotomy`.
- **9 of 19 declarations** are **conditional** on explicit named typed hypotheses for classical published theorems from the literature (O1–O4 and O6 below, with zero custom axioms), together with **1 named external computer check** (`hr_third` in `theorem_1_c_dipolar_sharpening`, verified numerically from the Dormand–Prince shooting constants in Section 2 Eq. (2.6) and used in Section 3's proof of Theorem 1(c)): `lemma_0_a_axial_cone`, `theorem_1_b_weinstein_floors`, `theorem_1_c_dipolar_sharpening`, `theorem_1_d_energy_bracket`, `corollary_1_1_corridors`, `theorem_2_b_pancake_barrier_and_minimizer`, `theorem_3_a_no_modulation`, `theorem_3_c_finite_period_and_leggett`, and `theorem_5_b_binary_floor`.
- **Scope boundaries, hypothesis reductions, and parts outside Lean (disclosed openly):**
  - **Stationarity and spectral-axisymmetry hypotheses:** `lemma_0_b_shear_virial` and `theorem_1_a_prolateness` take `IsShearStationary` explicitly (the paper's deduction that every local or global minimizer is shear-stationary is outside those statements); `theorem_1_b_weinstein_floors`, `theorem_1_c_dipolar_sharpening`, `theorem_4_a_breathing_bounds` (Part 1), and `theorem_5_b_binary_floor` take `IsScalingStationary` or `IsBinaryScalingStationary` explicitly; `theorem_4_b_compass_tilt_and_inertia` and `theorem_4_c_hyperbolic_scissors` take the three Fourier-moment equalities `IsAxisymmetricSpectral` explicitly rather than deriving them by rotational averaging from spatial axisymmetry.
  - **Theorem 1(c) external numerical check (`hr_third`) & crossover root:** In Lean, `theorem_1_c_dipolar_sharpening` assumes the explicit numerical condition `hr_third : 1 / sqrt 2 < dipRatioR Q2D_L2Sq Q3D_L2Sq (1 / 3)` in front of all four parts (evaluated from the Dormand–Prince radial shooting constants in Section 2 Eq. (2.6)); its proof uses `hr_third` to obtain a root `η_c ∈ (0, 1/3)` of `dipRatioR = 1/√2` that is the unique strict-enhancement threshold (`N_bind^{iso} < N_bind^{dip} ↔ η_* < η_c`, without stating standalone uniqueness of the root of `dipRatioR = 1/√2` on `(0, 1/3)`; the printed decimal values `ε_cross ≈ 1.651218` and `η_cross ≈ 0.131462` of the crossover root are not formalized, and Eq. (3.9) is proved for the Lima–Pelster value of `γ_QF`).
  - **Theorem 1(d) & Corollary 1.1 scope:** `theorem_1_d_energy_bracket` states the envelope infimum `sInf` and its sign without asserting attainment of the infimum (boundedness below of the free-space energy set defining `groundEnergyFree` is proved inside the proofs, not stated in the theorem conclusion; `C_eff ≤ C_W3` is not stated in Lean); `corollary_1_1_corridors` proves the symbolic asymptotic corridors without the printed numerical prefactors, Remark 3.1 calibrations, or the closed-form `arctanh` expression for `f_dip` (Lean uses the integral definition).
  - **Theorem 2(b) constrained radius, `κ_1` scope & Euler–Lagrange PDE:** `theorem_2_b_pancake_barrier_and_minimizer` proves the `ω_z`-independent barrier Eq. (4.2), existence of an interior `T_⊥`-constrained local minimizer `ψ_*` on some ball `{T_⊥ ≤ R²}` (`R > 0`, without fixing `R` to the barrier maximizer), and at fixed `ω̄ = (ω_⊥² ω_z)^{1/3}` with `κ = ω_z / ω_⊥`, both existence of a unique `κ_1 ∈ (0, 1]` satisfying `E_int[ψ_0(κ_1)] = 0` (unit mass) together with the `κ^{1/6}` lower bound on `N_stab a_dd / ā` for `κ ∈ (0, κ_1]` (without formalizing `E_int[ψ_0] ≤ 0 ↔ κ ≤ κ_1`, standalone root uniqueness of `E_int[ψ_0] = 0`, or `ω̄`-independence of `κ_1`) and the `κ^{1/15}` lower bound Eq. (4.3) (in `EReal`, for every `0 < C_inf < (8 / (729 b B_0^4))^{1/5}`); verification that `ψ_*` solves the stationary Euler–Lagrange GPE is not formalized.
  - **Theorem 2(c) time-dependent 3D NLS virial identity:** `theorem_2_c_contact_collapse` proves the exact negative-energy Gaussian criterion Eq. (4.4) and, when `E_MF[ψ_{a_z}] < 0`, ODE concavity nonexistence for global `C²` nonnegative trajectories with `I'(0) = 0` obeying `I''(t) ≤ (6/m) E_MF[ψ_{a_z}]`; the time-dependent 3D NLS Cauchy virial identity (Glassey 1977; Carles–Markowich–Sparber 2008) is cited outside Lean.
  - **Theorem 3(b) competitor profile & Theorem 3(c) Leggett superfluid fraction:** `theorem_3_b_uniformity_threshold` establishes sharpness below `ρ_eq` via a `z`-independent (`∂_z ψ = 0`) lower-energy competitor without requiring the specific smooth slab profile in the statement (the comparison with the linear spinodal `ρ_spin = (16/25) ρ_eq` is not stated in Lean); for `0 < α_eff, γ_QF, ρ̄` and `torusMass ψ = ρ̄ |Ω|`, `theorem_3_c_finite_period_and_leggett` proves `f_s ≤ f_s^{Leg} ≤ ū_1² / ρ̄` and the `L¹` contrast coupling for every `f_s ∈ [0, f_s^{Leg}]`, and the energetic contrast ceiling Eq. (5.4) when `E[ψ] ≤ E_unif` given O4 (`DiamagneticTorus`), while the physical construction of `f_s` satisfying `f_s ≤ f_s^{Leg}` (Leggett 1970, 1998) is cited outside Lean.
  - **Theorem 4 constrained Friedrichs BdG operator spectral-infimum link:** `theorem_4_a_breathing_bounds`, `theorem_4_b_compass_tilt_and_inertia`, and `theorem_4_c_hyperbolic_scissors` prove directly the exact 3D variational second derivatives (twice differentiability along each deformation path is proved inside the proofs, not stated in the Theorem 4 conclusions, except along shear in Lemma 0(b); taking `IsScalingStationary` for monopole Part 1 and `IsAxisymmetricSpectral` for the axisymmetric dipolar simplifications), contact and LHY cancellations, dipolar-compass stiffness `κ_dd = -3 E_dd` and rotation-path exclusion, Thomson–Dirichlet variational susceptibility bracket `Θ_y^{irrot} ≤ Θ_y ≤ I_y^{rig}` (when `‖r‖ ψ0 ∈ L²` and `0 < ⟨x² + z²⟩`; boundedness above of the trial set defining `Θ_y` is proved inside the proofs, not stated), prolate scissors kernel bound, and the abstract `2 × 2` generalized Rayleigh-quotient eigenvalue theorem (where `K` and `M` are free real numbers, not linked to the energy of `ψ0`). The operator-theoretic constrained Friedrichs BdG spectral-infimum link (`K_BdG = ħ⁻² L_-^{1/2} L̃_+ L_-^{1/2}`) connecting physical excitation frequencies to those second variations, Thomson–Dirichlet operator duality equating `2 ħ² ⟨φ_rot, L_-⁻¹ φ_rot⟩` to `Θ_y`, and the limiting frequency values in Theorem 4(a) and 4(c) (non-interacting, Thomas–Fermi, pure LHY) lie outside Lean.
  - **Theorem 5(a) constant optimality & Theorem 5(c) profile/LHY scope:** `theorem_5_a_density_lock` proves the strict density-locking inequality Eq. (7.3) without a statement of constant optimality; `theorem_5_c_dipolar_trichotomy` proves the full three-case stability and miscibility trichotomy (without requiring out-of-phase profiles in the Case 2 statement, and excluding scaling local minimizers in Case 3), while the paper's remark on added-LHY stabilization lies outside Lean.
  - **Section 8 (outside Lean scope):** Numerical 3D eGPE simulations and experimental Cr, Dy, and K comparisons in Section 8 are computational and experimental illustrations and are not formalized in Lean; no formalized theorem depends on Section 8.

## Results Summary

| Paper result | Lean declaration | Status | Explicit hypotheses (cited inputs, numerical check, and key regime conditions) |
| --- | --- | --- | --- |
| Lemma 0(a) | `lemma_0_a_axial_cone` | Conditional | `LiebHLS2D` (O1), `Weinstein2D Q2D_L2Sq` (O2), `0 < Q2D_L2Sq`; measurable nonnegative `w` on `[0, 1]` with integrable `t ↦ w(t²/(1+t²))`; `0 < η < 1` |
| Lemma 0(b) | `lemma_0_b_shear_virial` | Direct | `InEnergySpace V ψ`; `0 < C_dd` and `0 < mass ψ` for `0 < Q_dd`; `IsShearStationary P V ψ` for shear virial identity |
| Theorem 1(a) | `theorem_1_a_prolateness` | Direct | `0 < C_dd`, `0 < γ_QF`, `0 < mass ψ`, `IsShearStationary P TrapParams.free ψ` |
| Theorem 1(b) | `theorem_1_b_weinstein_floors` | Conditional | Untrapped (`V = TrapParams.free`), `SharpWeinstein3D Q3D_L2Sq` (O3), `0 < γ_QF`; `α_eff ≤ 0` or `0 < α_eff`; `0 < mass ψ`; `IsScalingStationary P TrapParams.free ψ` for `N_stat^{iso}` |
| Theorem 1(c) | `theorem_1_c_dipolar_sharpening` | Conditional | Untrapped (`V = TrapParams.free`), `LiebHLS2D` (O1), `Weinstein2D` (O2), `SharpWeinstein3D` (O3), `0 < Q2D_L2Sq`, numerical check `hr_third` (from Eq. (2.6), in front of all four parts); `0 < g, C_dd, γ_QF`, `1 < ε_dd`, `0 < mass ψ`; `IsScalingStationary P TrapParams.free ψ` for stationarity floor; Lima–Pelster `γ_QF` for Eq. (3.9) |
| Theorem 1(d) | `theorem_1_d_energy_bracket` | Conditional | Untrapped (`V = TrapParams.free`), `LiebHLS2D` (O1), `Weinstein2D` (O2), `SharpWeinstein3D` (O3), `0 < Q2D_L2Sq`, `0 < α_eff`, `0 < γ_QF` (envelope `sInf`, no attainment claim; boundedness below of `groundEnergyFree` proved inside proofs) |
| Corollary 1.1 | `corollary_1_1_corridors` | Conditional | Untrapped (`V = TrapParams.free`), `LiebHLS2D` (O1), `Weinstein2D` (O2), `SharpWeinstein3D` (O3), `0 < Q2D_L2Sq`, `0 < ħ, m, g, γ_QF` (symbolic corridors only) |
| Theorem 2(a) | `theorem_2_a_unbounded_below` | Direct | Axisymmetric `V` with `0 < ω_x, ω_z`; `0 ≤ g`, `3g < C_dd`, `γ_QF = 0`, `0 < N` |
| Theorem 2(b) | `theorem_2_b_pancake_barrier_and_minimizer` | Conditional | `LiebHLS2D` (O1), `Weinstein2D` (O2), `0 < Q2D_L2Sq`, `CompactEmbeddingSigma` (O6) on positive axisymmetric traps; `0 ≤ g`, `3g < C_dd`, `γ_QF = 0`; `0 < mass ψ`, `0 < kineticPerp` for barrier |
| Theorem 2(c) | `theorem_2_c_contact_collapse` | Direct | Axisymmetric `V` (`0 < ω_x, ω_z`), `C_dd = 0`, `g < 0`, `γ_QF = 0`, `0 < N`; `E_az < 0` for ODE contradiction (3D NLS Glassey virial identity cited outside Lean) |
| Theorem 3(a) | `theorem_3_a_no_modulation` | Conditional | `0 < γ_QF`, `α_eff ≤ 0`; Part 1 direct on `𝕋³_L` (`0 < ρ̄`); Part 2 takes `DiamagneticWaveguide` (O4) on `Ω_wg` |
| Theorem 3(b) | `theorem_3_b_uniformity_threshold` | Direct | `0 < α_eff`, `0 < γ_QF`; `ρ_eq ≤ ρ̄` for melting/uniqueness; `0 < ρ̄ < ρ_eq`, `0 < L_z` for `∂_z ψ = 0` sharpness competitor |
| Theorem 3(c) | `theorem_3_c_finite_period_and_leggett` | Conditional | `0 < α_eff`, `0 < γ_QF`; Part 1 (`0 < ρ̄ < ρ_eq` for `0 < M`) & Part 3a–3b (`0 < ρ̄`, `0 ≤ fs ≤ f_s^{Leg}`) direct; Part 2 (`0 < ρ̄ < ρ_eq`) & Part 3c energetic ceiling (`0 < ρ̄`, `E ≤ E_unif`) take `DiamagneticTorus` (O4) |
| Theorem 4(a) | `theorem_4_a_breathing_bounds` | Direct | Axisymmetric `V`, `InEnergySpace V ψ0`, `0 < mass ψ0`; `IsScalingStationary` for monopole Part 1; abstract `2 × 2` Rayleigh-quotient theorem with free real `K, M` for Part 3 (BdG operator link outside Lean) |
| Theorem 4(b) | `theorem_4_b_compass_tilt_and_inertia` | Direct | Axisymmetric `V`, `InEnergySpace V ψ0`, `0 < mass ψ0`; `IsAxisymmetricSpectral ψ0` for `κ_dd = -3 E_dd` and rotation-path local-minimizer exclusion; `‖r‖ ψ0 ∈ L²` and `0 < ⟨x² + z²⟩` for Thomson–Dirichlet bracket (boundedness above of `Θ_y` trial set proved inside proofs; BdG link outside Lean) |
| Theorem 4(c) | `theorem_4_c_hyperbolic_scissors` | Direct | Axisymmetric `V`, `ψ0 : SigmaState3D`, `0 < mass ψ0`; `IsAxisymmetricSpectral` and `0 < C_dd`, `η < 1/3` for axisymmetric/prolate bounds (BdG operator link outside Lean) |
| Theorem 5(a) | `theorem_5_a_density_lock` | Direct | Non-dipolar (`d_1 = d_2 = 0`), `0 < g_{11}, g_{22}`, `δg < 0`, `0 ≤ E_LHY`, `0 < mass ψ1 + mass ψ2`, `E_bin ≤ 0` (strict inequality, no constant optimality claim) |
| Theorem 5(b) | `theorem_5_b_binary_floor` | Conditional | Untrapped (`V = 0`), non-dipolar (`d_1 = d_2 = 0`), `SharpWeinstein3D Q3D_L2Sq` (O3), `0 < g_{11}, g_{22}, γ_B`, `δg < 0`, `0 < mass ψ1 + mass ψ2`; `IsBinaryScalingStationary` for stationarity floor |
| Theorem 5(c) | `theorem_5_c_dipolar_trichotomy` | Direct | Unconditional across `G(0)` regimes on `ℝ³` and `𝕋³_L` (`0 < ρ_1, ρ_2, L_z` and large `max(L_x, L_y)` in Case 2; `0 < N_1, N_2` in Case 3; added-LHY stabilization outside Lean) |

## Explicit Hypotheses: Cited Literature Inputs and External Computer Check

No custom `axiom` declarations appear anywhere in this repository. All external analytical theorems are passed explicitly as named typed hypotheses in [`DipolarFluid/Defs.lean`](DipolarFluid/Defs.lean), except the Sobolev embedding `H¹ → L⁴ ∩ L⁵` (Section 2), which the state structures carry as `memLp_four` and `memLp_five` fields; two concrete non-vacuous compiled witnesses (`witness_gaussian_sigmaState_nonvacuous`, with particle number `mass = ∫ |ψ|² = 1` and strictly positive kinetic, trap, contact, and LHY energies, and `witness_torus_uniform_nonvacuous`, with `torusMass = ∫_Ω |ψ|² = 1` and `torusKinetic = 0`) are verified in [`DipolarFluid/Witnesses.lean`](DipolarFluid/Witnesses.lean).

1. **O1 — `LiebHLS2D`:** Sharp 2D Hardy–Littlewood–Sobolev / `Hdot^{1/2}(ℝ²) ↪ L⁴(ℝ²)` embedding (Lieb 1983, *Ann. of Math.* 118, Thm. 3.1; Lieb & Loss 2001, Thm. 4.3 & §8.3).
2. **O2 — `Weinstein2D`:** Sharp 2D Weinstein / Gagliardo–Nirenberg inequality with parameter `Q2D_L2Sq` (Weinstein 1983, *Commun. Math. Phys.* 87, Thm. B & Prop. 2.2; in Lean, `Q2D_L2Sq` is a free real parameter and its identification with `‖Q_{2D}‖₂²` is outside Lean).
3. **O3 — `SharpWeinstein3D`:** Positive parameter `Q3D_L2Sq`, the sharp 3D Weinstein / Gagliardo–Nirenberg inequality, and non-constancy on the support in the equality case (Weinstein 1983, *Commun. Math. Phys.* 87, Thm. B; Kwong 1989, *Arch. Ration. Mech. Anal.* 105; in Lean, `Q3D_L2Sq` is a free real parameter and its identification with `‖Q_{3D}‖₂²` is outside Lean).
4. **O4 — `DiamagneticTorus` and `DiamagneticWaveguide`:** Existence of a modulus state `u` with `u.psi = abs(ψ.psi)` satisfying `torusKinetic P u ≤ torusKinetic P ψ` on `𝕋³_L` (`DiamagneticTorus`) and componentwise gradient domination `abs(u.grad r j) ≤ abs(ψ.grad r j)` a.e. on `Ω_wg` (`DiamagneticWaveguide`) (Lieb & Loss 2001, Thm. 6.17; Hoffmann-Ostenhof 1977, Lemma 2).
5. **O6 — `CompactEmbeddingSigma`:** Rellich–Kondrachov compact embedding `Σ(ℝ³) ↪↪ L²(ℝ³) ∩ L⁴(ℝ³)` and Hilbert weak lower semicontinuity of the kinetic and harmonic-trap seminorms (Cazenave 2003, *Semilinear Schrödinger Equations*, Lemma 9.2.2). Strong continuity of the nonlocal dipolar interaction energy along `L² ∩ L⁴`-convergent sequences is proved in Lean from Plancherel's theorem and is not assumed in O6.
6. **External computer check (`hr_third` in `theorem_1_c_dipolar_sharpening`):** The strict inequality `1 / sqrt 2 < dipRatioR Q2D_L2Sq Q3D_L2Sq (1 / 3)`, obtained from the Dormand–Prince radial shooting constants in Section 2 Eq. (2.6). In Lean, `hr_third` stands in front of all four parts of `theorem_1_c_dipolar_sharpening` and is used in the proof for the crossover threshold root `η_c ∈ (0, 1/3)`.

See [`WHAT_TO_READ.md`](WHAT_TO_READ.md) for a guide to the file layout, proof architecture, and verification checks, and [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) for the claim-by-claim mapping to version 1 of the paper.

## How to Verify

Install Lean 4 via [`elan`](https://github.com/leanprover/elan) (this project pins Lean `v4.37.1` in `lean-toolchain`), then from inside `lean/` run:

```sh
lake build DipolarFluid RegistrySolution && lake env lean PrintAxioms.lean
```

Expected result: the build exits with code `0` with zero errors and zero `sorry` warnings, and `PrintAxioms.lean` reports only Lean's standard logical foundations for all 19 top-level theorem declarations and both non-vacuity witness theorems in `Witnesses.lean`.

To run the standalone statement-to-solution comparison via Comparator (with `comparator` configured for `comparator.json`):

```sh
lake --no-cache comparator --config=comparator.json
```

Expected final line: `Your solution is okay!`

## Rights

Copyright © Dave Goel 2026–now. All rights reserved. See [../LICENSE](../LICENSE).
