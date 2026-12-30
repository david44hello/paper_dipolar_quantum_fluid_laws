-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DipolarFluid.Defs
import DipolarFluid.Proofs.Lemma0
import DipolarFluid.Proofs.Theorem1
import DipolarFluid.Proofs.Corollary1_1
import DipolarFluid.Proofs.Theorem2
import DipolarFluid.Proofs.Theorem3
import DipolarFluid.Proofs.Theorem4
import DipolarFluid.Proofs.Theorem5

open scoped Classical
open Filter Topology Asymptotics MeasureTheory

@[expose] public section

namespace DipolarFluid

/-!
# Public Statements of Lemma 0, Theorems 1--5, and Corollary 1.1 (version 1)

Declares all 19 headline statements for *Dipolar Quantum Droplets and Supersolids Obey Five
Exact 3D Laws, No Trial Shape Needed* (version 1). Every theorem depends solely on Lean's
three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Published external
analytical theorems (O1--O4, O6) appear strictly as explicit named typed hypotheses.
-/

/-! ## Lemma 0: 3D Axial-Cone Projection Inequality & Volume-Preserving Shear Virial -/

/-- **Lemma 0(a) (3D Axial-Cone Projection Inequality, Eqs. (2.7)--(2.9))**:
Given sharp 2D HLS (O1, Lieb 1983 Thm 3.1) and sharp 2D Weinstein (O2, Weinstein 1983 Thm B)
with `0 < Q2D_L2Sq`: (1) for every measurable `w : ℝ → ℝ` nonnegative on `[0, 1]` with
`Integrable (fun t => w (t²/(1+t²))) volume` and every `ψ : H1State3D`,
`∫ w(k̂_z²) |ρ̂|² d³k/(2π)³ ≤ A[w] C_{2D} ‖ψ‖₂ ‖∇_⊥ ψ‖₂³`; (2) `A[1 - u] = 1/2`;
(3) for `0 < η < 1`, `A[(η - u)_+] = A(η)` and `I_η[ψ] ≤ A(η) C_{2D} ‖ψ‖₂ ‖∇_⊥ ψ‖₂³`;
(4) `A(η) = (2/(3π)) η^{3/2} + (1/(5π)) η^{5/2} + O(η^{7/2})` as `η → 0⁺`. -/
theorem lemma_0_a_axial_cone
    {Q2D_L2Sq : ℝ} (hQ2D : 0 < Q2D_L2Sq)
    (hHLS : LiebHLS2D) (hW2D : Weinstein2D Q2D_L2Sq) :
    (∀ (w : ℝ → ℝ), Measurable w → (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w u) →
      Integrable (fun t : ℝ => w (t ^ 2 / (1 + t ^ 2))) volume →
      ∀ ψ : H1State3D,
        Integrable (fun k : Vec3 => w (kHatZSq k) * ‖rhoHat ψ k‖ ^ 2) volume ∧
        ((∫ k : Vec3, w (kHatZSq k) * ‖rhoHat ψ k‖ ^ 2) / (2 * Real.pi) ^ 3) ≤
          coneWeight w * constC2D Q2D_L2Sq * Real.sqrt (mass ψ) *
            (gradPerpNormSq ψ) ^ ((3 : ℝ) / 2)) ∧
    coneWeight (fun u => 1 - u) = 1 / 2 ∧
    (∀ η : ℝ, 0 < η → η < 1 →
      coneWeight (fun u => max (η - u) 0) = coneWeightEta η ∧
      ∀ ψ : H1State3D,
        coneFunctional η ψ ≤
          coneWeightEta η * constC2D Q2D_L2Sq * Real.sqrt (mass ψ) *
            (gradPerpNormSq ψ) ^ ((3 : ℝ) / 2)) ∧
    (fun η : ℝ => coneWeightEta η - (2 / (3 * Real.pi)) * η ^ ((3 : ℝ) / 2) -
      (1 / (5 * Real.pi)) * η ^ ((5 : ℝ) / 2)) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
      (fun η : ℝ => η ^ ((7 : ℝ) / 2)) :=
  lemma_0_a_axial_cone_proof hQ2D hHLS hW2D

/-- **Lemma 0(b) (Exact Volume-Preserving Shear Virial, Eqs. (2.10)--(2.12))**:
For any `P` (`0 ≤ P.Cdd`), any general triaxial or free trap `V`, and any `ψ : H1State3D` in
`Σ_V(ℝ³)` (`InEnergySpace V ψ`): (1) for `ψ_σ(x, y, z) = ψ(σ^{-1/2} x, σ^{-1/2} y, σ z)`,
`σ ↦ E[ψ_σ]` is `C²` on `(0, ∞)` with derivative at `σ = 1` equal to
`-T_⊥ + 2 T_z + V_⊥ - 2 V_z + Q_dd[ρ]`; (2) `0 ≤ Q_dd[ρ]`, strictly positive when `0 < P.Cdd`
and `0 < mass ψ`; (3) if shear-stationary, `T_⊥ - 2 T_z = V_⊥ - 2 V_z + Q_dd[ρ]`. -/
theorem lemma_0_b_shear_virial
    (P : PhysicalParams) (V : TrapParams) (ψ : H1State3D) (hE : InEnergySpace V ψ) :
    ContDiffOn ℝ 2 (shearEnergy P V ψ) (Set.Ioi 0) ∧
    HasDerivAt (shearEnergy P V ψ)
      (-kineticPerp P ψ + 2 * kineticZ P ψ + trapPerp P V ψ - 2 * trapZ P V ψ +
       shearRemainder P ψ) 1 ∧
    0 ≤ shearRemainder P ψ ∧
    (0 < P.Cdd → 0 < mass ψ → 0 < shearRemainder P ψ) ∧
    (IsShearStationary P V ψ →
      kineticPerp P ψ - 2 * kineticZ P ψ =
        trapPerp P V ψ - 2 * trapZ P V ψ + shearRemainder P ψ) :=
  lemma_0_b_shear_virial_proof P V ψ hE

/-! ## Theorem 1: 3D Quantum Droplets — Prolateness, Binding Floors, and Energy Bounds -/

/-- **Theorem 1(a) (Universal Strict Kinetic Prolateness & Bhatia--Davis Cap, Eqs. (3.1)--(3.2))**:
For untrapped `P` (`0 < P.Cdd`, `0 < P.gammaQF`) and any nonzero shear-stationary `ψ : H1State3D`:
`T_⊥ - 2 T_z = Q_dd > 0`, `T_z / T < 1/3 < 2/3 < T_⊥ / T`, and
`Q_dd = (3 C_dd / 2) ‖ρ‖₂² (η(1 - η) - Var) ≤ Q_BD ≤ (3 C_dd / 8) ‖ρ‖₂²`. -/
theorem theorem_1_a_prolateness
    (P : PhysicalParams) (hCdd : 0 < P.Cdd) (hgamma : 0 < P.gammaQF)
    (ψ : H1State3D) (hmass : 0 < mass ψ)
    (hstat : IsShearStationary P TrapParams.free ψ) :
    kineticPerp P ψ - 2 * kineticZ P ψ = shearRemainder P ψ ∧
    0 < shearRemainder P ψ ∧
    0 < kinetic P ψ ∧
    kineticZ P ψ / kinetic P ψ < 1 / 3 ∧
    2 / 3 < kineticPerp P ψ / kinetic P ψ ∧
    shearRemainder P ψ =
      (3 * P.Cdd / 2) * rhoL2Sq ψ *
        (axialSpectralFraction ψ * (1 - axialSpectralFraction ψ) - spectralVariance ψ) ∧
    shearRemainder P ψ ≤ shearBhatiaDavis P ψ ∧
    shearBhatiaDavis P ψ ≤ (3 * P.Cdd / 8) * rhoL2Sq ψ :=
  theorem_1_a_prolateness_proof P hCdd hgamma ψ hmass hstat

/-- **Theorem 1(b) (Explicit Weinstein--Hölder Binding & Stationarity Floors, Eqs. (3.3)--(3.4))**:
For untrapped (`V = 0`) `P` (`0 < P.gammaQF`, `α_eff := C_dd/3 - g`, `mass ψ := ∫ |ψ|²`) and O3
(`SharpWeinstein3D Q3D_L2Sq`):
(1) `α_eff ≤ 0 → 0 < E[ψ]` for every nonzero `ψ` (`0 < mass ψ`);
(2) `0 < α_eff →` exact `Q3D` form of `N_bind^{iso}`, and for every nonzero `ψ` (`0 < mass ψ`),
`E[ψ] ≤ 0 → N_bind^{iso} < mass ψ` and untrapped scaling-stationary `→ N_stat^{iso} < mass ψ`. -/
theorem theorem_1_b_weinstein_floors
    (P : PhysicalParams) (hgamma : 0 < P.gammaQF)
    {Q3D_L2Sq : ℝ} (hW3D : SharpWeinstein3D Q3D_L2Sq) :
    (alphaEff P ≤ 0 → ∀ ψ : H1State3D, 0 < mass ψ → 0 < energyFree P ψ) ∧
    (0 < alphaEff P →
      nBindIso P Q3D_L2Sq =
        (5 * Real.sqrt 5 / 2) * Q3D_L2Sq *
          (P.gammaQF * (P.hbar ^ 2 / P.mass) ^ ((3 : ℝ) / 2) / (alphaEff P) ^ ((5 : ℝ) / 2)) ∧
      (∀ ψ : H1State3D, 0 < mass ψ → energyFree P ψ ≤ 0 → nBindIso P Q3D_L2Sq < mass ψ) ∧
      (∀ ψ : H1State3D, 0 < mass ψ → IsScalingStationary P TrapParams.free ψ →
        nStatIso P Q3D_L2Sq < mass ψ)) :=
  theorem_1_b_weinstein_floors_proof P hgamma hW3D

/-- **Theorem 1(c) (Anisotropic Dipolar Sharpening, `(ε_dd - 1)^{-3}` Scaling & Species-Independent
Floor, Eqs. (3.5)--(3.9))**:
In free space (`V = 0`), given O1 (`LiebHLS2D`), O2 (`Weinstein2D`), O3 (`SharpWeinstein3D`)
with `0 < Q2D_L2Sq`, and the numerical Weinstein-constant condition
`hr_third : 1 / √2 < dipRatioR Q2D_L2Sq Q3D_L2Sq (1/3)` (verified numerically from the
Townes/Weinstein shooting constants in Section 2, Eq. (2.6); placed before all four parts in
Lean and used in the proof for Part (2)):
(1) for `0 < g, C_dd, γ_QF` and `1 < ε_dd`, `N_bind^{iso} ≤ N_bind^{dip}`, with
`N_bind^{dip} < mass ψ` for nonzero `ψ` (`0 < mass ψ`) with `E[ψ] ≤ 0` and
`√(2/3) N_bind^{dip} < mass ψ` for nonzero untrapped scaling-stationary states;
(2) a root `η_cross ∈ (0, 1/3)` of `dipRatioR = 1/√2` that is the unique strict-enhancement
threshold (for `0 < g, C_dd, γ_QF` and `1 < ε_dd`, `N_bind^{iso} < N_bind^{dip} ↔ η_* < η_cross`,
without stating standalone uniqueness of the root of `dipRatioR = 1/√2` on `(0, 1/3)`);
(3) for fixed `0 < ħ, m, g, γ_QF`, the rescaled floor
`g^{5/2} N_bind^{dip} / (γ_QF (ħ²/m)^{3/2}) = (5√5 π / C_{2D}) δ^{-3} (1 + O(δ))` as `δ = ε_dd - 1 → 0⁺`;
(4) for `0 < g, C_dd`, `1 < ε_dd`, and Lima--Pelster `γ_QF`, exact species-independent identity Eq. (3.9). -/
theorem theorem_1_c_dipolar_sharpening
    {Q2D_L2Sq Q3D_L2Sq : ℝ} (hQ2D : 0 < Q2D_L2Sq)
    (hHLS : LiebHLS2D) (hW2D : Weinstein2D Q2D_L2Sq) (hW3D : SharpWeinstein3D Q3D_L2Sq)
    (hr_third : 1 / Real.sqrt 2 < dipRatioR Q2D_L2Sq Q3D_L2Sq (1 / 3)) :
    (∀ P : PhysicalParams, 0 < P.g → 0 < P.Cdd → 1 < epsDD P → 0 < P.gammaQF →
      nBindIso P Q3D_L2Sq ≤ nBindDip P Q2D_L2Sq Q3D_L2Sq ∧
      (∀ ψ : H1State3D, 0 < mass ψ → energyFree P ψ ≤ 0 →
        nBindDip P Q2D_L2Sq Q3D_L2Sq < mass ψ) ∧
      (∀ ψ : H1State3D, 0 < mass ψ → IsScalingStationary P TrapParams.free ψ →
        Real.sqrt (2 / 3) * nBindDip P Q2D_L2Sq Q3D_L2Sq < mass ψ)) ∧
    (∃! ηc : ℝ, 0 < ηc ∧ ηc < 1 / 3 ∧ dipRatioR Q2D_L2Sq Q3D_L2Sq ηc = 1 / Real.sqrt 2 ∧
      ∀ P : PhysicalParams, 0 < P.g → 0 < P.Cdd → 1 < epsDD P → 0 < P.gammaQF →
        (nBindIso P Q3D_L2Sq < nBindDip P Q2D_L2Sq Q3D_L2Sq ↔ etaStar P < ηc)) ∧
    (∀ (hbar m g gammaQF : ℝ) (hh : 0 < hbar) (hm : 0 < m) (hg : 0 < g) (hgam : 0 < gammaQF),
      (fun δ : ℝ =>
        let P := mkDipolarParams hbar m g gammaQF (1 + δ) hh hm hg hgam
        (g ^ ((5 : ℝ) / 2) * nBindDip P Q2D_L2Sq Q3D_L2Sq /
          (gammaQF * (hbar ^ 2 / m) ^ ((3 : ℝ) / 2))) /
          ((5 * Real.sqrt 5 * Real.pi / constC2D Q2D_L2Sq) * δ ^ (-(3 : ℝ))) - 1)
      =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun δ : ℝ => δ)) ∧
    (∀ P : PhysicalParams, 0 < P.g → 0 < P.Cdd → 1 < epsDD P →
      P.gammaQF = (32 / 3) * P.g * Real.sqrt ((aS P) ^ 3 / Real.pi) * limaPelsterQ5 (epsDD P) →
      nBindDip P Q2D_L2Sq Q3D_L2Sq = nBindPhys Q2D_L2Sq Q3D_L2Sq (epsDD P)) :=
  theorem_1_c_dipolar_sharpening_proof hQ2D hHLS hW2D hW3D hr_third

/-- **Theorem 1(d) (Bulk-to-Finite-`N` Energy Bound & Large-`N` Ellipsoidal Rate, Eq. (3.10))**:
For untrapped (`V = 0`) `P` (`0 < α_eff`, `0 < γ_QF`), given O1, O2, O3 (`0 < Q2D_L2Sq`):
(1) for `N > 0`, `-N |e_eq| < N inf_{x ≥ 0} Φ_N(x) ≤ E_0(N) ≤ 0` (infimum `sInf` without asserting
attainment), where `inf_{x ≥ 0} Φ_N(x)` vanishes on `(0, N_floor]` and is strictly negative for
`N > N_floor`; (2) large-`N` envelope expansion with `O(N^{-1/3})` error;
(3) `E_0(N) / N → e_eq`, with total-energy upper bound `E_0(N) - N e_eq ≤ O(N^{2/3})` when
`C_dd = 0` and `E_0(N) - N e_eq ≤ O(N^{5/7} (log N)^{1/7})` when `0 < C_dd`. -/
theorem theorem_1_d_energy_bracket
    (P : PhysicalParams) (halpha : 0 < alphaEff P) (hgamma : 0 < P.gammaQF)
    {Q2D_L2Sq Q3D_L2Sq : ℝ} (hQ2D : 0 < Q2D_L2Sq)
    (hHLS : LiebHLS2D) (hW2D : Weinstein2D Q2D_L2Sq) (hW3D : SharpWeinstein3D Q3D_L2Sq) :
    let Ceff := constCEff P Q2D_L2Sq Q3D_L2Sq
    let Nfloor := nFloorUnified P Q2D_L2Sq Q3D_L2Sq
    let envMin := fun N : ℝ => sInf {y : ℝ | ∃ x : ℝ, 0 ≤ x ∧ y = energyEnvelopePhi P Ceff N x}
    (∀ N : ℝ, 0 < N →
      -N * |eEq P| < N * envMin N ∧
      N * envMin N ≤ groundEnergyFree P N ∧
      groundEnergyFree P N ≤ 0 ∧
      (N ≤ Nfloor → envMin N = 0) ∧
      (Nfloor < N → envMin N < 0)) ∧
    (fun N : ℝ => N * envMin N -
      (-N * |eEq P| + (P.hbar ^ 2 / (2 * P.mass)) * Ceff ^ (-(2 : ℝ) / 3) *
        (rhoEq P) ^ ((2 : ℝ) / 3) * N ^ ((1 : ℝ) / 3)))
      =O[atTop] (fun N : ℝ => N ^ (-(1 : ℝ) / 3)) ∧
    Tendsto (fun N : ℝ => groundEnergyFree P N / N) atTop (nhds (eEq P)) ∧
    (P.Cdd = 0 → ∃ C : ℝ, 0 < C ∧ ∀ᶠ (N : ℝ) in atTop,
      groundEnergyFree P N ≤ -N * |eEq P| + C * N ^ ((2 : ℝ) / 3)) ∧
    (0 < P.Cdd → ∃ C : ℝ, 0 < C ∧ ∀ᶠ (N : ℝ) in atTop,
      groundEnergyFree P N ≤ -N * |eEq P| + C * N ^ ((5 : ℝ) / 7) * (Real.log N) ^ ((1 : ℝ) / 7)) :=
  theorem_1_d_energy_bracket_proof P halpha hgamma hQ2D hHLS hW2D hW3D

/-! ## Corollary 1.1: Two-Sided Critical-Mass Corridors -/

/-- **Corollary 1.1 (Two-Sided Critical-Mass Corridors as `ε_dd → 1⁺` and `ε_dd → ∞`,
Eqs. (3.11)--(3.13))**:
For untrapped systems (`V = 0`) with fixed `0 < hbar, m, g, gammaQF`, given O1, O2, O3
(`0 < Q2D_L2Sq`): (1) free-space critical mass `N_c(ε) ≤ N_G(ε)` for all `ε > 1`;
(2) for the rescaled critical particle number `ñ_c(ε) := g^{5/2} N_c(ε) / (γ_QF (ħ²/m)^{3/2})`,
near-threshold corridor `δ = ε - 1 → 0⁺` between `(5√5 π / C_{2D}) δ^{-3} (1 + O(δ))` and
`(2^{25/4} π^{3/2}/√3)(6/5)^{5/2} √(log(1/δ)) δ^{-3} (1 + O(log log(1/δ)/log(1/δ)))`;
(3) purely dipolar corridor for `ñ_c(ε)` as `ε → ∞` between
`(5√5/2) Q3D_L2Sq ε^{-5/2}(1+O(ε^{-1}))` and `constCGInf ε^{-5/2}(1+O(ε^{-1}))`. -/
theorem corollary_1_1_corridors
    (hbar m g gammaQF : ℝ) (hh : 0 < hbar) (hm : 0 < m) (hg : 0 < g) (hgam : 0 < gammaQF)
    {Q2D_L2Sq Q3D_L2Sq : ℝ} (hQ2D : 0 < Q2D_L2Sq)
    (hHLS : LiebHLS2D) (hW2D : Weinstein2D Q2D_L2Sq) (hW3D : SharpWeinstein3D Q3D_L2Sq) :
    let Pof : ℝ → PhysicalParams := fun ε => mkDipolarParams hbar m g gammaQF ε hh hm hg hgam
    let normNc : ℝ → ℝ := fun ε =>
      g ^ ((5 : ℝ) / 2) * criticalMass (Pof ε) / (gammaQF * (hbar ^ 2 / m) ^ ((3 : ℝ) / 2))
    (∀ ε : ℝ, 1 < ε → criticalMass (Pof ε) ≤ nGaussUB (Pof ε)) ∧
    (∃ C1 C2 : ℝ, 0 < C1 ∧ 0 < C2 ∧
      ∀ᶠ (δ : ℝ) in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (5 * Real.sqrt 5 * Real.pi / constC2D Q2D_L2Sq) * (1 - C1 * δ) / δ ^ 3 ≤
          normNc (1 + δ) ∧
        normNc (1 + δ) ≤
          ((2 : ℝ) ^ ((25 : ℝ) / 4) * Real.pi ^ ((3 : ℝ) / 2) / Real.sqrt 3) *
            ((6 : ℝ) / 5) ^ ((5 : ℝ) / 2) * (Real.sqrt (Real.log (1 / δ)) / δ ^ 3) *
            (1 + C2 * Real.log (Real.log (1 / δ)) / Real.log (1 / δ))) ∧
    (∃ C3 C4 : ℝ, 0 < C3 ∧ 0 < C4 ∧
      ∀ᶠ (ε : ℝ) in atTop,
        (5 * Real.sqrt 5 / 2) * Q3D_L2Sq * ε ^ (-(5 : ℝ) / 2) * (1 - C3 / ε) ≤ normNc ε ∧
        normNc ε ≤ constCGInf * ε ^ (-(5 : ℝ) / 2) * (1 + C4 / ε)) :=
  corollary_1_1_corridors_proof hbar m g gammaQF hh hm hg hgam hQ2D hHLS hW2D hW3D

/-! ## Theorem 2: Pure Mean-Field Pancake-Trap Metastability vs. Contact Blowup -/

/-- **Theorem 2(a) (Global Unboundedness Below, `γ_QF = 0, C_dd > 3g ≥ 0`)**:
For every `N > 0`, `0 ≤ g`, `3g < C_dd`, `γ_QF = 0`, and positive axisymmetric harmonic trap
`V` (`V.IsAxisym`, `0 < V.omegaX`, `0 < V.omegaZ`), `E_MF` is unbounded below on `S_N`. -/
theorem theorem_2_a_unbounded_below
    (P : PhysicalParams) (V : TrapParams) (haxi : V.IsAxisym)
    (hg : 0 ≤ P.g) (hsup : 3 * P.g < P.Cdd) (hmf : P.gammaQF = 0)
    (hwP : 0 < V.omegaX) (hwZ : 0 < V.omegaZ)
    (N : ℝ) (hN : 0 < N) :
    ∀ M : ℝ, ∃ ψ : SigmaState3D, mass ψ.toH1State3D = N ∧ energyMF P V ψ.toH1State3D < M :=
  theorem_2_a_unbounded_below_proof P V haxi hg hsup hmf hwP hwZ N hN

/-- **Theorem 2(b) (Explicit `ω_z`-Independent Barrier, Interior Local Minimizer & `κ^{1/15}`
Pancake Scaling, Eqs. (4.2)--(4.3))**:
For pure mean-field supercritical dipolar couplings (`0 ≤ g, 3g < C_dd, γ_QF = 0`), given O1
(`LiebHLS2D`), O2 (`Weinstein2D`, `0 < Q2D_L2Sq`), and pure O6 (`CompactEmbeddingSigma` —
Cazenave 2003 Lemma 9.2.2, strong `L² ∩ L⁴` compactness and Hilbert weak l.s.c. without assuming
dipolar continuity): (1) `ω_z`-independent barrier Eq. (4.2) for positive axisymmetric traps and
states with `0 < mass ψ, 0 < kineticPerp P ψ`; (2) for positive axisymmetric traps and `0 < N`, an interior `T_⊥`-constrained local minimizer
on some ball `{T_⊥ ≤ R²}` (`R > 0`, without fixing `R` to the barrier maximizer) whenever
`c < c_bar` and `√(1 + 2β) < F_max(c)`;
(3) for each fixed `ω̄ = (ω_⊥² ω_z)^{1/3} > 0` with `κ = ω_z / ω_⊥`, existence of a unique
`κ_1 ∈ (0, 1]` satisfying both `E_int[ψ_0(κ_1)] = 0` (at unit mass) and the prolate/spherical
lower bound `N_stab a_dd / ā ≥ (c_bar / B_0) κ^{1/6}` for all `0 < κ ≤ κ_1` (without stating
`E_int[ψ_0] ≤ 0 ↔ κ ≤ κ_1`, standalone root uniqueness, or `ω̄`-independence of `κ_1`);
(4) at fixed `ω̄ > 0`, universal pancake lower bound `N_stab a_dd / ā ≥ C_inf κ^{1/15}` Eq. (4.3)
as `κ → ∞`. -/
theorem theorem_2_b_pancake_barrier_and_minimizer
    (P : PhysicalParams) (hg : 0 ≤ P.g) (hsup : 3 * P.g < P.Cdd) (hmf : P.gammaQF = 0)
    {Q2D_L2Sq : ℝ} (hQ2D : 0 < Q2D_L2Sq)
    (hHLS : LiebHLS2D) (hW2D : Weinstein2D Q2D_L2Sq)
    (hComp : ∀ V : TrapParams, V.IsAxisym → 0 < V.omegaX → 0 < V.omegaZ → CompactEmbeddingSigma V) :
    let B0 := pancakeB0 Q2D_L2Sq (etaStar P)
    let bCoeff := (1 / Real.sqrt (2 * Real.pi)) * (2 + 3 * P.g / P.Cdd)
    (∀ (V : TrapParams), V.IsAxisym → 0 < V.omegaX → 0 < V.omegaZ → ∀ ψ : SigmaState3D,
      0 < mass ψ.toH1State3D → 0 < kineticPerp P ψ.toH1State3D →
      let N := mass ψ.toH1State3D
      let D := N * aDD P / V.aPerp P
      let t := kineticPerp P ψ.toH1State3D / (N * P.hbar * V.omegaPerp)
      pancakeBarrierF (B0 * D) t ≤
        (energyMF P V ψ.toH1State3D - (1 / 2) * N * P.hbar * V.omegaZ) /
          (N * P.hbar * V.omegaPerp)) ∧
    (∀ (V : TrapParams), V.IsAxisym → 0 < V.omegaX → 0 < V.omegaZ → ∀ N : ℝ, 0 < N →
      let D := N * aDD P / V.aPerp P
      let c := B0 * D
      c < cBar → Real.sqrt (1 + 2 * pancakeBeta P D V.kappa) < pancakeFMax c →
      HasInteriorConstrainedMinimizer P V N) ∧
    (∀ (omegaBar : ℝ) (hwb : 0 < omegaBar),
      let Vof : ℝ → TrapParams := fun κ => mkRescaledTrap omegaBar κ hwb
      (∃! κ1 : ℝ, 0 < κ1 ∧ κ1 ≤ 1 ∧
        interactionEnergyFun P (hoGroundStateFun P (Vof κ1) 1) = 0 ∧
        ∀ κ : ℝ, 0 < κ → κ ≤ κ1 →
          ((((cBar / B0) * κ ^ ((1 : ℝ) / 6) * (Vof κ).aBar P / aDD P : ℝ) : EReal) ≤
            nStabPancake P (Vof κ))) ∧
      (∀ Cinf : ℝ, 0 < Cinf → Cinf < (8 / (729 * bCoeff * B0 ^ 4)) ^ ((1 : ℝ) / 5) →
        ∀ᶠ (κ : ℝ) in atTop,
          (((Cinf * κ ^ ((1 : ℝ) / 15) * (Vof κ).aBar P / aDD P : ℝ) : EReal) ≤
            nStabPancake P (Vof κ)))) :=
  theorem_2_b_pancake_barrier_and_minimizer_proof P hg hsup hmf hQ2D hHLS hW2D hComp

/-- **Theorem 2(c) (Contrasting Negative-Energy Gaussian Collapse Criterion for Attractive
Contact Gases, Eq. (4.4))**:
For an attractive contact BEC (`C_dd = 0, g < 0, γ_QF = 0`) in a positive axisymmetric trap `V`
(`κ = ω_z / ω_⊥`) with `N > 0` and isotropic width-`a_z` Gaussian `ψ_{a_z}`:
(1) `E_MF[ψ_{a_z}] < 0` iff `N |a_s| / ā > √(2π) (1 + 1/(2κ²)) κ^{-1/3}`;
(2) whenever `E_MF[ψ_{a_z}] < 0`, no global `C²` nonnegative variance trajectory `I` with
`I'(0) = 0` obeys the Glassey / Carles--Markowich--Sparber virial bound `I''(t) ≤ (6/m) E_MF[ψ_{a_z}]`. -/
theorem theorem_2_c_contact_collapse
    (P : PhysicalParams) (V : TrapParams) (haxi : V.IsAxisym)
    (hCdd : P.Cdd = 0) (hg : P.g < 0) (hmf : P.gammaQF = 0)
    (hwP : 0 < V.omegaX) (hwZ : 0 < V.omegaZ)
    (N : ℝ) (hN : 0 < N) :
    let ψaz := gaussTrialFun N (V.aZ P) (V.aZ P)
    let gradAz := gaussTrialGrad N (V.aZ P) (V.aZ P)
    let Eaz := energyFun P V ψaz gradAz
    (Eaz < 0 ↔
      Real.sqrt (2 * Real.pi) * (1 + 1 / (2 * V.kappa ^ 2)) * V.kappa ^ (-(1 : ℝ) / 3) <
        N * |aS P| / V.aBar P) ∧
    (Eaz < 0 →
      ¬ ∃ I : ℝ → ℝ, ContDiffOn ℝ 2 I (Set.Ici 0) ∧
        (∀ t : ℝ, 0 ≤ t → 0 ≤ I t) ∧
        HasDerivAt I 0 0 ∧
        (∀ t : ℝ, 0 ≤ t → deriv (deriv I) t ≤ (6 / P.mass) * Eaz)) :=
  theorem_2_c_contact_collapse_proof P V haxi hCdd hg hmf hwP hwZ N hN

/-! ## Theorem 3: Global Uniformity Threshold, Periodic Phase Separation, and Leggett Bounds -/

/-- **Theorem 3(a) (Global No-Modulation Theorem, `g ≥ C_dd / 3`)**:
For `0 < γ_QF` and `α_eff ≤ 0`:
(1) On `𝕋³_L`, for any `c_0 ∈ ℝ`, `ρ̄ > 0`, and `ψ : TorusState3D L` with `torusMass ψ = ρ̄ |Ω|`,
`torusUniformEnergy L P c0 ρ̄ ≤ torusEnergy P c0 ψ`, with equality iff `ψ` is uniform up to constant phase.
(2) On a periodic waveguide `Ω_wg`, for any `ψ : WaveguideState3D Lx Vwg` satisfying pure O4
(`DiamagneticWaveguide ψ`), there exists an `x`-independent uniformized state `ψ_u : WaveguideState3D Lx Vwg`
with density `waveguideRhoBar Lx ψ.psi` satisfying `waveguideEnergy P ψ_u ≤ waveguideEnergy P ψ`,
with strict inequality whenever `ψ` is not `x`-uniform a.e. (`¬ ∀ᵐ r, ‖ψ.psi r‖² = waveguideRhoBar Lx ψ.psi (r 1) (r 2)`). -/
theorem theorem_3_a_no_modulation
    (P : PhysicalParams) (hgamma : 0 < P.gammaQF) (hsub : alphaEff P ≤ 0) :
    (∀ (L : BoxParams) (c0 rhoBar : ℝ), 0 < rhoBar →
      ∀ ψ : TorusState3D L, torusMass ψ = rhoBar * L.vol →
        torusUniformEnergy L P c0 rhoBar ≤ torusEnergy P c0 ψ ∧
        (torusEnergy P c0 ψ = torusUniformEnergy L P c0 rhoBar ↔
          ∃ θ : ℝ, ∀ᵐ r ∂(volume.restrict L.domain),
            ψ.psi r = Complex.exp (Complex.I * (θ : ℂ)) * ((Real.sqrt rhoBar : ℝ) : ℂ))) ∧
    (∀ (Lx : ℝ) (Vwg : ℝ → ℝ → ℝ) (ψ : WaveguideState3D Lx Vwg),
      DiamagneticWaveguide ψ →
      ∃ ψu : WaveguideState3D Lx Vwg,
        (∀ r : Vec3, ψu.psi r = ((Real.sqrt (waveguideRhoBar Lx ψ.psi (r 1) (r 2)) : ℝ) : ℂ)) ∧
        waveguideEnergy P ψu ≤ waveguideEnergy P ψ ∧
        ((¬ ∀ᵐ r ∂(volume.restrict (waveguideDomain Lx)),
            ‖ψ.psi r‖ ^ 2 = waveguideRhoBar Lx ψ.psi (r 1) (r 2)) →
          waveguideEnergy P ψu < waveguideEnergy P ψ)) :=
  theorem_3_a_no_modulation_proof P hgamma hsub

/-- **Theorem 3(b) (Sharp Thermodynamic-Limit Global-Uniformity Threshold, Eq. (5.1))**:
For `0 < α_eff` and `0 < γ_QF` on `𝕋³_L`: (1) exact LHY melting identity Eq. (5.1) and global
uniqueness of the uniform superfluid for every `ρ̄ ≥ ρ_eq` (`torusMass ψ = ρ̄ |Ω|`);
(2) sharpness for every `0 < ρ̄ < ρ_eq` and fixed `L_z > 0` via a `z`-independent (`∂_z ψ = 0`)
lower-energy competitor for sufficiently large `min(L_x, L_y)`. -/
theorem theorem_3_b_uniformity_threshold
    (P : PhysicalParams) (halpha : 0 < alphaEff P) (hgamma : 0 < P.gammaQF) :
    (∀ (L : BoxParams) (c0 rhoBar : ℝ), rhoEq P ≤ rhoBar →
      ∀ ψ : TorusState3D L, torusMass ψ = rhoBar * L.vol →
        torusEnergy P c0 ψ - torusUniformEnergy L P c0 rhoBar =
          torusKinetic P ψ +
          ((3 / 5) * P.gammaQF * Real.sqrt rhoBar - alphaEff P / 2) *
            (∫ r in L.domain, (‖ψ.psi r‖ ^ 2 - rhoBar) ^ 2) +
          (P.Cdd / (2 * L.vol)) *
            (∑' n : Fin 3 → ℤ, if n = 0 then 0 else
              kHatZSq (L.kVec n) * ‖torusRhoHat L ψ.psi n‖ ^ 2) +
          (P.gammaQF / 5) *
            (∫ r in L.domain,
              ‖ψ.psi r‖ ^ 2 * (‖ψ.psi r‖ - Real.sqrt rhoBar) ^ 2 *
                (2 * ‖ψ.psi r‖ + Real.sqrt rhoBar)) ∧
        torusKinetic P ψ ≤ torusEnergy P c0 ψ - torusUniformEnergy L P c0 rhoBar ∧
        (torusEnergy P c0 ψ = torusUniformEnergy L P c0 rhoBar ↔
          ∃ θ : ℝ, ∀ᵐ r ∂(volume.restrict L.domain),
            ψ.psi r = Complex.exp (Complex.I * (θ : ℂ)) * ((Real.sqrt rhoBar : ℝ) : ℂ))) ∧
    (∀ (c0 rhoBar Lz : ℝ), 0 < rhoBar → rhoBar < rhoEq P → 0 < Lz →
      ∃ Lmin : ℝ, 0 < Lmin ∧ ∀ (L : BoxParams),
        Lmin ≤ L.Lx → Lmin ≤ L.Ly → L.Lz = Lz →
        ∃ ψ : TorusState3D L,
          torusMass ψ = rhoBar * L.vol ∧
          (∀ r : Vec3, ψ.grad r 2 = 0) ∧
          torusEnergy P c0 ψ < torusUniformEnergy L P c0 rhoBar) :=
  theorem_3_b_uniformity_threshold_proof P halpha hgamma

/-- **Theorem 3(c) (Sufficient Finite-Period Uniformity Criterion & Leggett Contrast Couplings,
Eqs. (5.2)--(5.4))**:
For `0 < α_eff`, `0 < γ_QF`:
(1) `M(ρ̄) > 0` for `0 < ρ̄ < ρ_eq`, `M(ρ̄) → 0` as `ρ̄ ↑ ρ_eq`, `M(ρ̄)/ρ̄ → |e_eq|` as `ρ̄ ↓ 0`;
(2) for `0 < ρ̄ < ρ_eq` and `torusMass ψ = ρ̄ |Ω|`, global uniqueness whenever
`(ħ² k_min² / (4m)) ρ̄ ≥ M(ρ̄)` given O4 (`DiamagneticTorus`);
(3) for `0 < ρ̄`, `torusMass ψ = ρ̄ |Ω|`, and `f_s ∈ [0, f_s^{Leg}]`,
`f_s ≤ f_s^{Leg} ≤ ū_1² / ρ̄`, `f_s (L_x⁻¹ ∫ |ρ_1^{avg}/ρ̄ - 1|)² ≤ 1 - f_s`, and—when
`E[ψ] ≤ E_unif` and O4 (`DiamagneticTorus`) holds—energetic contrast ceiling Eq. (5.4). -/
theorem theorem_3_c_finite_period_and_leggett
    (P : PhysicalParams) (halpha : 0 < alphaEff P) (hgamma : 0 < P.gammaQF) :
    (∀ rhoBar : ℝ, 0 < rhoBar → rhoBar < rhoEq P → 0 < finitePeriodM P rhoBar) ∧
    Tendsto (finitePeriodM P) (nhdsWithin (rhoEq P) (Set.Iio (rhoEq P))) (nhds 0) ∧
    Tendsto (fun rhoBar => finitePeriodM P rhoBar / rhoBar)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds |eEq P|) ∧
    (∀ (L : BoxParams) (c0 rhoBar : ℝ), 0 < rhoBar → rhoBar < rhoEq P →
      finitePeriodM P rhoBar ≤ (P.hbar ^ 2 * L.kMin ^ 2 / (4 * P.mass)) * rhoBar →
      ∀ ψ : TorusState3D L, torusMass ψ = rhoBar * L.vol → DiamagneticTorus P ψ →
        torusUniformEnergy L P c0 rhoBar ≤ torusEnergy P c0 ψ ∧
        (torusEnergy P c0 ψ = torusUniformEnergy L P c0 rhoBar ↔
          ∃ θ : ℝ, ∀ᵐ r ∂(volume.restrict L.domain),
            ψ.psi r = Complex.exp (Complex.I * (θ : ℂ)) * ((Real.sqrt rhoBar : ℝ) : ℂ))) ∧
    (∀ (L : BoxParams) (c0 rhoBar fs : ℝ), 0 < rhoBar →
      ∀ ψ : TorusState3D L, torusMass ψ = rhoBar * L.vol →
        0 ≤ fs → fs ≤ leggettUpperBound ψ rhoBar →
        leggettUpperBound ψ rhoBar ≤ (uBar1 ψ) ^ 2 / rhoBar ∧
        fs * (L.Lx⁻¹ * intervalIntegral (fun x => |rho1Avg ψ x / rhoBar - 1|)
          0 L.Lx volume) ^ 2 ≤ 1 - fs ∧
        (torusEnergy P c0 ψ ≤ torusUniformEnergy L P c0 rhoBar → DiamagneticTorus P ψ →
          1 - (uBar1 ψ) ^ 2 / rhoBar ≤
            (2 * P.mass * L.Lx ^ 2 / (2 * Real.pi * P.hbar) ^ 2) *
              (eBulk P rhoBar - eEq P))) :=
  theorem_3_c_finite_period_and_leggett_proof P halpha hgamma

/-! ## Theorem 4: Collective-Mode Second Variations, Dipolar-Compass Tilt & Hyperbolic Scissors -/

/-- **Theorem 4(a) (Exact 3D Monopole, Quadrupole & `2 × 2` Coupled Breathing Second Variations,
Eqs. (6.1)--(6.2))**:
Unconditional closed-form variational identities for any `P`, axisymmetric/free trap `V`
(`V.IsAxisym`), and nonzero `ψ0 : H1State3D` in `Σ_V(ℝ³)` (`InEnergySpace V ψ0`):
(1) If scaling-stationary, `d²/dλ² E[ψ_λ]|_1 = 10 E_ext - 2 T + (27/4) E_LHY` (the monopole
sum-rule numerator of Eq. (6.1)); in free space with `E[ψ0] < 0`, `(5/2) T < (27/4) E_LHY - 2 T`.
(2) For `ψ_σ(x, y, z) = ψ(σ^{-1/2} x, σ^{-1/2} y, σ z)`, contact & LHY cancel identically and
`d²/dσ² E[ψ_σ]|_1 = 2 T + 6 V_z + R_dd[ρ0]` (Eq. (6.2)), with kernel `u(1-u)(1-3u) > 0`
on `(0, 1/3)` and `< 0` on `(1/3, 1)`.
(3) For any `m_⊥ > 0, m_z > 0` and real symmetric `2 × 2` Hessian `(K11, K12, K22)`, the
Rayleigh quotient `(c1² K11 + 2 c1 c2 K12 + c2² K22) / (c1² m_⊥ + c2² m_z)` over `(c1, c2) ≠ 0`
is bracketed sharply by the generalized eigenvalues `ω_-² ≤ ω_+²` solving
`ω_-² + ω_+² = K11/m_⊥ + K22/m_z` and `ω_-² ω_+² = (K11 K22 - K12²) / (m_⊥ m_z)`. -/
theorem theorem_4_a_breathing_bounds
    (P : PhysicalParams) (V : TrapParams) (haxi : V.IsAxisym)
    (ψ0 : H1State3D) (hE : InEnergySpace V ψ0) (hmass : 0 < mass ψ0) :
    (IsScalingStationary P V ψ0 →
      deriv (deriv (isoEnergy P V ψ0)) 1 =
        10 * trapEnergy P V ψ0 - 2 * kinetic P ψ0 + (27 / 4) * lhyEnergy P ψ0 ∧
      (V.IsFree → energyFree P ψ0 < 0 →
        (5 / 2) * kinetic P ψ0 < (27 / 4) * lhyEnergy P ψ0 - 2 * kinetic P ψ0)) ∧
    (deriv (deriv (shearEnergy P V ψ0)) 1 =
      2 * kinetic P ψ0 + 6 * trapZ P V ψ0 + quadrupoleDipolarR P ψ0) ∧
    (∀ u : ℝ, 0 < u → u < 1 / 3 → 0 < u * (1 - u) * (1 - 3 * u)) ∧
    (∀ u : ℝ, 1 / 3 < u → u < 1 → u * (1 - u) * (1 - 3 * u) < 0) ∧
    (∀ (mPerp mZ K11 K12 K22 : ℝ), 0 < mPerp → 0 < mZ →
      ∃ ωMinusSq ωPlusSq : ℝ, ωMinusSq ≤ ωPlusSq ∧
        ωMinusSq + ωPlusSq = K11 / mPerp + K22 / mZ ∧
        ωMinusSq * ωPlusSq = (K11 * K22 - K12 ^ 2) / (mPerp * mZ) ∧
        (∀ c1 c2 : ℝ, c1 ≠ 0 ∨ c2 ≠ 0 →
          ωMinusSq ≤ (c1 ^ 2 * K11 + 2 * c1 * c2 * K12 + c2 ^ 2 * K22) /
            (c1 ^ 2 * mPerp + c2 ^ 2 * mZ) ∧
          (c1 ^ 2 * K11 + 2 * c1 * c2 * K12 + c2 ^ 2 * K22) /
            (c1 ^ 2 * mPerp + c2 ^ 2 * mZ) ≤ ωPlusSq) ∧
        (∃ c1 c2 : ℝ, (c1 ≠ 0 ∨ c2 ≠ 0) ∧
          (c1 ^ 2 * K11 + 2 * c1 * c2 * K12 + c2 ^ 2 * K22) /
            (c1 ^ 2 * mPerp + c2 ^ 2 * mZ) = ωMinusSq) ∧
        (∃ c1 c2 : ℝ, (c1 ≠ 0 ∨ c2 ≠ 0) ∧
          (c1 ^ 2 * K11 + 2 * c1 * c2 * K12 + c2 ^ 2 * K22) /
            (c1 ^ 2 * mPerp + c2 ^ 2 * mZ) = ωPlusSq)) :=
  theorem_4_a_breathing_bounds_proof P V haxi ψ0 hE hmass

/-- **Theorem 4(b) (Exact Dipolar-Compass Rotational Stiffness, Tilt Instability &
Thomson--Dirichlet Rotational-Susceptibility Bracket, Eqs. (6.3)--(6.5))**:
Unconditional for any `P`, axisymmetric/free trap `V` (`V.IsAxisym`), and nonzero `ψ0 : H1State3D`
in `Σ_V(ℝ³)` (`InEnergySpace V ψ0`):
(1) `d²/dθ² E[U_θ ψ0]|_0 = κ_trap + κ_dd[ρ0]` (with `κ_trap = 0` when `V.IsFree`);
(2) if `IsAxisymmetricSpectral ψ0`, then `κ_dd[ρ0] = -3 E_dd[ρ0]` identically (Eq. (6.3)), and
whenever `κ_trap < 3 E_dd[ρ0]`, `ψ0` cannot be a local minimizer along `θ ↦ U_θ ψ0`;
(3) when `ψ0 : SigmaState3D` with `0 < ⟨x² + z²⟩`, the Thomson--Dirichlet dual susceptibility
satisfies `Θ_y^{irrot} ≤ Θ_y ≤ I_y^{rig}` (Eq. (6.4)). -/
theorem theorem_4_b_compass_tilt_and_inertia
    (P : PhysicalParams) (V : TrapParams) (haxi : V.IsAxisym)
    (ψ0 : H1State3D) (hE : InEnergySpace V ψ0) (hmass : 0 < mass ψ0) :
    deriv (deriv (rotateYEnergy P V ψ0)) 0 =
      (if V.IsFree then 0 else kappaTrap P V ψ0) + kappaDipolar P ψ0 ∧
    (IsAxisymmetricSpectral ψ0 →
      kappaDipolar P ψ0 = -3 * dipolarEnergy P ψ0 ∧
      ((if V.IsFree then 0 else kappaTrap P V ψ0) < 3 * dipolarEnergy P ψ0 →
        ¬ IsLocalMin (rotateYEnergy P V ψ0) 0)) ∧
    (MemLp (fun r : Vec3 => (‖r‖ : ℂ) * ψ0.psi r) 2 volume →
      0 < densityMoment ψ0 (fun r => (r 0) ^ 2 + (r 2) ^ 2) →
      inertiaIrrotY P ψ0 ≤ thomsonSusceptibilityY P ψ0 ∧
      thomsonSusceptibilityY P ψ0 ≤ inertiaRigidY P ψ0) :=
  theorem_4_b_compass_tilt_and_inertia_proof P V haxi ψ0 hE hmass

/-- **Theorem 4(c) (Closed-Form Volume-Preserving Hyperbolic-Shear Scissors Second Variation,
Eqs. (6.6)--(6.7))**:
Unconditional for any `P`, axisymmetric/free trap `V` (`V.IsAxisym`), and nonzero `ψ0 : SigmaState3D`:
(1) Contact and LHY energies are constant along `η ↦ ψ_η^{hyp}`;
(2) `d²/dη² E[ψ_η^{hyp}]|_0 = (ω_⊥² + ω_z²) I_y^{rig} + 4(T_x + T_z) + S_dd[ρ0]` (Eq. (6.6));
(3) for axisymmetric `ρ0`, `S_dd[ρ0]` simplifies to Eq. (6.7);
(4) for `0 < P.Cdd`, axisymmetric `ψ0`, and `η[ρ0] < 1/3`,
`|S_dd[ρ0] / (-3 E_dd[ρ0]) - 1| ≤ 22 η[ρ0] / (1 - 3 η[ρ0])`. -/
theorem theorem_4_c_hyperbolic_scissors
    (P : PhysicalParams) (V : TrapParams) (haxi : V.IsAxisym)
    (ψ0 : SigmaState3D) (hmass : 0 < mass ψ0.toH1State3D) :
    (∀ η : ℝ,
      contactEnergyFun P (hypShearFun η ψ0.psi) = contactEnergy P ψ0.toH1State3D ∧
      lhyEnergyFun P (hypShearFun η ψ0.psi) = lhyEnergy P ψ0.toH1State3D) ∧
    deriv (deriv (hypShearEnergy P V ψ0.toH1State3D)) 0 =
      (V.omegaPerp ^ 2 + V.omegaZ ^ 2) * inertiaRigidY P ψ0.toH1State3D +
        4 * (kineticJ P ψ0.toH1State3D 0 + kineticJ P ψ0.toH1State3D 2) +
        scissorsDipolarS P ψ0.toH1State3D ∧
    (IsAxisymmetricSpectral ψ0.toH1State3D →
      scissorsDipolarS P ψ0.toH1State3D =
        (P.Cdd / 2) *
          ((∫ k : Vec3,
            (1 - 9 * kHatZSq k + 22 * (kHatZSq k) ^ 2 - 16 * (kHatZSq k) ^ 3) *
              ‖rhoHat ψ0.toH1State3D k‖ ^ 2) / (2 * Real.pi) ^ 3)) ∧
    (0 < P.Cdd → IsAxisymmetricSpectral ψ0.toH1State3D →
      axialSpectralFraction ψ0.toH1State3D < 1 / 3 →
      |scissorsDipolarS P ψ0.toH1State3D / (-3 * dipolarEnergy P ψ0.toH1State3D) - 1| ≤
        22 * axialSpectralFraction ψ0.toH1State3D /
          (1 - 3 * axialSpectralFraction ψ0.toH1State3D)) :=
  theorem_4_c_hyperbolic_scissors_proof P V haxi ψ0 hmass

/-! ## Theorem 5: Binary Bose--Bose and Dipolar Mixtures -/

/-- **Theorem 5(a) (Explicit `L²` Density-Locking Bound, Eq. (7.3))**:
Unconditional for non-dipolar (`d_1 = d_2 = 0`) binary mixtures with `0 < g_{11}, g_{22}`,
`δg < 0`, any `E_LHY ≥ 0`, and any nonzero `(ψ1, ψ2)` (`0 < mass ψ1 + mass ψ2`) whose kinetic
plus contact interaction plus `E_LHY` satisfies `E_bin ≤ 0`: `0 < mass ψ1`, `0 < mass ψ2`, and
`‖√g_{11} ρ_1 - √g_{22} ρ_2‖₂² / ‖√g_{11} ρ_1 + √g_{22} ρ_2‖₂² < |δg| / (2√(g_{11}g_{22}) + |δg|)`. -/
theorem theorem_5_a_density_lock
    (B : BinaryParams) (hg11 : 0 < B.g11) (hg22 : 0 < B.g22) (hdg : binaryDeltaG B < 0)
    (ELHY : ℝ) (hELHY : 0 ≤ ELHY)
    (ψ1 ψ2 : H1State3D) (hnonzero : 0 < mass ψ1 + mass ψ2)
    (hbind : binaryKinetic B ψ1 ψ2 + binaryContactInt B ψ1 ψ2 + ELHY ≤ 0) :
    0 < mass ψ1 ∧
    0 < mass ψ2 ∧
    (∫ r : Vec3, (Real.sqrt B.g11 * rho ψ1 r - Real.sqrt B.g22 * rho ψ2 r) ^ 2) /
      (∫ r : Vec3, (Real.sqrt B.g11 * rho ψ1 r + Real.sqrt B.g22 * rho ψ2 r) ^ 2) <
      |binaryDeltaG B| / (2 * Real.sqrt (B.g11 * B.g22) + |binaryDeltaG B|) :=
  theorem_5_a_density_lock_proof B hg11 hg22 hdg ELHY hELHY ψ1 ψ2 hnonzero hbind

/-- **Theorem 5(b) (Explicit Off-Stoichiometry Binding & Stationarity Floors, Eq. (7.4))**:
For untrapped (`V = 0`), non-dipolar (`d_1 = d_2 = 0`) binary mixtures with `0 < g_{11}, g_{22}`,
`δg < 0`, `0 < γ_B`, given O3 (`SharpWeinstein3D Q3D_L2Sq`):
(1) for nonzero `(ψ1, ψ2)` (`0 < N_1 + N_2`), `E_bin ≤ 0 → N_{crit}^{bin} < √(N_1 N_2)` and
`(√r + r^{-1/2}) N_{crit}^{bin} < N_1 + N_2`;
(2) for nonzero `(ψ1, ψ2)` (`0 < N_1 + N_2`), untrapped binary isotropic scaling stationarity
(`IsBinaryScalingStationary B ψ1 ψ2`) `→ √(2/3) N_{crit}^{bin} < √(N_1 N_2)`;
(3) symmetric equal-mass specialization (`g_{11} = g_{22} = g_0, m_1 = m_2 = m_0`):
`2 N_{crit}^{bin} = N_{bind}^{iso}(g_eff = δg/2, C_dd = 0, γ_QF = γ_B g_0^{5/2})`. -/
theorem theorem_5_b_binary_floor
    (B : BinaryParams) (hg11 : 0 < B.g11) (hg22 : 0 < B.g22)
    (hdg : binaryDeltaG B < 0) (hgamB : 0 < B.gammaB)
    {Q3D_L2Sq : ℝ} (hW3D : SharpWeinstein3D Q3D_L2Sq) :
    (∀ ψ1 ψ2 : H1State3D, 0 < mass ψ1 + mass ψ2 → binaryEnergyPetrov B ψ1 ψ2 ≤ 0 →
      nCritBin B Q3D_L2Sq < Real.sqrt (mass ψ1 * mass ψ2) ∧
      (let r := mass ψ1 / mass ψ2
       (Real.sqrt r + (Real.sqrt r)⁻¹) * nCritBin B Q3D_L2Sq < mass ψ1 + mass ψ2)) ∧
    (∀ ψ1 ψ2 : H1State3D, 0 < mass ψ1 + mass ψ2 → IsBinaryScalingStationary B ψ1 ψ2 →
      Real.sqrt (2 / 3) * nCritBin B Q3D_L2Sq < Real.sqrt (mass ψ1 * mass ψ2)) ∧
    (∀ (g0 m0 : ℝ) (hg0 : 0 < g0) (hm0 : 0 < m0),
      B.g11 = g0 → B.g22 = g0 → B.m1 = m0 → B.m2 = m0 →
      2 * nCritBin B Q3D_L2Sq = nBindIso (mkEffBinaryParams B g0 m0 hg0 hm0) Q3D_L2Sq) :=
  theorem_5_b_binary_floor_proof B hg11 hg22 hdg hgamB hW3D

/-- **Theorem 5(c) (Exact 3D Dipolar-Mixture Mean-Field Stability & Miscibility Trichotomy,
Eq. (7.1))**:
Unconditional for any `B : BinaryParams` (mean-field functional, `γ_B = 0`, where
`G(0)_{ij} := g_{ij} - (1/3) d_i d_j`):
(0) Borderline `G(0) ≽ 0`: `0 ≤ E_int^{dip}` on `ℝ³`;
(1) Case 1 (`G(0) ≻ 0`): `0 ≤ E_int^{dip}` on `ℝ³` and unique uniform miscible ground state on
`𝕋³_L` (for `0 ≤ ρ_1, ρ_2` and `torusMass ψ_i = ρ_i |Ω|`);
(2) Case 2 (`g̃_{11}, g̃_{22} ≥ 0, g̃_{12} > √(g̃_{11}g̃_{22})`): `0 ≤ E_int^{dip}` on `ℝ³`, yet
for `0 < ρ_1, ρ_2` and fixed `L_z > 0`, `z`-uniform (`∂_z ψ_1 = ∂_z ψ_2 = 0`) lower-energy
competitors exist on `𝕋³_L` for sufficiently large `max(L_x, L_y)`;
(3) Case 3 (collapse): unbounded below on `ℝ³` for all `N_1, N_2 > 0`;
(4) unconditionally for any `B`, single-component unboundedness criteria for `N_1 > 0` and
`N_2 > 0`, and no nonzero `(ψ1, ψ2) : H1State3D × H1State3D` (`0 < N_1 + N_2`) is a local
minimizer along isotropic scaling `λ ↦ E_MF^{dip}[ψ1_λ, ψ2_λ]`. -/
theorem theorem_5_c_dipolar_trichotomy (B : BinaryParams) :
    (0 ≤ gTilde11 B → 0 ≤ gTilde22 B → (gTilde12 B) ^ 2 ≤ gTilde11 B * gTilde22 B →
      ∀ ψ1 ψ2 : H1State3D, 0 ≤ binaryDipolarInt B ψ1 ψ2) ∧
    (0 < gTilde11 B → 0 < gTilde22 B → |gTilde12 B| < Real.sqrt (gTilde11 B * gTilde22 B) →
      (∀ ψ1 ψ2 : H1State3D, 0 ≤ binaryDipolarInt B ψ1 ψ2) ∧
      (∀ (L : BoxParams) (c0Val rho1 rho2 : ℝ), 0 ≤ rho1 → 0 ≤ rho2 →
        ∀ ψ1 ψ2 : TorusState3D L,
          torusMass ψ1 = rho1 * L.vol → torusMass ψ2 = rho2 * L.vol →
          c0Val ≤ binaryTorusDipolarMF B c0Val ψ1 ψ2 ∧
          (binaryTorusDipolarMF B c0Val ψ1 ψ2 = c0Val ↔
            (∃ θ1 : ℝ, ∀ᵐ r ∂(volume.restrict L.domain),
              ψ1.psi r = Complex.exp (Complex.I * (θ1 : ℂ)) * ((Real.sqrt rho1 : ℝ) : ℂ)) ∧
            (∃ θ2 : ℝ, ∀ᵐ r ∂(volume.restrict L.domain),
              ψ2.psi r = Complex.exp (Complex.I * (θ2 : ℂ)) * ((Real.sqrt rho2 : ℝ) : ℂ))))) ∧
    (0 ≤ gTilde11 B → 0 ≤ gTilde22 B → Real.sqrt (gTilde11 B * gTilde22 B) < gTilde12 B →
      (∀ ψ1 ψ2 : H1State3D, 0 ≤ binaryDipolarInt B ψ1 ψ2) ∧
      (∀ (c0Val rho1 rho2 Lz : ℝ), 0 < rho1 → 0 < rho2 → 0 < Lz →
        ∃ Lmax : ℝ, 0 < Lmax ∧ ∀ (L : BoxParams),
          Lmax ≤ max L.Lx L.Ly → L.Lz = Lz →
          ∃ ψ1 ψ2 : TorusState3D L,
            torusMass ψ1 = rho1 * L.vol ∧ torusMass ψ2 = rho2 * L.vol ∧
            (∀ r : Vec3, ψ1.grad r 2 = 0 ∧ ψ2.grad r 2 = 0) ∧
            binaryTorusDipolarMF B c0Val ψ1 ψ2 < c0Val)) ∧
    ((gTilde11 B < 0 ∨ gTilde22 B < 0 ∨
        (0 ≤ gTilde11 B ∧ 0 ≤ gTilde22 B ∧ gTilde12 B < -Real.sqrt (gTilde11 B * gTilde22 B))) →
      ∀ (N1 N2 : ℝ), 0 < N1 → 0 < N2 → ∀ M : ℝ,
        ∃ ψ1 ψ2 : H1State3D, mass ψ1 = N1 ∧ mass ψ2 = N2 ∧ binaryDipolarMF B ψ1 ψ2 < M) ∧
    (∀ (N1 : ℝ), 0 < N1 →
      ((∀ M : ℝ, ∃ ψ1 : H1State3D, mass ψ1 = N1 ∧
        (B.hbar ^ 2 / (2 * B.m1)) * gradFullNormSq ψ1 +
        (1 / 2) * ((∫ k : Vec3, (B.g11 + (kHatZSq k - 1 / 3) * B.d1 ^ 2) *
          ‖rhoHat ψ1 k‖ ^ 2) / (2 * Real.pi) ^ 3) < M) ↔ gTilde11 B < 0)) ∧
    (∀ (N2 : ℝ), 0 < N2 →
      ((∀ M : ℝ, ∃ ψ2 : H1State3D, mass ψ2 = N2 ∧
        (B.hbar ^ 2 / (2 * B.m2)) * gradFullNormSq ψ2 +
        (1 / 2) * ((∫ k : Vec3, (B.g22 + (kHatZSq k - 1 / 3) * B.d2 ^ 2) *
          ‖rhoHat ψ2 k‖ ^ 2) / (2 * Real.pi) ^ 3) < M) ↔ gTilde22 B < 0)) ∧
    (∀ ψ1 ψ2 : H1State3D, 0 < mass ψ1 + mass ψ2 →
      ¬ IsLocalMin (binaryDipolarIsoMF B ψ1 ψ2) 1) :=
  theorem_5_c_dipolar_trichotomy_proof B

end DipolarFluid
