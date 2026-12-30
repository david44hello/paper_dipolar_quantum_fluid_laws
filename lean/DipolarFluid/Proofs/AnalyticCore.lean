-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DipolarFluid.Proofs.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.Pi

open scoped Classical
open MeasureTheory Filter Topology

@[expose] public section

namespace DipolarFluid

/-!
# Core Analytic Bridges: Integrability, Linear Change of Variables, Separable 3D Integrals, and Hölder
-/

/-! ## 1. Integrability and Nonnegativity for `H1State3D` -/

lemma rho_nonneg (ψ : H1State3D) (r : Vec3) : 0 ≤ rho ψ r :=
  sq_nonneg _

lemma rho_integrable (ψ : H1State3D) : Integrable (rho ψ) volume := by
  have h := ψ.memLp_psi.integrable_norm_rpow (by norm_num) (by norm_num)
  have heq : (fun r : Vec3 => ‖ψ.psi r‖ ^ ENNReal.toReal 2) = rho ψ := by
    ext r; unfold rho rhoFun; simp
  rwa [heq] at h

lemma rho_sq_integrable (ψ : H1State3D) :
    Integrable (fun r : Vec3 => (rho ψ r) ^ 2) volume := by
  have h := ψ.memLp_four.integrable_norm_rpow (by norm_num) (by norm_num)
  have heq : (fun r : Vec3 => ‖ψ.psi r‖ ^ ENNReal.toReal 4) = (fun r : Vec3 => (rho ψ r) ^ 2) := by
    ext r
    unfold rho rhoFun
    rw [ENNReal.toReal_ofNat, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  rwa [heq] at h

lemma rho_lhy_integrable (ψ : H1State3D) :
    Integrable (fun r : Vec3 => (rho ψ r) ^ ((5 : ℝ) / 2)) volume := by
  have h := ψ.memLp_five.integrable_norm_rpow (by norm_num) (by norm_num)
  have heq : (fun r : Vec3 => ‖ψ.psi r‖ ^ ENNReal.toReal 5) =
      (fun r : Vec3 => (rho ψ r) ^ ((5 : ℝ) / 2)) := by
    ext r
    unfold rho rhoFun
    rw [ENNReal.toReal_ofNat, ← Real.rpow_natCast ‖ψ.psi r‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  rwa [heq] at h

lemma mass_nonneg (ψ : H1State3D) : 0 ≤ mass ψ :=
  integral_nonneg (rho_nonneg ψ)

lemma rhoL2Sq_nonneg (ψ : H1State3D) : 0 ≤ rhoL2Sq ψ :=
  integral_nonneg (fun _ => sq_nonneg _)

lemma lhyIntegral_nonneg (ψ : H1State3D) : 0 ≤ lhyIntegralFun ψ.psi :=
  integral_nonneg (fun _ => Real.rpow_nonneg (sq_nonneg _) _)

lemma gradNormSq_nonneg (ψ : H1State3D) (j : Fin 3) : 0 ≤ gradNormSq ψ j :=
  integral_nonneg (fun _ => sq_nonneg _)

lemma gradPerpNormSq_nonneg (ψ : H1State3D) : 0 ≤ gradPerpNormSq ψ :=
  add_nonneg (gradNormSq_nonneg ψ 0) (gradNormSq_nonneg ψ 1)

lemma gradFullNormSq_nonneg (ψ : H1State3D) : 0 ≤ gradFullNormSq ψ :=
  add_nonneg (add_nonneg (gradNormSq_nonneg ψ 0) (gradNormSq_nonneg ψ 1)) (gradNormSq_nonneg ψ 2)

lemma kineticJ_nonneg (P : PhysicalParams) (ψ : H1State3D) (j : Fin 3) : 0 ≤ kineticJ P ψ j :=
  mul_nonneg (div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two P.hmass.le)) (gradNormSq_nonneg ψ j)

lemma kineticPerp_nonneg (P : PhysicalParams) (ψ : H1State3D) : 0 ≤ kineticPerp P ψ :=
  add_nonneg (kineticJ_nonneg P ψ 0) (kineticJ_nonneg P ψ 1)

lemma kineticZ_nonneg (P : PhysicalParams) (ψ : H1State3D) : 0 ≤ kineticZ P ψ :=
  kineticJ_nonneg P ψ 2

lemma kinetic_nonneg (P : PhysicalParams) (ψ : H1State3D) : 0 ≤ kinetic P ψ :=
  add_nonneg (kineticPerp_nonneg P ψ) (kineticZ_nonneg P ψ)

lemma lhyEnergy_nonneg (P : PhysicalParams) (ψ : H1State3D) : 0 ≤ lhyEnergy P ψ :=
  mul_nonneg (mul_nonneg (by norm_num) P.hgamma) (lhyIntegral_nonneg ψ)

lemma rhoL2Sq_pos_of_mass_pos {ψ : H1State3D} (hm : 0 < mass ψ) : 0 < rhoL2Sq ψ := by
  by_contra hle
  push Not at hle
  have hzero : rhoL2Sq ψ = 0 := le_antisymm hle (rhoL2Sq_nonneg ψ)
  have hae : ∀ᵐ r ∂volume, (rho ψ r) ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (rho_sq_integrable ψ)).mp hzero
  have hae0 : ∀ᵐ r ∂volume, rho ψ r = 0 := hae.mono (fun r hr => sq_eq_zero_iff.mp hr)
  have hm0 : mass ψ = 0 := by
    unfold mass massFun
    exact integral_eq_zero_of_ae hae0
  linarith

/-! ## 2. Exact Hölder `(3, 3/2)` Inequality `‖ρ‖₂⁶ ≤ N · ‖ψ‖₅¹⁰` -/

lemma holder_rho_sq_le (ψ : H1State3D) :
    (rhoL2Sq ψ) ^ 3 ≤ mass ψ * (lhyIntegralFun ψ.psi) ^ 2 := by
  by_cases hI : lhyIntegralFun ψ.psi = 0
  · have hae : ∀ᵐ r ∂volume, (rho ψ r) ^ ((5 : ℝ) / 2) = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun r => Real.rpow_nonneg (rho_nonneg ψ r) _)
        (rho_lhy_integrable ψ)).mp hI
    have hae0 : ∀ᵐ r ∂volume, rho ψ r = 0 := hae.mono fun r hr => by
      by_contra hne
      have hpos : 0 < rho ψ r := lt_of_le_of_ne (rho_nonneg ψ r) (Ne.symm hne)
      exact (Real.rpow_pos_of_pos hpos _).ne' hr
    have hL : rhoL2Sq ψ = 0 := by
      unfold rhoL2Sq rhoL2SqFun
      exact integral_eq_zero_of_ae (hae0.mono fun r hr => by simp [rho] at hr; simp [hr])
    rw [hL, hI]; norm_num
  · have hI_pos : 0 < lhyIntegralFun ψ.psi :=
      lt_of_le_of_ne (lhyIntegral_nonneg ψ) (Ne.symm hI)
    by_cases hN : mass ψ = 0
    · have hae : ∀ᵐ r ∂volume, rho ψ r = 0 :=
        (integral_eq_zero_iff_of_nonneg (rho_nonneg ψ) (rho_integrable ψ)).mp hN
      have hL : rhoL2Sq ψ = 0 := by
        unfold rhoL2Sq rhoL2SqFun
        exact integral_eq_zero_of_ae (hae.mono fun r hr => by simp [rho] at hr; simp [hr])
      rw [hL, hN]; norm_num
    · have hN_pos : 0 < mass ψ := lt_of_le_of_ne (mass_nonneg ψ) (Ne.symm hN)
      set t : ℝ := (mass ψ / lhyIntegralFun ψ.psi) ^ ((1 : ℝ) / 3)
      have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos hN_pos hI_pos) _
      have hpt : ∀ r : Vec3, (rho ψ r) ^ 2 ≤
          (1 / 3) * (t ^ 2)⁻¹ * rho ψ r + (2 / 3) * t * (rho ψ r) ^ ((5 : ℝ) / 2) := by
        intro r
        set s : ℝ := Real.sqrt (rho ψ r)
        have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
        have hs2 : s ^ 2 = rho ψ r := Real.sq_sqrt (rho_nonneg ψ r)
        have hs5 : (rho ψ r) ^ ((5 : ℝ) / 2) = s ^ 5 := by
          rw [← hs2, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs_nn]; norm_num
        rw [hs5, ← hs2]
        have hfac : (1 / 3) * (t ^ 2)⁻¹ * s ^ 2 + (2 / 3) * t * s ^ 5 - (s ^ 2) ^ 2 =
            (1 / 3) * (t ^ 2)⁻¹ * s ^ 2 * (t * s - 1) ^ 2 * (2 * t * s + 1) := by
          field_simp [ht_pos.ne']; ring
        have hnn : 0 ≤ (1 / 3) * (t ^ 2)⁻¹ * s ^ 2 * (t * s - 1) ^ 2 * (2 * t * s + 1) := by
          positivity
        linarith
      have hRHS_int : Integrable (fun r : Vec3 =>
          (1 / 3) * (t ^ 2)⁻¹ * rho ψ r + (2 / 3) * t * (rho ψ r) ^ ((5 : ℝ) / 2)) volume :=
        ((rho_integrable ψ).const_mul _).add ((rho_lhy_integrable ψ).const_mul _)
      have hint := integral_mono (rho_sq_integrable ψ) hRHS_int hpt
      rw [integral_add ((rho_integrable ψ).const_mul _) ((rho_lhy_integrable ψ).const_mul _),
          integral_const_mul, integral_const_mul] at hint
      have ht3 : t ^ 3 = mass ψ / lhyIntegralFun ψ.psi := by
        rw [← Real.rpow_natCast t 3]
        dsimp only [t]
        rw [← Real.rpow_mul (div_pos hN_pos hI_pos).le]; norm_num
      have hval : (1 / 3) * (t ^ 2)⁻¹ * mass ψ + (2 / 3) * t * lhyIntegralFun ψ.psi =
          t * lhyIntegralFun ψ.psi := by
        have hmt : mass ψ = t ^ 3 * lhyIntegralFun ψ.psi := by
          rw [ht3, div_mul_cancel₀ _ hI_pos.ne']
        rw [hmt]; field_simp [ht_pos.ne']; ring
      have hbound : rhoL2Sq ψ ≤ t * lhyIntegralFun ψ.psi := by
        change (∫ r : Vec3, (rho ψ r) ^ 2) ≤ _
        have hm_eq : (∫ r : Vec3, rho ψ r) = mass ψ := rfl
        have hl_eq : (∫ r : Vec3, (rho ψ r) ^ ((5 : ℝ) / 2)) = lhyIntegralFun ψ.psi := rfl
        rw [hm_eq, hl_eq, hval] at hint
        exact hint
      have h3 : (rhoL2Sq ψ) ^ 3 ≤ (t * lhyIntegralFun ψ.psi) ^ 3 :=
        pow_le_pow_left₀ (rhoL2Sq_nonneg ψ) hbound 3
      rw [mul_pow, ht3] at h3
      have hsimp : mass ψ / lhyIntegralFun ψ.psi * lhyIntegralFun ψ.psi ^ 3 =
          mass ψ * lhyIntegralFun ψ.psi ^ 2 := by
        field_simp [hI_pos.ne']
      linarith

/-- Exact equality characterization of Hölder `(3, 3/2)`: if `‖ρ‖₂⁶ = N · ‖ψ‖₅¹⁰` with `N > 0`,
then `ρ` is constant a.e. on its support. -/
lemma holder_rho_sq_eq_const_on_support {ψ : H1State3D} (hN_pos : 0 < mass ψ)
    (heq : (rhoL2Sq ψ) ^ 3 = mass ψ * (lhyIntegralFun ψ.psi) ^ 2) :
    ∃ c : ℝ, ∀ᵐ r ∂volume, rho ψ r = 0 ∨ rho ψ r = c := by
  have hL_pos : 0 < rhoL2Sq ψ := rhoL2Sq_pos_of_mass_pos hN_pos
  have hI_pos : 0 < lhyIntegralFun ψ.psi := by
    by_contra hle; push Not at hle
    have hI0 : lhyIntegralFun ψ.psi = 0 := le_antisymm hle (lhyIntegral_nonneg ψ)
    rw [hI0] at heq; nlinarith [pow_pos hL_pos 3]
  set t : ℝ := (mass ψ / lhyIntegralFun ψ.psi) ^ ((1 : ℝ) / 3)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos hN_pos hI_pos) _
  have ht3 : t ^ 3 = mass ψ / lhyIntegralFun ψ.psi := by
    rw [← Real.rpow_natCast t 3]
    dsimp only [t]
    rw [← Real.rpow_mul (div_pos hN_pos hI_pos).le]; norm_num
  have hrho_eq : rhoL2Sq ψ = t * lhyIntegralFun ψ.psi := by
    have h3eq : (rhoL2Sq ψ) ^ 3 = (t * lhyIntegralFun ψ.psi) ^ 3 := by
      rw [mul_pow, ht3, heq]; field_simp [hI_pos.ne']
    have hdiff : (rhoL2Sq ψ - t * lhyIntegralFun ψ.psi) *
        ((rhoL2Sq ψ) ^ 2 + rhoL2Sq ψ * (t * lhyIntegralFun ψ.psi) +
          (t * lhyIntegralFun ψ.psi) ^ 2) = 0 := by linarith
    have hpos2 : 0 < (rhoL2Sq ψ) ^ 2 + rhoL2Sq ψ * (t * lhyIntegralFun ψ.psi) +
        (t * lhyIntegralFun ψ.psi) ^ 2 := by positivity
    nlinarith
  let diff : Vec3 → ℝ := fun r =>
    (1 / 3) * (t ^ 2)⁻¹ * rho ψ r + (2 / 3) * t * (rho ψ r) ^ ((5 : ℝ) / 2) - (rho ψ r) ^ 2
  have hdiff_nn : ∀ r : Vec3, 0 ≤ diff r := by
    intro r
    dsimp only [diff]
    set s : ℝ := Real.sqrt (rho ψ r)
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = rho ψ r := Real.sq_sqrt (rho_nonneg ψ r)
    have hs5 : (rho ψ r) ^ ((5 : ℝ) / 2) = s ^ 5 := by
      rw [← hs2, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs_nn]; norm_num
    rw [hs5, ← hs2]
    have hfac : (1 / 3) * (t ^ 2)⁻¹ * s ^ 2 + (2 / 3) * t * s ^ 5 - (s ^ 2) ^ 2 =
        (1 / 3) * (t ^ 2)⁻¹ * s ^ 2 * (t * s - 1) ^ 2 * (2 * t * s + 1) := by
      field_simp [ht_pos.ne']; ring
    rw [hfac]; positivity
  have hsum_int : Integrable (fun r : Vec3 =>
      (1 / 3) * (t ^ 2)⁻¹ * rho ψ r + (2 / 3) * t * (rho ψ r) ^ ((5 : ℝ) / 2)) volume :=
    ((rho_integrable ψ).const_mul _).add ((rho_lhy_integrable ψ).const_mul _)
  have hdiff_int : Integrable diff volume := hsum_int.sub (rho_sq_integrable ψ)
  have hdiff_zero : ∫ r : Vec3, diff r = 0 := by
    change ∫ r : Vec3,
      ((1 / 3) * (t ^ 2)⁻¹ * rho ψ r + (2 / 3) * t * (rho ψ r) ^ ((5 : ℝ) / 2)) -
        (rho ψ r) ^ 2 = 0
    rw [integral_sub hsum_int (rho_sq_integrable ψ),
        integral_add ((rho_integrable ψ).const_mul _) ((rho_lhy_integrable ψ).const_mul _),
        integral_const_mul, integral_const_mul]
    have hm_eq : (∫ r : Vec3, rho ψ r) = mass ψ := rfl
    have hl_eq : (∫ r : Vec3, (rho ψ r) ^ ((5 : ℝ) / 2)) = lhyIntegralFun ψ.psi := rfl
    have hq_eq : (∫ r : Vec3, (rho ψ r) ^ 2) = rhoL2Sq ψ := rfl
    rw [hm_eq, hl_eq, hq_eq, hrho_eq]
    have hmt : mass ψ = t ^ 3 * lhyIntegralFun ψ.psi := by
      rw [ht3, div_mul_cancel₀ _ hI_pos.ne']
    rw [hmt]; field_simp [ht_pos.ne']; ring
  have hae : ∀ᵐ r ∂volume, diff r = 0 :=
    (integral_eq_zero_iff_of_nonneg hdiff_nn hdiff_int).mp hdiff_zero
  refine ⟨(t ^ 2)⁻¹, hae.mono fun r hr => ?_⟩
  dsimp only [diff] at hr
  set s : ℝ := Real.sqrt (rho ψ r)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = rho ψ r := Real.sq_sqrt (rho_nonneg ψ r)
  have hs5 : (rho ψ r) ^ ((5 : ℝ) / 2) = s ^ 5 := by
    rw [← hs2, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs_nn]; norm_num
  rw [hs5, ← hs2] at hr
  have hfac : (1 / 3) * (t ^ 2)⁻¹ * s ^ 2 + (2 / 3) * t * s ^ 5 - (s ^ 2) ^ 2 =
      (1 / 3) * (t ^ 2)⁻¹ * s ^ 2 * (t * s - 1) ^ 2 * (2 * t * s + 1) := by
    field_simp [ht_pos.ne']; ring
  rw [hfac] at hr
  have hpos1 : (1 / 3 : ℝ) * (t ^ 2)⁻¹ ≠ 0 := by positivity
  have hpos2 : 2 * t * s + 1 ≠ 0 := by positivity
  have hmul0 : s ^ 2 * (t * s - 1) ^ 2 = 0 := by
    rcases mul_eq_zero.mp hr with h1 | h2
    · rcases mul_eq_zero.mp h1 with h11 | h12
      · rcases mul_eq_zero.mp h11 with h111 | h112
        · exact absurd h111 hpos1
        · simp [h112]
      · simp [h12]
    · exact absurd h2 hpos2
  rcases mul_eq_zero.mp hmul0 with hs0 | hts
  · left; rw [← hs2, hs0]
  · right
    have hts1 : t * s = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hts)
    rw [← hs2]
    have : s = t⁻¹ := by field_simp [ht_pos.ne']; linarith
    rw [this, inv_pow]

/-- Strict combined Weinstein--Hölder inequality deduced from O3 (`SharpWeinstein3D`):
for every nonzero `ψ : H1State3D`, `‖ρ‖₂¹⁰ < C_{W3}² N² ‖∇ψ‖₂⁶ ‖ψ‖₅¹⁰`. -/
lemma weinstein_holder_strict_of_O3 {Q3D_L2Sq : ℝ} (hW3D : SharpWeinstein3D Q3D_L2Sq)
    {ψ : H1State3D} (hN_pos : 0 < mass ψ) :
    (rhoL2Sq ψ) ^ 5 <
      (constCW3 Q3D_L2Sq) ^ 2 * (mass ψ) ^ 2 * (gradFullNormSq ψ) ^ 3 *
        (lhyIntegralFun ψ.psi) ^ 2 := by
  have hW := hW3D.bound ψ
  have hH := holder_rho_sq_le ψ
  have hW_sq : (rhoL2Sq ψ) ^ 2 ≤
      (constCW3 Q3D_L2Sq) ^ 2 * mass ψ * (gradFullNormSq ψ) ^ 3 := by
    have h1 := pow_le_pow_left₀ (rhoL2Sq_nonneg ψ) hW 2
    have hCW3_nn : 0 ≤ constCW3 Q3D_L2Sq := by
      unfold constCW3; have := hW3D.hQ3D_pos; positivity
    have hsq : (constCW3 Q3D_L2Sq * Real.sqrt (mass ψ) * (gradFullNormSq ψ) ^ ((3 : ℝ) / 2)) ^ 2 =
        (constCW3 Q3D_L2Sq) ^ 2 * mass ψ * (gradFullNormSq ψ) ^ 3 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hN_pos.le,
          ← Real.rpow_natCast ((gradFullNormSq ψ) ^ ((3 : ℝ) / 2)) 2,
          ← Real.rpow_mul (gradFullNormSq_nonneg ψ)]
      norm_num
    rwa [hsq] at h1
  have hW_rhs_nn : 0 ≤ (constCW3 Q3D_L2Sq) ^ 2 * mass ψ * (gradFullNormSq ψ) ^ 3 :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hN_pos.le) (pow_nonneg (gradFullNormSq_nonneg ψ) 3)
  have hle : (rhoL2Sq ψ) ^ 5 ≤
      (constCW3 Q3D_L2Sq) ^ 2 * (mass ψ) ^ 2 * (gradFullNormSq ψ) ^ 3 *
        (lhyIntegralFun ψ.psi) ^ 2 := by
    have hprod := mul_le_mul hW_sq hH (pow_nonneg (rhoL2Sq_nonneg ψ) 3) hW_rhs_nn
    linarith [show (rhoL2Sq ψ) ^ 5 = (rhoL2Sq ψ) ^ 2 * (rhoL2Sq ψ) ^ 3 by ring,
      show (constCW3 Q3D_L2Sq) ^ 2 * mass ψ * (gradFullNormSq ψ) ^ 3 *
        (mass ψ * (lhyIntegralFun ψ.psi) ^ 2) =
        (constCW3 Q3D_L2Sq) ^ 2 * (mass ψ) ^ 2 * (gradFullNormSq ψ) ^ 3 *
          (lhyIntegralFun ψ.psi) ^ 2 by ring]
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hL_pos : 0 < rhoL2Sq ψ := rhoL2Sq_pos_of_mass_pos hN_pos
  have hW_eq : rhoL2Sq ψ =
      constCW3 Q3D_L2Sq * Real.sqrt (mass ψ) * (gradFullNormSq ψ) ^ ((3 : ℝ) / 2) := by
    by_contra hne
    have hlt : rhoL2Sq ψ <
        constCW3 Q3D_L2Sq * Real.sqrt (mass ψ) * (gradFullNormSq ψ) ^ ((3 : ℝ) / 2) :=
      lt_of_le_of_ne hW hne
    have hlt2 : (rhoL2Sq ψ) ^ 2 <
        (constCW3 Q3D_L2Sq) ^ 2 * mass ψ * (gradFullNormSq ψ) ^ 3 := by
      have hsq : (constCW3 Q3D_L2Sq * Real.sqrt (mass ψ) * (gradFullNormSq ψ) ^ ((3 : ℝ) / 2)) ^ 2 =
          (constCW3 Q3D_L2Sq) ^ 2 * mass ψ * (gradFullNormSq ψ) ^ 3 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hN_pos.le,
            ← Real.rpow_natCast ((gradFullNormSq ψ) ^ ((3 : ℝ) / 2)) 2,
            ← Real.rpow_mul (gradFullNormSq_nonneg ψ)]
        norm_num
      rw [← hsq]
      exact pow_lt_pow_left₀ hlt (rhoL2Sq_nonneg ψ) (by norm_num)
    have hprod_lt : (rhoL2Sq ψ) ^ 2 * (rhoL2Sq ψ) ^ 3 <
        ((constCW3 Q3D_L2Sq) ^ 2 * mass ψ * (gradFullNormSq ψ) ^ 3) *
          (mass ψ * (lhyIntegralFun ψ.psi) ^ 2) := by
      have h1 : (rhoL2Sq ψ) ^ 2 * (rhoL2Sq ψ) ^ 3 <
          ((constCW3 Q3D_L2Sq) ^ 2 * mass ψ * (gradFullNormSq ψ) ^ 3) * (rhoL2Sq ψ) ^ 3 :=
        mul_lt_mul_of_pos_right hlt2 (pow_pos hL_pos 3)
      have h2 : ((constCW3 Q3D_L2Sq) ^ 2 * mass ψ * (gradFullNormSq ψ) ^ 3) * (rhoL2Sq ψ) ^ 3 ≤
          ((constCW3 Q3D_L2Sq) ^ 2 * mass ψ * (gradFullNormSq ψ) ^ 3) *
            (mass ψ * (lhyIntegralFun ψ.psi) ^ 2) :=
        mul_le_mul_of_nonneg_left hH hW_rhs_nn
      linarith
    linarith [show (rhoL2Sq ψ) ^ 5 = (rhoL2Sq ψ) ^ 2 * (rhoL2Sq ψ) ^ 3 by ring]
  have hH_eq : (rhoL2Sq ψ) ^ 3 = mass ψ * (lhyIntegralFun ψ.psi) ^ 2 := by
    by_contra hne
    have hlt : (rhoL2Sq ψ) ^ 3 < mass ψ * (lhyIntegralFun ψ.psi) ^ 2 := lt_of_le_of_ne hH hne
    have hW2_pos : 0 < (constCW3 Q3D_L2Sq) ^ 2 * mass ψ * (gradFullNormSq ψ) ^ 3 :=
      lt_of_lt_of_le (pow_pos hL_pos 2) hW_sq
    have hprod_lt : (rhoL2Sq ψ) ^ 2 * (rhoL2Sq ψ) ^ 3 <
        ((constCW3 Q3D_L2Sq) ^ 2 * mass ψ * (gradFullNormSq ψ) ^ 3) *
          (mass ψ * (lhyIntegralFun ψ.psi) ^ 2) := by
      have h1 : (rhoL2Sq ψ) ^ 2 * (rhoL2Sq ψ) ^ 3 ≤
          ((constCW3 Q3D_L2Sq) ^ 2 * mass ψ * (gradFullNormSq ψ) ^ 3) * (rhoL2Sq ψ) ^ 3 :=
        mul_le_mul_of_nonneg_right hW_sq (pow_nonneg (rhoL2Sq_nonneg ψ) 3)
      have h2 : ((constCW3 Q3D_L2Sq) ^ 2 * mass ψ * (gradFullNormSq ψ) ^ 3) * (rhoL2Sq ψ) ^ 3 <
          ((constCW3 Q3D_L2Sq) ^ 2 * mass ψ * (gradFullNormSq ψ) ^ 3) *
            (mass ψ * (lhyIntegralFun ψ.psi) ^ 2) :=
        mul_lt_mul_of_pos_left hlt hW2_pos
      linarith
    linarith [show (rhoL2Sq ψ) ^ 5 = (rhoL2Sq ψ) ^ 2 * (rhoL2Sq ψ) ^ 3 by ring]
  exact hW3D.eq_not_const_on_support ψ hN_pos hW_eq (holder_rho_sq_eq_const_on_support hN_pos hH_eq)

/-! ## 3. Linear Change of Variables and Separable 3D Integrals on `Vec3` -/

/-- Exact change of variables for an invertible linear map `L : Vec3 →ₗ[ℝ] Vec3` on `ℝ³`. -/
lemma integral_comp_linearMap_vec3 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Vec3 →ₗ[ℝ] Vec3) (hdet : LinearMap.det L ≠ 0) (f : Vec3 → F) :
    (∫ r : Vec3, f (L r)) = |LinearMap.det L|⁻¹ • (∫ r : Vec3, f r) := by
  let e : Vec3 ≃L[ℝ] Vec3 := (L.equivOfDetNeZero hdet).toContinuousLinearEquiv
  have hmap : Measure.map e volume = ENNReal.ofReal |LinearMap.det L|⁻¹ • (volume : Measure Vec3) := by
    have heL : (⇑e : Vec3 → Vec3) = ⇑L := rfl
    rw [heL]
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure Vec3)) hdet
    simpa [abs_inv] using h
  have hcomp : ∫ r : Vec3, f (e r) = ∫ y : Vec3, f y ∂(Measure.map e volume) :=
    (e.toHomeomorph.toMeasurableEquiv.measurableEmbedding.integral_map f).symm
  rw [show (fun r => f (L r)) = (fun r => f (e r)) from rfl, hcomp, hmap, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _))]

/-- Exact separable 3D integral on `Vec3 = EuclideanSpace ℝ (Fin 3)`:
`∫ r : Vec3, f0 (r 0) * f1 (r 1) * f2 (r 2) = (∫ x, f0 x) * (∫ y, f1 y) * (∫ z, f2 z)`. -/
lemma integral_vec3_sep {f0 f1 f2 : ℝ → ℝ} :
    (∫ r : Vec3, f0 (r 0) * f1 (r 1) * f2 (r 2)) =
      (∫ x : ℝ, f0 x) * (∫ y : ℝ, f1 y) * (∫ z : ℝ, f2 z) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h1 : (∫ r : Vec3, f0 (r 0) * f1 (r 1) * f2 (r 2)) =
      ∫ v : Fin 3 → ℝ, f0 (v 0) * f1 (v 1) * f2 (v 2) := by
    have hcomp := hmp.integral_comp' (g := fun v : Fin 3 → ℝ => f0 (v 0) * f1 (v 1) * f2 (v 2))
    simpa [EuclideanSpace.equiv] using hcomp
  rw [h1]
  have hprod := MeasureTheory.integral_fintype_prod_eq_prod
    (μ := fun _ : Fin 3 => (volume : Measure ℝ))
    (f := fun i : Fin 3 => ![f0, f1, f2] i)
  have hvol : (volume : Measure (Fin 3 → ℝ)) = Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) := rfl
  rw [hvol]
  simpa [Fin.prod_univ_three, mul_assoc] using hprod

end DipolarFluid
