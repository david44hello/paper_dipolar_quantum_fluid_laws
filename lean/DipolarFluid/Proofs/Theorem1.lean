-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DipolarFluid.Proofs.Lemma0
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Tactic.FunProp

open scoped Classical
open Filter Topology Asymptotics MeasureTheory

@[expose] public section

namespace DipolarFluid

/-! ## Proofs of Theorem 1(a)--(d) -/

set_option maxHeartbeats 1200000

private lemma t1_sq32 {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((3 : ℝ) / 2)) ^ 2 = x ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma t1_sq52 {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((5 : ℝ) / 2)) ^ 2 = x ^ 5 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma t1_cube23 {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((2 : ℝ) / 3)) ^ 3 = x ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma t1_sq_le {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) :
    x ≤ y := by
  by_contra! hxy
  nlinarith [mul_pos (sub_pos.mpr hxy) (show 0 < x + y by linarith)]

private lemma t1_sq_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ^ 2 = y ^ 2) : x = y :=
  le_antisymm (t1_sq_le hy h.le) (t1_sq_le hx h.ge)

private lemma t1_kinetic (P : PhysicalParams) (ψ : H1State3D) :
    kinetic P ψ = (P.hbar ^ 2 / (2 * P.mass)) * gradFullNormSq ψ := by
  unfold kinetic kineticFun kineticPerpFun kineticZFun kineticJFun
    gradFullNormSq gradNormSq
  ring

private lemma t1_free_trap (P : PhysicalParams) (ψ : H1State3D) :
    trapPerp P TrapParams.free ψ = 0 ∧ trapZ P TrapParams.free ψ = 0 := by
  simp [trapPerp, trapPerpFun, trapZ, trapZFun, TrapParams.free]

private lemma t1_free_energy (P : PhysicalParams) (ψ : H1State3D) :
    energyFree P ψ = kinetic P ψ + interactionEnergy P ψ + lhyEnergy P ψ := by
  change kinetic P ψ + (trapPerp P TrapParams.free ψ + trapZ P TrapParams.free ψ) +
    interactionEnergy P ψ + lhyEnergy P ψ = _
  rw [(t1_free_trap P ψ).1, (t1_free_trap P ψ).2]
  ring

private lemma t1_meas_z : Measurable kHatZSq := by
  have he : kHatZSq = fun k : Vec3 => (k 2) ^ 2 / rSq k := by
    funext k
    unfold kHatZSq
    split
    · rename_i h
      rw [h, div_zero]
    · rfl
  rw [he]
  have hc : Continuous (fun k : Vec3 => (k 2) ^ 2) := by fun_prop
  have hr : Continuous rSq := by
    unfold rSq
    fun_prop
  exact hc.measurable.div hr.measurable

private lemma t1_integrable_weight (ψ : H1State3D) {w : Vec3 → ℝ}
    (hw : Measurable w) (h0 : ∀ k, 0 ≤ w k) (h1 : ∀ k, w k ≤ 1) :
    Integrable (fun k : Vec3 => w k * ‖rhoHat ψ k‖ ^ 2) volume := by
  have hf := (plancherel3_rho ψ).1
  apply hf.mono' (hw.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards with k
  change ‖w k * ‖rhoHat ψ k‖ ^ 2‖ ≤ ‖rhoHat ψ k‖ ^ 2
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h0 k) (sq_nonneg _))]
  exact mul_le_of_le_one_left (sq_nonneg _) (h1 k)

private lemma t1_integrable_z (ψ : H1State3D) :
    Integrable (fun k : Vec3 => kHatZSq k * ‖rhoHat ψ k‖ ^ 2) volume :=
  t1_integrable_weight ψ t1_meas_z kHatZSq_nonneg kHatZSq_le_one

private lemma t1_integrable_z2 (ψ : H1State3D) :
    Integrable (fun k : Vec3 => (kHatZSq k) ^ 2 * ‖rhoHat ψ k‖ ^ 2) volume := by
  apply t1_integrable_weight ψ (t1_meas_z.pow_const 2)
  · exact fun k => sq_nonneg _
  · intro k
    nlinarith [kHatZSq_nonneg k, kHatZSq_le_one k,
      mul_nonneg (kHatZSq_nonneg k) (sub_nonneg.mpr (kHatZSq_le_one k))]

private noncomputable def t1_moment (ψ : H1State3D) : ℝ :=
  (∫ k : Vec3, kHatZSq k * ‖rhoHat ψ k‖ ^ 2) / (2 * Real.pi) ^ 3

private noncomputable def t1_moment2 (ψ : H1State3D) : ℝ :=
  (∫ k : Vec3, (kHatZSq k) ^ 2 * ‖rhoHat ψ k‖ ^ 2) / (2 * Real.pi) ^ 3

private lemma t1_moment_nonneg (ψ : H1State3D) : 0 ≤ t1_moment ψ := by
  unfold t1_moment
  apply div_nonneg
  · exact integral_nonneg fun k => mul_nonneg (kHatZSq_nonneg k) (sq_nonneg _)
  · positivity

private lemma t1_moment_eq {ψ : H1State3D} (hm : 0 < mass ψ) :
    t1_moment ψ = axialSpectralFraction ψ * rhoL2Sq ψ := by
  change t1_moment ψ = t1_moment ψ / rhoL2Sq ψ * rhoL2Sq ψ
  rw [div_mul_cancel₀ _ (rhoL2Sq_pos_of_mass_pos hm).ne']

private lemma t1_shear_moment (P : PhysicalParams) (ψ : H1State3D) :
    shearRemainder P ψ = (3 * P.Cdd / 2) * (t1_moment ψ - t1_moment2 ψ) := by
  have he :
      (fun k : Vec3 => kHatPerpSq k * kHatZSq k * ‖rhoHat ψ k‖ ^ 2) =
      (fun k : Vec3 => kHatZSq k * ‖rhoHat ψ k‖ ^ 2 -
        (kHatZSq k) ^ 2 * ‖rhoHat ψ k‖ ^ 2) := by
    funext k
    by_cases hk : k = 0
    · subst k
      simp [kHatZSq, rSq]
    · rw [kHatPerpSq_eq_one_sub hk]
      ring
  unfold shearRemainder t1_moment t1_moment2
  rw [he, integral_sub (t1_integrable_z ψ) (t1_integrable_z2 ψ), sub_div]

private lemma t1_variance_moment {ψ : H1State3D} (hm : 0 < mass ψ) :
    spectralVariance ψ * rhoL2Sq ψ =
      t1_moment2 ψ - (axialSpectralFraction ψ) ^ 2 * rhoL2Sq ψ := by
  let a := axialSpectralFraction ψ
  have hr := rhoL2Sq_pos_of_mass_pos hm
  have hf := (plancherel3_rho ψ).1
  have hz := t1_integrable_z ψ
  have hz2 := t1_integrable_z2 ψ
  have he :
      (fun k : Vec3 => (kHatZSq k - a) ^ 2 * ‖rhoHat ψ k‖ ^ 2) =
      (fun k : Vec3 => ((kHatZSq k) ^ 2 * ‖rhoHat ψ k‖ ^ 2 -
        (2 * a) * (kHatZSq k * ‖rhoHat ψ k‖ ^ 2)) +
        a ^ 2 * ‖rhoHat ψ k‖ ^ 2) := by
    funext k
    ring
  change (((∫ k : Vec3, (kHatZSq k - a) ^ 2 * ‖rhoHat ψ k‖ ^ 2) /
    (2 * Real.pi) ^ 3) / rhoL2Sq ψ) * rhoL2Sq ψ =
    t1_moment2 ψ - a ^ 2 * rhoL2Sq ψ
  have hsub : Integrable (fun k : Vec3 =>
      (kHatZSq k) ^ 2 * ‖rhoHat ψ k‖ ^ 2 -
        (2 * a) * (kHatZSq k * ‖rhoHat ψ k‖ ^ 2)) volume :=
    hz2.sub (hz.const_mul (2 * a))
  rw [div_mul_cancel₀ _ hr.ne', he,
    integral_add hsub (hf.const_mul (a ^ 2)),
    integral_sub hz2 (hz.const_mul (2 * a)),
    integral_const_mul, integral_const_mul]
  calc
    _ = t1_moment2 ψ - 2 * a * t1_moment ψ +
        a ^ 2 * ((∫ k : Vec3, ‖rhoHat ψ k‖ ^ 2) / (2 * Real.pi) ^ 3) := by
          unfold t1_moment2 t1_moment
          ring
    _ = _ := by
      rw [(plancherel3_rho ψ).2, t1_moment_eq hm]
      dsimp [a]
      ring

private lemma t1_variance_nonneg (ψ : H1State3D) : 0 ≤ spectralVariance ψ := by
  unfold spectralVariance
  apply div_nonneg _ (rhoL2Sq_nonneg ψ)
  apply div_nonneg
  · exact integral_nonneg fun k => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · positivity

theorem theorem_1_a_prolateness_proof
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
    shearBhatiaDavis P ψ ≤ (3 * P.Cdd / 8) * rhoL2Sq ψ := by
  have hv := lemma_0_b_shear_virial_proof P TrapParams.free ψ
    (Or.inl ⟨rfl, rfl, rfl⟩)
  have hs := hv.2.2.2.2 hstat
  rw [(t1_free_trap P ψ).1, (t1_free_trap P ψ).2] at hs
  have he : kineticPerp P ψ - 2 * kineticZ P ψ = shearRemainder P ψ := by
    linarith
  have hp := hv.2.2.2.1 hCdd hmass
  have ht := kinetic_pos_of_mass_pos P hmass
  have hsum : kinetic P ψ = kineticPerp P ψ + kineticZ P ψ := rfl
  have hr := rhoL2Sq_pos_of_mass_pos hmass
  have hcoef : 0 ≤ 3 * P.Cdd / 2 * rhoL2Sq ψ := by positivity
  have hid : shearRemainder P ψ =
      (3 * P.Cdd / 2) * rhoL2Sq ψ *
        (axialSpectralFraction ψ * (1 - axialSpectralFraction ψ) - spectralVariance ψ) := by
    rw [t1_shear_moment, t1_moment_eq hmass]
    have hm2 : t1_moment2 ψ = spectralVariance ψ * rhoL2Sq ψ +
        (axialSpectralFraction ψ) ^ 2 * rhoL2Sq ψ := by
      linarith only [t1_variance_moment hmass]
    rw [hm2]
    ring
  refine ⟨he, hp, ht, ?_, ?_, hid, ?_, ?_⟩
  · apply (div_lt_iff₀ ht).2
    linarith
  · apply (lt_div_iff₀ ht).2
    linarith
  · rw [hid]
    unfold shearBhatiaDavis
    linarith only [mul_nonneg hcoef (t1_variance_nonneg ψ)]
  · have hq : axialSpectralFraction ψ * (1 - axialSpectralFraction ψ) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (axialSpectralFraction ψ - 1 / 2)]
    unfold shearBhatiaDavis
    linarith only [mul_le_mul_of_nonneg_left hq hcoef]

private lemma t1_interaction (P : PhysicalParams) (ψ : H1State3D) :
    interactionEnergy P ψ =
      -(alphaEff P / 2) * rhoL2Sq ψ + (P.Cdd / 2) * t1_moment ψ := by
  have he :
      (fun k : Vec3 => (kHatZSq k - 1 / 3) * ‖rhoHat ψ k‖ ^ 2) =
      (fun k : Vec3 => kHatZSq k * ‖rhoHat ψ k‖ ^ 2 -
        (1 / 3 : ℝ) * ‖rhoHat ψ k‖ ^ 2) := by
    funext k
    ring
  change P.g / 2 * rhoL2Sq ψ +
    P.Cdd / 2 * ((∫ k : Vec3, (kHatZSq k - 1 / 3) * ‖rhoHat ψ k‖ ^ 2) /
      (2 * Real.pi) ^ 3) = _
  rw [he, integral_sub (t1_integrable_z ψ)
    ((plancherel3_rho ψ).1.const_mul (1 / 3 : ℝ)), integral_const_mul]
  calc
    _ = P.g / 2 * rhoL2Sq ψ + P.Cdd / 2 *
        (t1_moment ψ - (1 / 3 : ℝ) *
          ((∫ k : Vec3, ‖rhoHat ψ k‖ ^ 2) / (2 * Real.pi) ^ 3)) := by
            unfold t1_moment
            ring
    _ = _ := by
      rw [(plancherel3_rho ψ).2]
      unfold alphaEff
      ring

private lemma t1_interaction_bound (P : PhysicalParams) (ψ : H1State3D) :
    -interactionEnergy P ψ ≤ alphaEff P / 2 * rhoL2Sq ψ := by
  rw [t1_interaction]
  linarith only [mul_nonneg P.hCdd (t1_moment_nonneg ψ)]

private lemma t1_lhy_pos (P : PhysicalParams) (hg : 0 < P.gammaQF)
    {ψ : H1State3D} (hm : 0 < mass ψ) :
    0 < lhyIntegralFun ψ.psi ∧ 0 < lhyEnergy P ψ := by
  have hr := rhoL2Sq_pos_of_mass_pos hm
  have hl : 0 < lhyIntegralFun ψ.psi := by
    by_contra! h
    have hz := le_antisymm h (lhyIntegral_nonneg ψ)
    have hh := holder_rho_sq_le ψ
    rw [hz] at hh
    have hp : 0 < rhoL2Sq ψ ^ 3 := by positivity
    nlinarith
  refine ⟨hl, ?_⟩
  change 0 < (2 / 5 : ℝ) * P.gammaQF * lhyIntegralFun ψ.psi
  positivity

private lemma t1_scaling_identity (P : PhysicalParams) (ψ : H1State3D)
    (hs : IsScalingStationary P TrapParams.free ψ) :
    2 * kinetic P ψ + 3 * interactionEnergy P ψ + (9 / 2) * lhyEnergy P ψ = 0 := by
  let f := fun x : ℝ => x ^ 2 * kinetic P ψ + x ^ 3 * interactionEnergy P ψ +
    x ^ ((9 : ℝ) / 2) * lhyEnergy P ψ
  have he : isoEnergy P TrapParams.free ψ =ᶠ[𝓝 (1 : ℝ)] f := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
    rw [isoEnergy_explicit P TrapParams.free ψ (Or.inl ⟨rfl, rfl, rfl⟩) hx]
    have htrap : trapEnergy P TrapParams.free ψ = 0 := by
      change trapPerp P TrapParams.free ψ + trapZ P TrapParams.free ψ = 0
      rw [(t1_free_trap P ψ).1, (t1_free_trap P ψ).2, add_zero]
    rw [htrap]
    dsimp [f]
    ring
  have hd : HasDerivAt f
      (2 * kinetic P ψ + 3 * interactionEnergy P ψ + (9 / 2) * lhyEnergy P ψ) 1 := by
    have hd2 := ((hasDerivAt_id' (1 : ℝ)).pow 2).mul_const (kinetic P ψ)
    have hd3 := ((hasDerivAt_id' (1 : ℝ)).pow 3).mul_const (interactionEnergy P ψ)
    have hd9 := ((hasDerivAt_id' (1 : ℝ)).rpow_const
      (p := (9 : ℝ) / 2) (Or.inl one_ne_zero)).mul_const (lhyEnergy P ψ)
    have hd' := (hd2.add hd3).add hd9
    norm_num at hd'
    exact hd'
  exact (hd.congr_of_eventuallyEq he).unique hs

private noncomputable def t1_floor (P : PhysicalParams) (C : ℝ) : ℝ :=
  Real.sqrt (500 / 27) * (P.gammaQF * (P.hbar ^ 2 / P.mass) ^ ((3 : ℝ) / 2)) /
    (alphaEff P ^ ((5 : ℝ) / 2) * C)

private noncomputable def t1_strength (P : PhysicalParams) (ψ : H1State3D) : ℝ :=
  2 * (-interactionEnergy P ψ) / alphaEff P

private lemma t1_strength_eq (P : PhysicalParams) (ha : 0 < alphaEff P)
    (ψ : H1State3D) :
    -interactionEnergy P ψ = alphaEff P / 2 * t1_strength P ψ := by
  unfold t1_strength
  field_simp
  <;> ring

private lemma t1_strength_le (P : PhysicalParams) (ha : 0 < alphaEff P)
    (ψ : H1State3D) :
    t1_strength P ψ ≤ rhoL2Sq ψ := by
  unfold t1_strength
  apply (div_le_iff₀ ha).2
  linarith only [t1_interaction_bound P ψ]

private lemma t1_CW_pos {Q : ℝ} (hQ : 0 < Q) : 0 < constCW3 Q := by
  unfold constCW3
  positivity

private lemma t1_C2_pos {Q : ℝ} (hQ : 0 < Q) : 0 < constC2D Q := by
  unfold constC2D
  positivity

private lemma t1_iso_floor (P : PhysicalParams) (Q : ℝ) :
    nBindIso P Q = t1_floor P (constCW3 Q) := by
  unfold nBindIso t1_floor
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private lemma t1_floor_sq (P : PhysicalParams) (ha : 0 < alphaEff P)
    {C : ℝ} (hc : 0 < C) :
    t1_floor P C ^ 2 * (alphaEff P ^ 5 * C ^ 2) =
      (500 / 27 : ℝ) * P.gammaQF ^ 2 * (P.hbar ^ 2 / P.mass) ^ 3 := by
  have hm := P.hmass
  have hh := P.hhbar
  have hk : 0 ≤ P.hbar ^ 2 / P.mass := by positivity
  unfold t1_floor
  rw [div_pow, mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 500 / 27),
    t1_sq32 hk, t1_sq52 ha.le]
  field_simp
  <;> ring

private lemma t1_floor_pos (P : PhysicalParams) (ha : 0 < alphaEff P)
    (hg : 0 < P.gammaQF) {C : ℝ} (hc : 0 < C) :
    0 < t1_floor P C := by
  have hm := P.hmass
  have hh := P.hhbar
  unfold t1_floor
  positivity

private lemma t1_floor_aux (P : PhysicalParams) (ha : 0 < alphaEff P)
    (hg : 0 < P.gammaQF) {C : ℝ} (hc : 0 < C)
    {ψ : H1State3D} (hm : 0 < mass ψ)
    (hw : 0 < t1_strength P ψ →
      t1_strength P ψ ^ 5 <
        C ^ 2 * mass ψ ^ 2 * gradFullNormSq ψ ^ 3 * lhyIntegralFun ψ.psi ^ 2)
    {t : ℝ} (hneg : interactionEnergy P ψ < 0)
    (hscale : t ^ 2 * (3125 / 108 : ℝ) * kinetic P ψ ^ 3 * lhyEnergy P ψ ^ 2 ≤
      (-interactionEnergy P ψ) ^ 5) :
    t * t1_floor P C < mass ψ := by
  have hj : 0 < t1_strength P ψ := by
    unfold t1_strength
    exact div_pos (mul_pos (by norm_num) (neg_pos.mpr hneg)) ha
  have hl := (t1_lhy_pos P hg hm).1
  have hgrad := gradFullNormSq_pos_of_mass_pos hm
  have hmul := mul_lt_mul_of_pos_left (hw hj)
    (show 0 < (alphaEff P / 2) ^ 5 by positivity)
  rw [t1_strength_eq P ha ψ, mul_pow] at hscale
  have hfinal := lt_of_le_of_lt hscale hmul
  rw [t1_kinetic] at hfinal
  change t ^ 2 * (3125 / 108 : ℝ) *
    (P.hbar ^ 2 / (2 * P.mass) * gradFullNormSq ψ) ^ 3 *
    ((2 / 5 : ℝ) * P.gammaQF * lhyIntegralFun ψ.psi) ^ 2 < _ at hfinal
  have hcancel : 0 < (alphaEff P ^ 5 * C ^ 2) *
      gradFullNormSq ψ ^ 3 * lhyIntegralFun ψ.psi ^ 2 := by positivity
  have hsquare : (t * t1_floor P C) ^ 2 < mass ψ ^ 2 := by
    apply lt_of_mul_lt_mul_right _ hcancel.le
    calc
      _ = t ^ 2 * (t1_floor P C ^ 2 * (alphaEff P ^ 5 * C ^ 2)) *
          gradFullNormSq ψ ^ 3 * lhyIntegralFun ψ.psi ^ 2 := by ring
      _ = t ^ 2 * ((500 / 27 : ℝ) * P.gammaQF ^ 2 * (P.hbar ^ 2 / P.mass) ^ 3) *
          gradFullNormSq ψ ^ 3 * lhyIntegralFun ψ.psi ^ 2 := by
            rw [t1_floor_sq P ha hc]
      _ = 32 * (t ^ 2 * (3125 / 108 : ℝ) *
          (P.hbar ^ 2 / (2 * P.mass) * gradFullNormSq ψ) ^ 3 *
          ((2 / 5 : ℝ) * P.gammaQF * lhyIntegralFun ψ.psi) ^ 2) := by ring
      _ < 32 * ((alphaEff P / 2) ^ 5 *
          (C ^ 2 * mass ψ ^ 2 * gradFullNormSq ψ ^ 3 * lhyIntegralFun ψ.psi ^ 2)) :=
            mul_lt_mul_of_pos_left hfinal (by norm_num)
      _ = _ := by ring
  by_contra! h
  exact (not_le_of_gt hsquare) (pow_le_pow_left₀ hm.le h 2)

private lemma t1_floor_pair (P : PhysicalParams) (ha : 0 < alphaEff P)
    (hg : 0 < P.gammaQF) {C : ℝ} (hc : 0 < C)
    (hw : ∀ ψ : H1State3D, 0 < mass ψ → 0 < t1_strength P ψ →
      t1_strength P ψ ^ 5 <
        C ^ 2 * mass ψ ^ 2 * gradFullNormSq ψ ^ 3 * lhyIntegralFun ψ.psi ^ 2) :
    (∀ ψ : H1State3D, 0 < mass ψ → energyFree P ψ ≤ 0 →
      t1_floor P C < mass ψ) ∧
    (∀ ψ : H1State3D, 0 < mass ψ → IsScalingStationary P TrapParams.free ψ →
      Real.sqrt (2 / 3) * t1_floor P C < mass ψ) := by
  constructor
  · intro ψ hm he
    rw [t1_free_energy] at he
    have ht := kinetic_pos_of_mass_pos P hm
    have hl := (t1_lhy_pos P hg hm).2
    have hi : interactionEnergy P ψ < 0 := by linarith
    have hs := scaling_binding_pow5 ht hl he
    have h := t1_floor_aux P ha hg hc hm (hw ψ hm) (t := 1) hi (by simpa using hs)
    simpa using h
  · intro ψ hm hstat
    have ht := kinetic_pos_of_mass_pos P hm
    have hl := (t1_lhy_pos P hg hm).2
    have he := t1_scaling_identity P ψ hstat
    have hi : interactionEnergy P ψ < 0 := by linarith
    have hs := scaling_stationary_pow5 ht hl he
    apply t1_floor_aux P ha hg hc hm (hw ψ hm) hi
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    linarith only [hs]

private lemma t1_iso_constant {Q : ℝ} (hQ : 0 < Q) :
    Real.sqrt (500 / 27) * (constCW3 Q)⁻¹ = (5 * Real.sqrt 5 / 2) * Q := by
  have hc := t1_CW_pos hQ
  apply t1_sq_eq (by positivity) (by positivity)
  unfold constCW3
  rw [mul_pow, inv_pow, div_pow, mul_pow, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 500 / 27),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  field_simp
  <;> ring

theorem theorem_1_b_weinstein_floors_proof
    (P : PhysicalParams) (hgamma : 0 < P.gammaQF)
    {Q3D_L2Sq : ℝ} (hW3D : SharpWeinstein3D Q3D_L2Sq) :
    (alphaEff P ≤ 0 → ∀ ψ : H1State3D, 0 < mass ψ → 0 < energyFree P ψ) ∧
    (0 < alphaEff P →
      nBindIso P Q3D_L2Sq =
        (5 * Real.sqrt 5 / 2) * Q3D_L2Sq *
          (P.gammaQF * (P.hbar ^ 2 / P.mass) ^ ((3 : ℝ) / 2) / (alphaEff P) ^ ((5 : ℝ) / 2)) ∧
      (∀ ψ : H1State3D, 0 < mass ψ → energyFree P ψ ≤ 0 → nBindIso P Q3D_L2Sq < mass ψ) ∧
      (∀ ψ : H1State3D, 0 < mass ψ → IsScalingStationary P TrapParams.free ψ →
        nStatIso P Q3D_L2Sq < mass ψ)) := by
  constructor
  · intro ha ψ hm
    have hi := t1_interaction_bound P ψ
    have hn : alphaEff P / 2 * rhoL2Sq ψ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (rhoL2Sq_nonneg ψ)
    rw [t1_free_energy]
    linarith only [hi, hn, kinetic_pos_of_mass_pos P hm, lhyEnergy_nonneg P ψ]
  · intro ha
    have hc := t1_CW_pos hW3D.hQ3D_pos
    have hf := t1_floor_pair P ha hgamma hc (by
      intro ψ hm hj
      exact lt_of_le_of_lt (pow_le_pow_left₀ hj.le (t1_strength_le P ha ψ) 5)
        (weinstein_holder_strict_of_O3 hW3D hm))
    constructor
    · unfold nBindIso
      rw [t1_iso_constant hW3D.hQ3D_pos]
    · unfold nStatIso
      rw [t1_iso_floor]
      exact hf

private lemma t1_cone_eq (η : ℝ) (ψ : H1State3D) :
    coneFunctional η ψ = η * rhoL2Sq ψ - t1_moment ψ := by
  have he :
      (fun k : Vec3 => (η - kHatZSq k) * ‖rhoHat ψ k‖ ^ 2) =
      (fun k : Vec3 => η * ‖rhoHat ψ k‖ ^ 2 -
        kHatZSq k * ‖rhoHat ψ k‖ ^ 2) := by
    funext k
    ring
  unfold coneFunctional
  rw [he, integral_sub ((plancherel3_rho ψ).1.const_mul η) (t1_integrable_z ψ),
    integral_const_mul, sub_div, mul_div_assoc, (plancherel3_rho ψ).2]
  rfl

private lemma t1_eta_basic (P : PhysicalParams) (hg : 0 < P.g)
    (hc : 0 < P.Cdd) (ha : 0 < alphaEff P) :
    0 < etaStar P ∧ etaStar P < 1 / 3 ∧ alphaEff P = P.Cdd * etaStar P := by
  unfold etaStar
  refine ⟨div_pos ha hc, (div_lt_iff₀ hc).2 ?_, ?_⟩
  · unfold alphaEff
    linarith
  · field_simp

private lemma t1_alpha_eps (P : PhysicalParams) (hg : 0 < P.g)
    (he : 1 < epsDD P) : 0 < alphaEff P := by
  unfold epsDD at he
  have h := (lt_div_iff₀ (show 0 < 3 * P.g by positivity)).1 he
  unfold alphaEff
  linarith

private lemma t1_strength_cone (P : PhysicalParams) (hc : 0 < P.Cdd)
    (ha : 0 < alphaEff P) (ψ : H1State3D) :
    etaStar P * t1_strength P ψ = coneFunctional (etaStar P) ψ := by
  rw [t1_cone_eq]
  unfold t1_strength etaStar
  rw [t1_interaction]
  field_simp
  <;> ring

private lemma t1_strength_strict (P : PhysicalParams) (hc : 0 < P.Cdd)
    (ha : 0 < alphaEff P) {ψ : H1State3D} (hm : 0 < mass ψ) :
    t1_strength P ψ < rhoL2Sq ψ := by
  have hz : 0 < t1_moment ψ := by
    rw [t1_moment_eq hm]
    exact mul_pos (axialSpectralFraction_mem_Ioo hm).1 (rhoL2Sq_pos_of_mass_pos hm)
  unfold t1_strength
  apply (div_lt_iff₀ ha).2
  rw [t1_interaction]
  linarith only [mul_pos hc hz]

private lemma t1_cone_derivative {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    HasDerivAt coneWeightEta ((1 / Real.pi) * Real.sqrt (x / (1 - x))) x := by
  let g := fun y : ℝ => Real.sqrt (y / (1 - y))
  have h1 : 0 < 1 - x := by linarith
  have hq : 0 < x / (1 - x) := div_pos hx h1
  have hd := (hasDerivAt_id' x).div
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)) h1.ne'
  have hdg := hd.sqrt hq.ne'
  have harc := (Real.hasDerivAt_arctan (g x)).comp x hdg
  have hprod := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).mul hdg
  have he : coneWeightEta =ᶠ[𝓝 x]
      (fun y : ℝ => (1 / Real.pi) * (Real.arctan (g y) - (1 - y) * g y)) := by
    filter_upwards [lt_mem_nhds hx, gt_mem_nhds hx1] with y hy hy1
    have hy' : 0 < 1 - y := by linarith
    have hs : Real.sqrt (y * (1 - y)) = (1 - y) * g y := by
      apply t1_sq_eq (Real.sqrt_nonneg _) (mul_nonneg hy'.le (Real.sqrt_nonneg _))
      rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      field_simp
      <;> ring
    unfold coneWeightEta
    rw [hs]
  have hi : (1 + (g x) ^ 2)⁻¹ = 1 - x := by
    dsimp [g]
    rw [Real.sq_sqrt hq.le]
    have hadd : 1 + x / (1 - x) = 1 / (1 - x) := by
      field_simp
      <;> ring
    rw [hadd, one_div, inv_inv]
  have h := (harc.sub hprod).const_mul (1 / Real.pi)
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert h using 1
  · rfl
  · dsimp [g] at hi ⊢
    rw [one_div (1 + Real.sqrt (x / (1 - x)) ^ 2), hi]
    ring

private lemma t1_cone_slope {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    0 < coneWeightEta x ∧
      coneWeightEta x / x < (1 / Real.pi) * Real.sqrt (x / (1 - x)) := by
  have hcont : ContinuousOn coneWeightEta (Set.Icc 0 x) := by
    intro y hy
    have hy1 : 0 < 1 - y := by linarith [hy.2]
    unfold coneWeightEta
    have hne : 1 - y ≠ 0 := hy1.ne'
    fun_prop
  have hdiff : DifferentiableOn ℝ coneWeightEta (Set.Ioo 0 x) := by
    intro y hy
    exact (t1_cone_derivative hy.1 (lt_trans hy.2 hx1)).differentiableAt.differentiableWithinAt
  obtain ⟨y, hy, hs⟩ := exists_deriv_eq_slope coneWeightEta hx hcont hdiff
  have h0 : coneWeightEta 0 = 0 := by simp [coneWeightEta]
  rw [(t1_cone_derivative hy.1 (lt_trans hy.2 hx1)).deriv, h0, sub_zero, sub_zero] at hs
  have hy1 : 0 < 1 - y := by linarith [hy.2]
  have hxx : 0 < 1 - x := by linarith
  have hq : y / (1 - y) < x / (1 - x) := by
    apply (div_lt_div_iff₀ hy1 hxx).2
    linarith [hy.2]
  have hp : 0 < y / (1 - y) := div_pos hy.1 hy1
  have hp' : 0 < coneWeightEta x / x := by
    rw [← hs]
    positivity
  constructor
  · have hmul := mul_pos hp' hx
    rwa [div_mul_cancel₀ _ hx.ne'] at hmul
  · rw [← hs]
    exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hp.le hq) (by positivity)

private lemma t1_ratio_props {Q2 Q3 : ℝ} (h2 : 0 < Q2) (h3 : 0 < Q3) :
    StrictMonoOn (dipRatioR Q2 Q3) (Set.Ioo 0 1) ∧
    ContinuousOn (dipRatioR Q2 Q3) (Set.Ioo 0 1) ∧
    Tendsto (dipRatioR Q2 Q3) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  let c := constC2D Q2 / ((3 * Real.sqrt 3 / 2) * constCW3 Q3)
  have hc2 := t1_C2_pos h2
  have hc3 := t1_CW_pos h3
  have hc : 0 < c := by unfold c; positivity
  have he : dipRatioR Q2 Q3 = fun x : ℝ => c * (coneWeightEta x / x) := by
    funext x
    unfold dipRatioR c
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he]
  have hd : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ => c * (coneWeightEta y / y))
        (c * (((1 / Real.pi) * Real.sqrt (x / (1 - x)) * x - coneWeightEta x) / x ^ 2)) x := by
    intro x hx
    have h := ((t1_cone_derivative hx.1 hx.2).div (hasDerivAt_id' x) hx.1.ne').const_mul c
    simpa using h
  have hcont : ContinuousOn (fun y : ℝ => c * (coneWeightEta y / y)) (Set.Ioo 0 1) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  refine ⟨?_, hcont, ?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Ioo 0 1) hcont
    intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := interior_subset hx
    rw [(hd x hx').deriv]
    have h := (div_lt_iff₀ hx'.1).1 (t1_cone_slope hx'.1 hx'.2).2
    exact mul_pos hc (div_pos (sub_pos.mpr h) (sq_pos_of_pos hx'.1))
  · have hlim : Tendsto
        (fun x : ℝ => c * ((1 / Real.pi) * Real.sqrt (x / (1 - x))))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      have hcont0 : ContinuousAt
          (fun x : ℝ => c * ((1 / Real.pi) * Real.sqrt (x / (1 - x)))) 0 := by
        fun_prop (disch := norm_num)
      simpa [ContinuousWithinAt] using
        (hcont0.continuousWithinAt (s := Set.Ioi (0 : ℝ)))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds (x := (0 : ℝ))) hlim
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
        with x hx hx1
      have hp := (t1_cone_slope hx hx1).1
      exact (mul_pos hc (div_pos hp hx)).le
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
        with x hx hx1
      exact (mul_lt_mul_of_pos_left (t1_cone_slope hx hx1).2 hc).le

private lemma t1_ratio_root {Q2 Q3 : ℝ} (h2 : 0 < Q2) (h3 : 0 < Q3)
    (hr : 1 / Real.sqrt 2 < dipRatioR Q2 Q3 (1 / 3)) :
    ∃! x : ℝ, 0 < x ∧ x < 1 / 3 ∧ dipRatioR Q2 Q3 x = 1 / Real.sqrt 2 := by
  obtain ⟨hm, hc, ht⟩ := t1_ratio_props h2 h3
  have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  have hev : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < x ∧ x < 1 / 3 ∧ dipRatioR Q2 Q3 x < 1 / Real.sqrt 2 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num)),
      ht.eventually (gt_mem_nhds hpos)] with x hx hx' hx''
    exact ⟨hx, hx', hx''⟩
  obtain ⟨a, ha, ha', har⟩ := hev.exists
  have hsub : Set.Icc a (1 / 3 : ℝ) ⊆ Set.Ioo 0 1 := by
    intro x hx
    exact ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 (by norm_num)⟩
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc ha'.le (hc.mono hsub)
    (show 1 / Real.sqrt 2 ∈ Set.Icc (dipRatioR Q2 Q3 a)
      (dipRatioR Q2 Q3 (1 / 3)) from ⟨har.le, hr.le⟩)
  have hx' : x < 1 / 3 := by
    apply lt_of_le_of_ne hx.2
    intro h
    rw [h] at he
    linarith
  refine ⟨x, ⟨(hsub hx).1, hx', he⟩, ?_⟩
  intro y hy
  exact hm.injOn ⟨hy.1, by linarith [hy.2.1]⟩ (hsub hx) (hy.2.2.trans he.symm)

private lemma t1_opt_scalar {B D : ℝ} (hB : 0 < B) (hD : 0 < D) :
    let r := D / B
    let s := min (r ^ 2 / (1 + r ^ 2)) (1 / 3)
    let F := min (B * (1 - s) * Real.sqrt s) (D * (1 - s) ^ ((3 : ℝ) / 2))
    0 < s ∧ s ≤ 1 / 3 ∧
    F = B * (1 - s) * Real.sqrt s ∧
    (s < 1 / 3 → F = D * (1 - s) ^ ((3 : ℝ) / 2)) ∧
    F ^ 2 = B ^ 2 * (1 - s) ^ 2 * s ∧
    (s < 1 / 3 ↔ r < 1 / Real.sqrt 2) := by
  intro r s F
  have hr : 0 < r := div_pos hD hB
  have hr2 : 0 < 1 + r ^ 2 := by positivity
  have hs : 0 < s := lt_min (by positivity) (by norm_num)
  have hs1 : s ≤ 1 / 3 := min_le_right _ _
  have hs2 : 0 < 1 - s := by linarith
  have hcross : B ^ 2 * s ≤ D ^ 2 * (1 - s) := by
    have h := (le_div_iff₀ hr2).1
      (show s ≤ r ^ 2 / (1 + r ^ 2) from min_le_left _ _)
    have he : r ^ 2 * B ^ 2 = D ^ 2 := by
      dsimp [r]
      field_simp
    have hh := mul_le_mul_of_nonneg_right h (sq_nonneg B)
    calc
      B ^ 2 * s ≤ r ^ 2 * B ^ 2 * (1 - s) := by linarith only [hh]
      _ = _ := by rw [he]
  have hsquare :
      (B * (1 - s) * Real.sqrt s) ^ 2 = B ^ 2 * (1 - s) ^ 2 * s := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hs.le]
  have hdquare :
      (D * (1 - s) ^ ((3 : ℝ) / 2)) ^ 2 = D ^ 2 * (1 - s) ^ 3 := by
    rw [mul_pow, t1_sq32 hs2.le]
  have hle : B * (1 - s) * Real.sqrt s ≤ D * (1 - s) ^ ((3 : ℝ) / 2) := by
    apply t1_sq_le (by positivity)
    rw [hsquare, hdquare]
    linarith only [mul_le_mul_of_nonneg_right hcross (sq_nonneg (1 - s))]
  have hF : F = B * (1 - s) * Real.sqrt s := min_eq_left hle
  refine ⟨hs, hs1, hF, ?_, hF ▸ hsquare, ?_⟩
  · intro hlt
    have he : s = r ^ 2 / (1 + r ^ 2) := by
      dsimp [s] at hlt ⊢
      exact min_eq_left (le_of_not_ge (fun h => by
        rw [min_eq_right h] at hlt
        exact lt_irrefl _ hlt))
    have he' : B ^ 2 * s = D ^ 2 * (1 - s) := by
      rw [he]
      dsimp [r]
      field_simp
      <;> ring
    rw [hF]
    apply t1_sq_eq (by positivity) (by positivity)
    rw [hsquare, hdquare]
    linarith only [congrArg (fun x : ℝ => x * (1 - s) ^ 2) he']
  · have hrt : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have he : s < 1 / 3 ↔ r ^ 2 / (1 + r ^ 2) < 1 / 3 := by
      dsimp [s]
      rw [min_lt_iff]
      simp
    rw [he, div_lt_iff₀ hr2]
    constructor
    · intro h
      by_contra! h'
      have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2) h' 2
      linarith
    · intro h
      have hp := pow_lt_pow_left₀ h hr.le (by decide : (2 : ℕ) ≠ 0)
      linarith

private lemma t1_opt_props {Q2 Q3 η : ℝ} (h2 : 0 < Q2) (h3 : 0 < Q3)
    (hη : 0 < η) (hη1 : η < 1) :
    let s := dipOptS Q2 Q3 η
    let F := dipFMax Q2 Q3 η
    0 < s ∧ s ≤ 1 / 3 ∧ 0 < F ∧
    F ≤ η * constCW3 Q3 ∧
    (F < η * constCW3 Q3 ↔ dipRatioR Q2 Q3 η < 1 / Real.sqrt 2) ∧
    F ^ 2 = (27 / 4) * η ^ 2 * constCW3 Q3 ^ 2 * (1 - s) ^ 2 * s ∧
    (s < 1 / 3 → F = coneWeightEta η * constC2D Q2 * (1 - s) ^ ((3 : ℝ) / 2)) ∧
    (s = 1 / 3 → F = η * constCW3 Q3) := by
  intro s F
  have hc := t1_CW_pos h3
  have hc2 := t1_C2_pos h2
  have hA := (t1_cone_slope hη hη1).1
  have hB : 0 < (3 * Real.sqrt 3 / 2) * η * constCW3 Q3 := by positivity
  have hD : 0 < coneWeightEta η * constC2D Q2 := by positivity
  obtain ⟨hs, hs1, he, he', hsq, hiff⟩ := t1_opt_scalar hB hD
  change 0 < s at hs
  change s ≤ 1 / 3 at hs1
  change F = (3 * Real.sqrt 3 / 2) * η * constCW3 Q3 * (1 - s) * Real.sqrt s at he
  change s < 1 / 3 ↔ dipRatioR Q2 Q3 η < 1 / Real.sqrt 2 at hiff
  change F ^ 2 = ((3 * Real.sqrt 3 / 2) * η * constCW3 Q3) ^ 2 *
    (1 - s) ^ 2 * s at hsq
  have hs2 : 0 < 1 - s := by linarith
  have hp : 0 < F := by rw [he]; positivity
  have hsquare : F ^ 2 = (27 / 4) * η ^ 2 * constCW3 Q3 ^ 2 * (1 - s) ^ 2 * s := by
    rw [hsq]
    have hconst : (3 * Real.sqrt 3 / 2) ^ 2 = 27 / 4 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    rw [mul_pow, mul_pow, hconst]
  have hdiff : (η * constCW3 Q3) ^ 2 - F ^ 2 =
      (η * constCW3 Q3) ^ 2 / 4 * (1 - 3 * s) ^ 2 * (4 - 3 * s) := by
    rw [hsquare]
    ring
  have h4 : 0 < 4 - 3 * s := by linarith
  have hle : F ≤ η * constCW3 Q3 := by
    apply t1_sq_le (by positivity)
    rw [← sub_nonneg, hdiff]
    positivity
  have heq : s = 1 / 3 → F = η * constCW3 Q3 := by
    intro h
    apply t1_sq_eq hp.le (by positivity)
    rw [hsquare, h]
    ring
  refine ⟨hs, hs1, hp, hle, ?_, hsquare, he', heq⟩
  rw [← hiff]
  constructor
  · intro h
    exact lt_of_le_of_ne hs1 (fun he'' => h.ne (heq he''))
  · intro h
    have hpos : 0 < 1 - 3 * s := by linarith
    have hd : 0 < (η * constCW3 Q3) ^ 2 - F ^ 2 := by
      rw [hdiff]
      positivity
    exact lt_of_le_of_ne hle (fun he'' => by rw [he''] at hd; linarith)

private noncomputable def t1_diag (d : Fin 3 → ℝ) : Vec3 →L[ℝ] Vec3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun i => d i * x i)
      map_add' := by
        intro x y
        ext i
        change d i * (x i + y i) = d i * x i + d i * y i
        ring
      map_smul' := by
        intro c x
        ext i
        change d i * (c * x i) = c * (d i * x i)
        ring }

private lemma t1_diag_apply (d : Fin 3 → ℝ) (x : Vec3) (i : Fin 3) :
    t1_diag d x i = d i * x i := rfl

private lemma t1_diag_single (d : Fin 3 → ℝ) (j : Fin 3) :
    t1_diag d (EuclideanSpace.single j 1) =
      d j • (EuclideanSpace.single j 1 : Vec3) := by
  ext i
  change d i * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) i =
    d j * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) i
  by_cases h : i = j
  · subst i
    rfl
  · simp [Pi.single_apply, h, Ne.symm h]

private lemma t1_diag_det (d : Fin 3 → ℝ) :
    LinearMap.det (t1_diag d).toLinearMap = ∏ i, d i := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hb (j : Fin 3) : t1_diag d (b j) = d j • b j := by
    have hj : b j = EuclideanSpace.single j 1 := by simp [b]
    rw [hj, t1_diag_single]
  have hmat : LinearMap.toMatrix b b (t1_diag d).toLinearMap =
      Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change b.repr (t1_diag d (b j)) i = _
    rw [hb, map_smul, b.repr_self]
    by_cases h : i = j
    · subst j
      simp
    · simp [Matrix.diagonal_apply, Finsupp.single_apply, h, Ne.symm h]
  rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal]

private lemma t1_diag_prod_pos {d : Fin 3 → ℝ} (hd : ∀ i, 0 < d i) :
    0 < ∏ i, d i :=
  Finset.prod_pos fun i _ => hd i

private lemma t1_diag_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : Fin 3 → ℝ) (hd : ∀ i, 0 < d i) (f : Vec3 → E) :
    (∫ x : Vec3, f (t1_diag d x)) = (∏ i, d i)⁻¹ • (∫ x : Vec3, f x) := by
  have hp := t1_diag_prod_pos hd
  have hdet : LinearMap.det (t1_diag d).toLinearMap ≠ 0 := by
    rw [t1_diag_det]
    exact hp.ne'
  have h := integral_comp_linearMap_vec3 (t1_diag d).toLinearMap hdet f
  rw [t1_diag_det, abs_of_pos hp] at h
  exact h

private lemma t1_diag_mem (d : Fin 3 → ℝ) (hd : ∀ i, 0 < d i)
    {p : ENNReal} {f : Vec3 → ℂ} (hf : MemLp f p volume) (a : ℝ) :
    MemLp (fun x : Vec3 => (a : ℂ) * f (t1_diag d x)) p volume := by
  have hdet : LinearMap.det (t1_diag d).toLinearMap ≠ 0 := by
    rw [t1_diag_det]
    exact (t1_diag_prod_pos hd).ne'
  have hmap : MemLp f p (Measure.map (t1_diag d).toLinearMap volume) := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  have hmeas : AEMeasurable (t1_diag d).toLinearMap volume :=
    (t1_diag d).continuous.measurable.aemeasurable
  have hcomp := hmap.comp_of_map hmeas
  exact hcomp.const_mul (a : ℂ)

private lemma t1_diag_weak (ψ : H1State3D) (d : Fin 3 → ℝ)
    (hd : ∀ i, 0 < d i) (a : ℝ) (j : Fin 3) :
    IsWeakPartialDeriv
      (fun x => (a : ℂ) * ψ.psi (t1_diag d x))
      (fun x => ((a * d j : ℝ) : ℂ) * ψ.grad (t1_diag d x) j) j := by
  let L := t1_diag d
  let R := t1_diag (fun i => (d i)⁻¹)
  let e : Vec3 := EuclideanSpace.single j 1
  have hRL (x : Vec3) : R (L x) = x := by
    ext i
    change (d i)⁻¹ * (d i * x i) = x i
    have hi := hd i
    field_simp
  have hLR (x : Vec3) : L (R x) = x := by
    ext i
    change d i * ((d i)⁻¹ * x i) = x i
    have hi := hd i
    field_simp
  intro φ hφ hK
  have hφR : ContDiff ℝ 1 (φ ∘ R) := hφ.comp R.contDiff
  have hKR : HasCompactSupport (φ ∘ R) := by
    have hcompact : IsCompact (tsupport φ) := hK
    have him := hcompact.image L.continuous
    apply him.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ him.isClosed
    intro x hx
    exact ⟨R x, subset_closure (show R x ∈ Function.support φ from hx), hLR x⟩
  have hchain (x : Vec3) :
      fderiv ℝ φ x e =
        (d j : ℂ) * fderiv ℝ (φ ∘ R) (L x) e := by
    have he : fderiv ℝ (φ ∘ R) (L x) (L e) = fderiv ℝ φ x e := by
      rw [fderiv_comp (L x) (hφ.differentiable (by norm_num) (R (L x)))
        R.hasFDerivAt.differentiableAt, R.hasFDerivAt.fderiv,
        ContinuousLinearMap.comp_apply, hRL, hRL]
    have hLe : L e = d j • e := t1_diag_single d j
    rw [hLe, map_smul, Complex.real_smul] at he
    exact he.symm
  let F := fun y : Vec3 => ψ.psi y * fderiv ℝ (φ ∘ R) y e
  let G := fun y : Vec3 => ψ.grad y j * (φ ∘ R) y
  have hw : (∫ y : Vec3, F y) = -(∫ y : Vec3, G y) :=
    ψ.weakDeriv j (φ ∘ R) hφR hKR
  have hw' : (∫ x : Vec3, F (L x)) = -(∫ x : Vec3, G (L x)) := by
    rw [t1_diag_int d hd F, t1_diag_int d hd G, hw, smul_neg]
  have hleft :
      (fun x : Vec3 => (a : ℂ) * ψ.psi (L x) * fderiv ℝ φ x e) =
      (fun x : Vec3 => ((a * d j : ℝ) : ℂ) * F (L x)) := by
    funext x
    dsimp only [F]
    rw [hchain x, Complex.ofReal_mul]
    ring
  have hright :
      (fun x : Vec3 => ((a * d j : ℝ) : ℂ) * ψ.grad (L x) j * φ x) =
      (fun x : Vec3 => ((a * d j : ℝ) : ℂ) * G (L x)) := by
    funext x
    dsimp only [G, Function.comp_apply]
    rw [hRL]
    ring
  change (∫ x : Vec3, (a : ℂ) * ψ.psi (L x) * fderiv ℝ φ x e) =
    -(∫ x : Vec3, ((a * d j : ℝ) : ℂ) * ψ.grad (L x) j * φ x)
  rw [hleft, hright, integral_const_mul, integral_const_mul, hw', mul_neg]

private lemma t1_diag_power (d : Fin 3 → ℝ) (hd : ∀ i, 0 < d i)
    (a : ℝ) (f : Vec3 → ℂ) (n : ℕ) :
    (∫ x : Vec3, (‖(a : ℂ) * f (t1_diag d x)‖ ^ 2) ^ n) =
      (a ^ 2) ^ n * ((∏ i, d i)⁻¹ * (∫ x : Vec3, (‖f x‖ ^ 2) ^ n)) := by
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [integral_const_mul,
    t1_diag_int d hd (fun x : Vec3 => (‖f x‖ ^ 2) ^ n), smul_eq_mul]

private lemma t1_diag_state (ψ : H1State3D) (d : Fin 3 → ℝ)
    (hd : ∀ i, 0 < d i) (a : ℝ) :
    ∃ φ : H1State3D,
      φ.psi = (fun x => (a : ℂ) * ψ.psi (t1_diag d x)) ∧
      mass φ = a ^ 2 * ((∏ i, d i)⁻¹ * mass ψ) ∧
      rhoL2Sq φ = (a ^ 2) ^ 2 * ((∏ i, d i)⁻¹ * rhoL2Sq ψ) ∧
      ∀ j, gradNormSq φ j =
        (a * d j) ^ 2 * ((∏ i, d i)⁻¹ * gradNormSq ψ j) := by
  let φ : H1State3D :=
    { psi := fun x => (a : ℂ) * ψ.psi (t1_diag d x)
      grad := fun x j => ((a * d j : ℝ) : ℂ) * ψ.grad (t1_diag d x) j
      memLp_psi := t1_diag_mem d hd ψ.memLp_psi a
      memLp_grad := fun j => t1_diag_mem d hd (ψ.memLp_grad j) (a * d j)
      weakDeriv := t1_diag_weak ψ d hd a
      memLp_four := t1_diag_mem d hd ψ.memLp_four a
      memLp_five := t1_diag_mem d hd ψ.memLp_five a }
  refine ⟨φ, rfl, ?_, ?_, ?_⟩
  · have h := t1_diag_power d hd a ψ.psi 1
    simp only [pow_one] at h
    exact h
  · exact t1_diag_power d hd a ψ.psi 2
  · intro j
    have h := t1_diag_power d hd (a * d j) (fun x => ψ.grad x j) 1
    simp only [pow_one] at h
    exact h

private lemma t1_stretched_state (ψ : H1State3D) {t : ℝ} (ht : 0 < t) :
    ∃ φ : H1State3D,
      mass φ = mass ψ ∧
      rhoL2Sq φ = t * rhoL2Sq ψ ∧
      gradFullNormSq φ = gradPerpNormSq ψ + t ^ 2 * gradNormSq ψ 2 := by
  let d : Fin 3 → ℝ := fun i => if i = 2 then t else 1
  have hd : ∀ i, 0 < d i := by
    intro i
    dsimp [d]
    split
    · exact ht
    · norm_num
  have hprod : (∏ i, d i) = t := by
    simp [Fin.prod_univ_three, d]
  obtain ⟨φ, _, hm, hr, hg⟩ := t1_diag_state ψ d hd (Real.sqrt t)
  simp only [hprod, mul_pow, Real.sq_sqrt ht.le] at hm hr hg
  refine ⟨φ, ?_, ?_, ?_⟩
  · rw [hm]
    field_simp
  · rw [hr]
    field_simp
  · unfold gradFullNormSq gradPerpNormSq
    rw [hg 0, hg 1, hg 2]
    norm_num [d]
    field_simp
    <;> ring

private lemma t1_scaled_bound {Q : ℝ} (hw : SharpWeinstein3D Q)
    (ψ : H1State3D) {t : ℝ} (ht : 0 < t) :
    (t * rhoL2Sq ψ) ^ 2 ≤ constCW3 Q ^ 2 * mass ψ *
      (gradPerpNormSq ψ + t ^ 2 * gradNormSq ψ 2) ^ 3 := by
  obtain ⟨φ, hm, hr, hg⟩ := t1_stretched_state ψ ht
  have h := pow_le_pow_left₀ (rhoL2Sq_nonneg φ) (hw.bound φ) 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (mass_nonneg φ),
    t1_sq32 (gradFullNormSq_nonneg φ), hm, hr, hg] at h
  exact h

private lemma t1_aniso_cut {Q : ℝ} (hw : SharpWeinstein3D Q)
    (ψ : H1State3D) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1 / 3)
    (hperp : (1 - s) * gradFullNormSq ψ ≤ gradPerpNormSq ψ) :
    rhoL2Sq ψ ^ 2 ≤ (27 / 4) * constCW3 Q ^ 2 * (1 - s) ^ 2 * s *
      mass ψ * gradFullNormSq ψ ^ 3 := by
  let t := Real.sqrt ((1 - s) / (2 * s))
  have hs' : 0 < 1 - s := by linarith
  have ht : 0 < t := by dsimp [t]; positivity
  have hte : t ^ 2 = (1 - s) / (2 * s) := Real.sq_sqrt (by positivity)
  have hte' : t ^ 2 * (2 * s) = 1 - s := by
    rw [hte, div_mul_cancel₀ _ (by positivity)]
  have ht1 : 1 ≤ t ^ 2 := by
    rw [hte]
    apply (le_div_iff₀ (by positivity : 0 < 2 * s)).2
    linarith
  have hsum : gradFullNormSq ψ = gradPerpNormSq ψ + gradNormSq ψ 2 := rfl
  have hz : gradNormSq ψ 2 ≤ s * gradFullNormSq ψ := by
    linarith only [hsum, hperp]
  have hg : gradPerpNormSq ψ + t ^ 2 * gradNormSq ψ 2 ≤
      (3 / 2 : ℝ) * (1 - s) * gradFullNormSq ψ := by
    have hmul := mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr ht1)
    have hmul' := congrArg (fun x : ℝ => x * gradFullNormSq ψ) hte'
    linarith only [hmul, hmul', hsum]
  have hgp := gradPerpNormSq_nonneg ψ
  have hgz := gradNormSq_nonneg ψ 2
  have hm := mass_nonneg ψ
  have hpow := pow_le_pow_left₀ (by positivity) hg 3
  have hbound := (t1_scaled_bound hw ψ ht).trans
    (mul_le_mul_of_nonneg_left hpow (by positivity))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
  calc
    _ = (t * rhoL2Sq ψ) ^ 2 := by ring
    _ ≤ _ := hbound
    _ = (1 - s) * ((27 / 8 : ℝ) * constCW3 Q ^ 2 * (1 - s) ^ 2 *
        mass ψ * gradFullNormSq ψ ^ 3) := by ring
    _ = _ := by rw [← hte']; ring

private lemma t1_dip_bound {Q2 Q3 : ℝ} (h2 : 0 < Q2)
    (hHLS : LiebHLS2D) (hW2 : Weinstein2D Q2) (hW3 : SharpWeinstein3D Q3)
    {η : ℝ} (hη : 0 < η) (hη1 : η < 1) (ψ : H1State3D) :
    coneFunctional η ψ ≤
      dipFMax Q2 Q3 η * Real.sqrt (mass ψ) * gradFullNormSq ψ ^ ((3 : ℝ) / 2) := by
  let s := dipOptS Q2 Q3 η
  let F := dipFMax Q2 Q3 η
  obtain ⟨hs, hs1, hp, _, _, hsq, he, heq⟩ :=
    t1_opt_props h2 hW3.hQ3D_pos hη hη1
  change 0 < s at hs
  change s ≤ 1 / 3 at hs1
  change 0 < F at hp
  have hs2 : 0 < 1 - s := by linarith
  have hG := gradFullNormSq_nonneg ψ
  have hm := mass_nonneg ψ
  have hbasic : coneFunctional η ψ ≤ η * rhoL2Sq ψ := by
    rw [t1_cone_eq]
    exact sub_le_self _ (t1_moment_nonneg ψ)
  by_cases hthird : s = 1 / 3
  · rw [heq hthird]
    calc
      _ ≤ η * rhoL2Sq ψ := hbasic
      _ ≤ η * (constCW3 Q3 * Real.sqrt (mass ψ) *
          gradFullNormSq ψ ^ ((3 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left (hW3.bound ψ) hη.le
      _ = _ := by ring
  have hlt : s < 1 / 3 := lt_of_le_of_ne hs1 hthird
  by_cases hperp : gradPerpNormSq ψ ≤ (1 - s) * gradFullNormSq ψ
  · have hcone := ((lemma_0_a_axial_cone_proof h2 hHLS hW2).2.2.1 η hη hη1).2 ψ
    have hA := (t1_cone_slope hη hη1).1
    have hC := t1_C2_pos h2
    have hpow := Real.rpow_le_rpow (gradPerpNormSq_nonneg ψ) hperp
      (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [he hlt]
    calc
      _ ≤ _ := hcone
      _ ≤ coneWeightEta η * constC2D Q2 * Real.sqrt (mass ψ) *
          ((1 - s) * gradFullNormSq ψ) ^ ((3 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by
        rw [Real.mul_rpow hs2.le hG]
        ring
  · have ha := t1_aniso_cut hW3 ψ hs hs1 (le_of_not_ge hperp)
    apply hbasic.trans
    apply t1_sq_le (by positivity)
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hm, t1_sq32 hG, hsq]
    exact (mul_le_mul_of_nonneg_left ha (sq_nonneg η)).trans_eq (by ring)

private lemma t1_effective_bound (P : PhysicalParams) (ha : 0 < alphaEff P)
    {Q2 Q3 : ℝ} (h2 : 0 < Q2) (hHLS : LiebHLS2D)
    (hW2 : Weinstein2D Q2) (hW3 : SharpWeinstein3D Q3) :
    0 < constCEff P Q2 Q3 ∧
    ∀ ψ : H1State3D, t1_strength P ψ ≤
      constCEff P Q2 Q3 * Real.sqrt (mass ψ) * gradFullNormSq ψ ^ ((3 : ℝ) / 2) := by
  unfold constCEff
  split
  · rename_i h
    obtain ⟨hc, hg⟩ := h
    obtain ⟨hη, hη', _⟩ := t1_eta_basic P hg hc ha
    have hη1 : etaStar P < 1 := by linarith
    have hp := (t1_opt_props h2 hW3.hQ3D_pos hη hη1).2.2.1
    refine ⟨div_pos hp hη, ?_⟩
    intro ψ
    apply le_of_mul_le_mul_left _ hη
    rw [t1_strength_cone P hc ha ψ]
    calc
      _ ≤ _ := t1_dip_bound h2 hHLS hW2 hW3 hη hη1 ψ
      _ = _ := by field_simp
  · exact ⟨t1_CW_pos hW3.hQ3D_pos, fun ψ =>
      (t1_strength_le P ha ψ).trans (hW3.bound ψ)⟩

private lemma t1_dip_floor (P : PhysicalParams) (hc : 0 < P.Cdd)
    (ha : 0 < alphaEff P) (Q2 Q3 : ℝ) :
    nBindDip P Q2 Q3 =
      t1_floor P (dipFMax Q2 Q3 (etaStar P) / etaStar P) := by
  have hη : 0 < etaStar P := div_pos ha hc
  have he : alphaEff P = P.Cdd * etaStar P := by
    unfold etaStar
    field_simp
  have hpow : alphaEff P ^ ((5 : ℝ) / 2) =
      P.Cdd ^ ((5 : ℝ) / 2) * (etaStar P ^ ((3 : ℝ) / 2) * etaStar P) := by
    calc
      _ = (P.Cdd * etaStar P) ^ ((5 : ℝ) / 2) := by rw [← he]
      _ = _ := by
        rw [Real.mul_rpow hc.le hη.le]
        congr 1
        rw [show (5 : ℝ) / 2 = 3 / 2 + 1 by norm_num,
          Real.rpow_add hη, Real.rpow_one]
  unfold nBindDip t1_floor
  rw [hpow]
  have hd : P.Cdd ^ ((5 : ℝ) / 2) *
      (etaStar P ^ ((3 : ℝ) / 2) * etaStar P) *
      (dipFMax Q2 Q3 (etaStar P) / etaStar P) =
      P.Cdd ^ ((5 : ℝ) / 2) * etaStar P ^ ((3 : ℝ) / 2) *
      dipFMax Q2 Q3 (etaStar P) := by
    field_simp
  rw [hd]

private lemma t1_floor_comparison (P : PhysicalParams) (ha : 0 < alphaEff P)
    (hg : 0 < P.gammaQF) {C D : ℝ} (hc : 0 < C) (hd : 0 < D) :
    (t1_floor P C ≤ t1_floor P D ↔ D ≤ C) ∧
    (t1_floor P C < t1_floor P D ↔ D < C) := by
  have hh := P.hhbar
  have hm := P.hmass
  have hnum : 0 < Real.sqrt (500 / 27) *
      (P.gammaQF * (P.hbar ^ 2 / P.mass) ^ ((3 : ℝ) / 2)) := by positivity
  have hap : 0 < alphaEff P ^ ((5 : ℝ) / 2) := by positivity
  unfold t1_floor
  constructor
  · rw [div_le_div_iff₀ (mul_pos hap hc) (mul_pos hap hd)]
    exact ⟨fun h => le_of_mul_le_mul_left (le_of_mul_le_mul_left h hnum) hap,
      fun h => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hap.le) hnum.le⟩
  · rw [div_lt_div_iff₀ (mul_pos hap hc) (mul_pos hap hd)]
    exact ⟨fun h => lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left h hnum.le) hap.le,
      fun h => mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h hap) hnum⟩

private lemma t1_dip_floors {Q2 Q3 : ℝ} (h2 : 0 < Q2)
    (hHLS : LiebHLS2D) (hW2 : Weinstein2D Q2) (hW3 : SharpWeinstein3D Q3)
    (P : PhysicalParams) (hg : 0 < P.g) (hc : 0 < P.Cdd)
    (he : 1 < epsDD P) (hγ : 0 < P.gammaQF) :
    nBindIso P Q3 ≤ nBindDip P Q2 Q3 ∧
    (∀ ψ : H1State3D, 0 < mass ψ → energyFree P ψ ≤ 0 →
      nBindDip P Q2 Q3 < mass ψ) ∧
    (∀ ψ : H1State3D, 0 < mass ψ → IsScalingStationary P TrapParams.free ψ →
      Real.sqrt (2 / 3) * nBindDip P Q2 Q3 < mass ψ) := by
  have ha := t1_alpha_eps P hg he
  obtain ⟨hη, hη', _⟩ := t1_eta_basic P hg hc ha
  have hη1 : etaStar P < 1 := by linarith
  have ho := t1_opt_props h2 hW3.hQ3D_pos hη hη1
  have hp := ho.2.2.1
  have hle := ho.2.2.2.1
  have hc' := div_pos hp hη
  have hw := (t1_effective_bound P ha h2 hHLS hW2 hW3).2
  unfold constCEff at hw
  rw [if_pos ⟨hc, hg⟩] at hw
  rw [t1_iso_floor, t1_dip_floor P hc ha]
  constructor
  · apply (t1_floor_comparison P ha hγ (t1_CW_pos hW3.hQ3D_pos) hc').1.mpr
    apply (div_le_iff₀ hη).2
    linarith
  · apply t1_floor_pair P ha hγ hc'
    intro ψ hm hj
    have hstrict := t1_strength_strict P hc ha hm
    have hcube := (pow_lt_pow_left₀ hstrict hj.le (by decide : (3 : ℕ) ≠ 0)).trans_le
      (holder_rho_sq_le ψ)
    have hsq := pow_le_pow_left₀ hj.le (hw ψ) 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hm.le, t1_sq32 (gradFullNormSq_nonneg ψ)] at hsq
    have hL := (t1_lhy_pos P hγ hm).1
    calc
      _ = t1_strength P ψ ^ 2 * t1_strength P ψ ^ 3 := by ring
      _ < t1_strength P ψ ^ 2 * (mass ψ * lhyIntegralFun ψ.psi ^ 2) :=
        mul_lt_mul_of_pos_left hcube (sq_pos_of_pos hj)
      _ ≤ _ := (mul_le_mul_of_nonneg_right hsq
        (show 0 ≤ mass ψ * lhyIntegralFun ψ.psi ^ 2 by positivity)).trans_eq (by ring)

private lemma t1_dip_cutoff {Q2 Q3 : ℝ} (h2 : 0 < Q2) (h3 : 0 < Q3)
    (hr : 1 / Real.sqrt 2 < dipRatioR Q2 Q3 (1 / 3)) :
    ∃! ηc : ℝ, 0 < ηc ∧ ηc < 1 / 3 ∧ dipRatioR Q2 Q3 ηc = 1 / Real.sqrt 2 ∧
      ∀ P : PhysicalParams, 0 < P.g → 0 < P.Cdd → 1 < epsDD P → 0 < P.gammaQF →
        (nBindIso P Q3 < nBindDip P Q2 Q3 ↔ etaStar P < ηc) := by
  obtain ⟨ηc, ⟨hc0, hc1, hce⟩, hu⟩ := t1_ratio_root h2 h3 hr
  refine ⟨ηc, ⟨hc0, hc1, hce, ?_⟩, ?_⟩
  · intro P hg hc he hγ
    have ha := t1_alpha_eps P hg he
    obtain ⟨hη, hη', _⟩ := t1_eta_basic P hg hc ha
    have hη1 : etaStar P < 1 := by linarith
    have ho := t1_opt_props h2 h3 hη hη1
    have hp := ho.2.2.1
    have hiff := ho.2.2.2.2.1
    have hm := (t1_ratio_props h2 h3).1
    rw [t1_iso_floor, t1_dip_floor P hc ha,
      (t1_floor_comparison P ha hγ (t1_CW_pos h3) (div_pos hp hη)).2,
      div_lt_iff₀ hη, mul_comm (constCW3 Q3), hiff, ← hce]
    exact hm.lt_iff_lt ⟨hη, hη1⟩ ⟨hc0, by linarith⟩
  · intro y hy
    exact hu y ⟨hy.1, hy.2.1, hy.2.2.1⟩

private lemma t1_cone_relative {Q2 : ℝ} (h2 : 0 < Q2)
    (hHLS : LiebHLS2D) (hW2 : Weinstein2D Q2) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0),
      |coneWeightEta x / ((2 / (3 * Real.pi)) * x ^ ((3 : ℝ) / 2)) - 1| ≤ M * x := by
  obtain ⟨c, hc, hbound⟩ :=
    (lemma_0_a_axial_cone_proof h2 hHLS hW2).2.2.2.exists_pos
  let k : ℝ := 2 / (3 * Real.pi)
  let b : ℝ := 1 / (5 * Real.pi)
  have hk : 0 < k := by unfold k; positivity
  have hb : 0 < b := by unfold b; positivity
  refine ⟨(c + b) / k, by positivity, ?_⟩
  filter_upwards [hbound.bound, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with x he hx hx1
  change 0 < x at hx
  change x < 1 at hx1
  change ‖coneWeightEta x - k * x ^ ((3 : ℝ) / 2) -
    b * x ^ ((5 : ℝ) / 2)‖ ≤ c * ‖x ^ ((7 : ℝ) / 2)‖ at he
  have h5 : x ^ ((5 : ℝ) / 2) = x ^ ((3 : ℝ) / 2) * x := by
    rw [show (5 : ℝ) / 2 = 3 / 2 + 1 by norm_num,
      Real.rpow_add hx, Real.rpow_one]
  have h7 : x ^ ((7 : ℝ) / 2) = x ^ ((3 : ℝ) / 2) * x ^ 2 := by
    rw [show (7 : ℝ) / 2 = 3 / 2 + 2 by norm_num, Real.rpow_add hx]
    norm_num
  have hp : 0 < x ^ ((3 : ℝ) / 2) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (show 0 < x ^ ((7 : ℝ) / 2) by positivity),
    h5, h7, abs_le] at he
  have hx2 : x ^ 2 ≤ x := by nlinarith
  have hsmall := mul_le_mul_of_nonneg_left hx2 (mul_pos hc hp).le
  have hpos := mul_pos hk hp
  change |coneWeightEta x / (k * x ^ ((3 : ℝ) / 2)) - 1| ≤ (c + b) / k * x
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hpos]
    have hterm : (c + b) / k * x * (k * x ^ ((3 : ℝ) / 2)) =
        (c + b) * x * x ^ ((3 : ℝ) / 2) := by field_simp
    linarith only [he.1, hsmall, hterm, mul_pos (mul_pos hb hp) hx]
  · rw [sub_le_iff_le_add, div_le_iff₀ hpos]
    have hterm : (c + b) / k * x * (k * x ^ ((3 : ℝ) / 2)) =
        (c + b) * x * x ^ ((3 : ℝ) / 2) := by field_simp
    linarith only [he.2, hsmall, hterm]

private lemma t1_dip_normalization {Q2 Q3 hbar m g γ d : ℝ}
    (h2 : 0 < Q2) (hh : 0 < hbar) (hm : 0 < m)
    (hg : 0 < g) (hγ : 0 < γ) (hd : 0 < d)
    {x s : ℝ} (hx : x = d / (3 * (1 + d))) (hs : s < 1)
    (hA : 0 < coneWeightEta x)
    (hF : dipFMax Q2 Q3 x =
      coneWeightEta x * constC2D Q2 * (1 - s) ^ ((3 : ℝ) / 2)) :
    let P := mkDipolarParams hbar m g γ (1 + d) hh hm hg hγ
    (g ^ ((5 : ℝ) / 2) * nBindDip P Q2 Q3 /
      (γ * (hbar ^ 2 / m) ^ ((3 : ℝ) / 2))) /
      ((5 * Real.sqrt 5 * Real.pi / constC2D Q2) * d ^ (-(3 : ℝ))) =
    Real.sqrt (1 + d) /
      ((coneWeightEta x / ((2 / (3 * Real.pi)) * x ^ ((3 : ℝ) / 2))) *
        (1 - s) ^ ((3 : ℝ) / 2)) := by
  intro P
  have hp : 0 < 1 + d := by positivity
  have hxp : 0 < x := by rw [hx]; positivity
  have hs' : 0 < 1 - s := sub_pos.mpr hs
  have hc := t1_C2_pos h2
  have hdd : P.Cdd = 3 * g * (1 + d) := by
    change 3 * g * max (1 + d) 0 = _
    rw [max_eq_left hp.le]
  have heta : etaStar P = x := by
    unfold etaStar alphaEff
    rw [hdd, hx]
    change (3 * g * (1 + d) / 3 - g) / (3 * g * (1 + d)) = _
    field_simp
    <;> ring
  have hconst :
      Real.sqrt (500 / 27) * g ^ ((5 : ℝ) / 2) * d ^ 3 =
      (5 * Real.sqrt 5 * Real.pi) * Real.sqrt (1 + d) *
        (3 * g * (1 + d)) ^ ((5 : ℝ) / 2) * x ^ ((3 : ℝ) / 2) *
        ((2 / (3 * Real.pi)) * x ^ ((3 : ℝ) / 2)) := by
    apply t1_sq_eq (by positivity) (by positivity)
    simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 500 / 27),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sq_sqrt hp.le,
      t1_sq52 hg.le, t1_sq52 (by positivity : 0 ≤ 3 * g * (1 + d)),
      t1_sq32 hxp.le]
    rw [hx]
    field_simp
    <;> ring
  have hd3 : d ^ (-(3 : ℝ)) = (d ^ 3)⁻¹ := by
    rw [Real.rpow_neg hd.le]
    norm_num
  unfold nBindDip
  rw [heta, hdd, hF, hd3]
  have hγ' : P.gammaQF = γ := rfl
  have hh' : P.hbar = hbar := rfl
  have hm' : P.mass = m := rfl
  rw [hγ', hh', hm']
  calc
    _ = (Real.sqrt (500 / 27) * g ^ ((5 : ℝ) / 2) * d ^ 3) /
        ((5 * Real.sqrt 5 * Real.pi) *
          (3 * g * (1 + d)) ^ ((5 : ℝ) / 2) * x ^ ((3 : ℝ) / 2) *
          coneWeightEta x * (1 - s) ^ ((3 : ℝ) / 2)) := by
            field_simp
            <;> ring
    _ = _ := by
      rw [hconst]
      field_simp
      <;> ring

private lemma t1_dip_asymptotic {Q2 Q3 : ℝ} (h2 : 0 < Q2)
    (hHLS : LiebHLS2D) (hW2 : Weinstein2D Q2) (h3 : 0 < Q3)
    (hbar m g gammaQF : ℝ) (hh : 0 < hbar) (hm : 0 < m)
    (hg : 0 < g) (hgam : 0 < gammaQF) :
    (fun δ : ℝ =>
      let P := mkDipolarParams hbar m g gammaQF (1 + δ) hh hm hg hgam
      (g ^ ((5 : ℝ) / 2) * nBindDip P Q2 Q3 /
        (gammaQF * (hbar ^ 2 / m) ^ ((3 : ℝ) / 2))) /
        ((5 * Real.sqrt 5 * Real.pi / constC2D Q2) * δ ^ (-(3 : ℝ))) - 1)
    =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun δ : ℝ => δ) := by
  obtain ⟨M, hM, hrel⟩ := t1_cone_relative h2 hHLS hW2
  let k : ℝ := 2 / (3 * Real.pi)
  let D := constC2D Q2
  let B := (3 * Real.sqrt 3 / 2) * constCW3 Q3
  let R := k * D / B
  let S := 4 * R ^ 2
  have hk : 0 < k := by unfold k; positivity
  have hD : 0 < D := t1_C2_pos h2
  have hB : 0 < B := mul_pos (by positivity) (t1_CW_pos h3)
  have hR : 0 < R := div_pos (mul_pos hk hD) hB
  have hS : 0 < S := by unfold S; positivity
  have ht : Tendsto (fun d : ℝ => d / (3 * (1 + d)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hcont : ContinuousAt (fun d : ℝ => d / (3 * (1 + d))) 0 := by
        fun_prop (disch := norm_num)
      simpa [ContinuousWithinAt] using
        (hcont.continuousWithinAt (s := Set.Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with d hd
      change 0 < d at hd
      change 0 < d / (3 * (1 + d))
      positivity
  refine Asymptotics.IsBigO.of_bound (6 * (1 + M + 2 * S)) ?_
  filter_upwards [ht.eventually hrel, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < 1 / (2 * M) by positivity)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < 1 / (3 * S) by positivity))]
    with d hrel' hd hd1 hMd hSd
  change 0 < d at hd
  change d < 1 at hd1
  change d < 1 / (2 * M) at hMd
  change d < 1 / (3 * S) at hSd
  have hMd' := (lt_div_iff₀ (show 0 < 2 * M by positivity)).1 hMd
  have hSd' := (lt_div_iff₀ (show 0 < 3 * S by positivity)).1 hSd
  let x := d / (3 * (1 + d))
  let s := dipOptS Q2 Q3 x
  let u := coneWeightEta x / (k * x ^ ((3 : ℝ) / 2))
  let v := (1 - s) ^ ((3 : ℝ) / 2)
  have hx : 0 < x := by unfold x; positivity
  have hxd : x ≤ d := by
    unfold x
    apply (div_le_iff₀ (by positivity : 0 < 3 * (1 + d))).2
    nlinarith
  have hx1 : x < 1 := hxd.trans_lt hd1
  have hA := (t1_cone_slope hx hx1).1
  change |u - 1| ≤ M * x at hrel'
  have huerr := hrel'.trans (mul_le_mul_of_nonneg_left hxd hM.le)
  rw [abs_le] at huerr
  have hu : 1 / 2 ≤ u := by linarith
  have hu2 : u ≤ 2 := by linarith
  have hup : 0 < u := by linarith
  obtain ⟨hs, hs1, _, _, _, _, hF, _⟩ := t1_opt_props h2 h3 hx hx1
  change 0 < s at hs
  change s ≤ 1 / 3 at hs1
  have hr2 : dipRatioR Q2 Q3 x ^ 2 = R ^ 2 * u ^ 2 * x := by
    have hr : dipRatioR Q2 Q3 x =
        R * u * x ^ ((3 : ℝ) / 2) / x := by
      unfold dipRatioR R u B D
      field_simp
      <;> ring
    rw [hr, div_pow, mul_pow, mul_pow, t1_sq32 hx.le]
    field_simp
    <;> ring
  have hsb : s ≤ S * d := by
    calc
      _ ≤ dipRatioR Q2 Q3 x ^ 2 / (1 + dipRatioR Q2 Q3 x ^ 2) :=
        min_le_left _ _
      _ ≤ dipRatioR Q2 Q3 x ^ 2 :=
        div_le_self (sq_nonneg _) (by linarith [sq_nonneg (dipRatioR Q2 Q3 x)])
      _ = R ^ 2 * u ^ 2 * x := hr2
      _ ≤ R ^ 2 * 2 ^ 2 * d :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hup.le hu2 2) (sq_nonneg R)) hxd hx.le (by positivity)
      _ = _ := by unfold S; ring
  have hst : s < 1 / 3 := by linarith
  have hs' : 0 < 1 - s := by linarith
  have hv : 0 < v := by unfold v; positivity
  have hv2 : v ^ 2 = (1 - s) ^ 3 := t1_sq32 hs'.le
  have hv1 : v ≤ 1 := by
    apply t1_sq_le zero_le_one
    rw [hv2, one_pow]
    exact pow_le_one₀ hs'.le (by linarith)
  have hvl : 1 - 2 * s ≤ v := by
    have hsq : (1 - s) ^ 2 ≤ v := by
      apply t1_sq_le hv.le
      rw [hv2]
      have ht' := mul_le_of_le_one_right
        (show 0 ≤ (1 - s) ^ 3 by positivity) (show 1 - s ≤ 1 by linarith)
      linarith only [ht']
    nlinarith
  have huv : 1 / 6 ≤ u * v := by
    have hvl' : 1 / 3 ≤ v := by linarith
    have hmul := mul_le_mul hu hvl' (by norm_num) hup.le
    linarith
  have huvl : 1 - (M + 2 * S) * d ≤ u * v := by
    have h1 : 1 - M * d ≤ u := by linarith
    have h2' := mul_le_mul_of_nonneg_right h1 hv.le
    have h3' := mul_le_mul_of_nonneg_left hv1 (mul_pos hM hd).le
    linarith only [h2', h3', hvl, hsb]
  have huvu : u * v ≤ 1 + M * d := by
    linarith only [mul_le_of_le_one_right hup.le hv1, huerr.2]
  have hroot := Real.sq_sqrt (show 0 ≤ 1 + d by positivity)
  have hroot0 := Real.sqrt_nonneg (1 + d)
  have hroot1 : 1 ≤ Real.sqrt (1 + d) := by nlinarith
  have hroot2 : Real.sqrt (1 + d) ≤ 1 + d := by nlinarith
  have he := t1_dip_normalization (Q3 := Q3) h2 hh hm hg hgam hd
    (x := x) (s := s) rfl (by linarith) hA (hF hst)
  let P := mkDipolarParams hbar m g gammaQF (1 + d) hh hm hg hgam
  change (g ^ ((5 : ℝ) / 2) * nBindDip P Q2 Q3 /
      (gammaQF * (hbar ^ 2 / m) ^ ((3 : ℝ) / 2))) /
      ((5 * Real.sqrt 5 * Real.pi / constC2D Q2) * d ^ (-(3 : ℝ))) =
    Real.sqrt (1 + d) / (u * v) at he
  change ‖(g ^ ((5 : ℝ) / 2) * nBindDip P Q2 Q3 /
      (gammaQF * (hbar ^ 2 / m) ^ ((3 : ℝ) / 2))) /
      ((5 * Real.sqrt 5 * Real.pi / constC2D Q2) * d ^ (-(3 : ℝ))) - 1‖ ≤
    6 * (1 + M + 2 * S) * ‖d‖
  rw [he, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hd, abs_le]
  have hmuv := mul_le_mul_of_nonneg_left huv
    (show 0 ≤ 6 * (1 + M + 2 * S) * d by positivity)
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ (mul_pos hup hv)]
    linarith only [hmuv, huvu, hroot1, hd, mul_pos hS hd]
  · rw [sub_le_iff_le_add, div_le_iff₀ (mul_pos hup hv)]
    linarith only [hmuv, huvl, hroot2]

private lemma t1_lima_coefficient (P : PhysicalParams) (hg : 0 < P.g)
    (hc : 0 < P.Cdd) :
    Real.sqrt (500 / 27) *
        ((32 / 3) * P.g * Real.sqrt ((aS P) ^ 3 / Real.pi) *
          (P.hbar ^ 2 / P.mass) ^ ((3 : ℝ) / 2)) /
        P.Cdd ^ ((5 : ℝ) / 2) =
      (40 * Real.sqrt 5 / (243 * Real.pi ^ 2)) / (epsDD P) ^ ((5 : ℝ) / 2) := by
  have hh := P.hhbar
  have hm := P.hmass
  have he : 0 < epsDD P := by unfold epsDD; positivity
  have ha : 0 < aS P := by unfold aS; positivity
  have hk : 0 ≤ P.hbar ^ 2 / P.mass := by positivity
  have hp := Real.pi_pos
  apply t1_sq_eq (by positivity) (by positivity)
  rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 500 / 27),
    Real.sq_sqrt (by positivity : 0 ≤ (aS P) ^ 3 / Real.pi),
    t1_sq32 hk, t1_sq52 hc.le]
  simp only [div_pow, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), t1_sq52 he.le]
  unfold epsDD aS
  field_simp
  <;> ring

private lemma t1_lima_identity (Q2 Q3 : ℝ) (P : PhysicalParams) (hg : 0 < P.g)
    (hc : 0 < P.Cdd)
    (hγ : P.gammaQF =
      (32 / 3) * P.g * Real.sqrt ((aS P) ^ 3 / Real.pi) * limaPelsterQ5 (epsDD P)) :
    nBindDip P Q2 Q3 = nBindPhys Q2 Q3 (epsDD P) := by
  have heta : (epsDD P - 1) / (3 * epsDD P) = etaStar P := by
    unfold epsDD etaStar alphaEff
    field_simp
    <;> ring
  unfold nBindDip nBindPhys
  dsimp only
  rw [heta, hγ]
  calc
    _ = (Real.sqrt (500 / 27) *
          ((32 / 3) * P.g * Real.sqrt ((aS P) ^ 3 / Real.pi) *
            (P.hbar ^ 2 / P.mass) ^ ((3 : ℝ) / 2)) /
          P.Cdd ^ ((5 : ℝ) / 2)) *
        (limaPelsterQ5 (epsDD P) /
          (etaStar P ^ ((3 : ℝ) / 2) * dipFMax Q2 Q3 (etaStar P))) := by
            simp only [div_eq_mul_inv, mul_inv_rev]
            ring
    _ = _ := by
      rw [t1_lima_coefficient P hg hc]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

theorem theorem_1_c_dipolar_sharpening_proof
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
      nBindDip P Q2D_L2Sq Q3D_L2Sq = nBindPhys Q2D_L2Sq Q3D_L2Sq (epsDD P)) := by
  refine ⟨t1_dip_floors hQ2D hHLS hW2D hW3D,
    t1_dip_cutoff hQ2D hW3D.hQ3D_pos hr_third,
    t1_dip_asymptotic hQ2D hHLS hW2D hW3D.hQ3D_pos, ?_⟩
  intro P hg hc _ hγ
  exact t1_lima_identity _ _ P hg hc hγ

private noncomputable def t1_env (P : PhysicalParams) (C N : ℝ) : ℝ :=
  sInf {y : ℝ | ∃ x : ℝ, 0 ≤ x ∧ y = energyEnvelopePhi P C N x}

private noncomputable def t1_K (P : PhysicalParams) (C N : ℝ) : ℝ :=
  (P.hbar ^ 2 / (2 * P.mass)) * C ^ (-(2 : ℝ) / 3) * N ^ (-(2 : ℝ) / 3)

private lemma t1_K_pos (P : PhysicalParams) {C N : ℝ} (hc : 0 < C) (hn : 0 < N) :
    0 < t1_K P C N := by
  have hh := P.hhbar
  have hm := P.hmass
  unfold t1_K
  positivity

private lemma t1_env_zero (P : PhysicalParams) (C N : ℝ) :
    energyEnvelopePhi P C N 0 = 0 := by
  unfold energyEnvelopePhi
  rw [Real.zero_rpow (by norm_num : (2 : ℝ) / 3 ≠ 0),
    Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0)]
  ring

private lemma t1_bulk_factor (P : PhysicalParams) (ha : 0 < alphaEff P)
    (hg : 0 < P.gammaQF) {x : ℝ} (hx : 0 ≤ x) :
    let b := 5 * alphaEff P / (6 * P.gammaQF)
    eBulk P x - eEq P =
      (2 / 5) * P.gammaQF * (Real.sqrt x - b) ^ 2 * (Real.sqrt x + b / 2) := by
  intro b
  have hroot : x ^ ((3 : ℝ) / 2) = Real.sqrt x * x := by
    apply t1_sq_eq (by positivity) (by positivity)
    rw [t1_sq32 hx, mul_pow, Real.sq_sqrt hx]
    ring
  have he : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx
  unfold eBulk eEq
  rw [hroot]
  dsimp [b]
  generalize Real.sqrt x = y at he ⊢
  rw [← he]
  field_simp
  <;> ring

private lemma t1_bulk_lower (P : PhysicalParams) (ha : 0 < alphaEff P)
    (hg : 0 < P.gammaQF) {x : ℝ} (hx : 0 ≤ x) :
    eEq P ≤ eBulk P x := by
  have h := t1_bulk_factor P ha hg hx
  apply sub_nonneg.mp
  rw [h]
  positivity

private lemma t1_phi_decomp (P : PhysicalParams) (C N x : ℝ) :
    energyEnvelopePhi P C N x =
      t1_K P C N * x ^ ((2 : ℝ) / 3) + eBulk P x := by
  unfold energyEnvelopePhi t1_K eBulk
  ring

private lemma t1_phi_lower (P : PhysicalParams) (ha : 0 < alphaEff P)
    (hg : 0 < P.gammaQF) {C N : ℝ} (hc : 0 < C) (hn : 0 < N)
    {x : ℝ} (hx : 0 ≤ x) :
    eEq P ≤ energyEnvelopePhi P C N x := by
  rw [t1_phi_decomp]
  have hk := t1_K_pos P hc hn
  exact (t1_bulk_lower P ha hg hx).trans
    (le_add_of_nonneg_left (by positivity))

private lemma t1_env_bdd (P : PhysicalParams) (ha : 0 < alphaEff P)
    (hg : 0 < P.gammaQF) {C N : ℝ} (hc : 0 < C) (hn : 0 < N) :
    BddBelow {y : ℝ | ∃ x : ℝ, 0 ≤ x ∧ y = energyEnvelopePhi P C N x} := by
  refine ⟨eEq P, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  exact t1_phi_lower P ha hg hc hn hx

private lemma t1_env_le (P : PhysicalParams) (ha : 0 < alphaEff P)
    (hg : 0 < P.gammaQF) {C N : ℝ} (hc : 0 < C) (hn : 0 < N)
    {x : ℝ} (hx : 0 ≤ x) :
    t1_env P C N ≤ energyEnvelopePhi P C N x := by
  exact csInf_le (t1_env_bdd P ha hg hc hn) ⟨x, hx, rfl⟩

private lemma t1_env_nonpos (P : PhysicalParams) (ha : 0 < alphaEff P)
    (hg : 0 < P.gammaQF) {C N : ℝ} (hc : 0 < C) (hn : 0 < N) :
    t1_env P C N ≤ 0 := by
  simpa only [t1_env_zero] using t1_env_le P ha hg hc hn (le_refl (0 : ℝ))

private lemma t1_eq_abs (P : PhysicalParams) (ha : 0 < alphaEff P)
    (hg : 0 < P.gammaQF) : -|eEq P| = eEq P := by
  have he : eEq P ≤ 0 := by
    unfold eEq
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)) (sq_nonneg _)
  rw [abs_of_nonpos he, neg_neg]

private lemma t1_env_strict (P : PhysicalParams) (ha : 0 < alphaEff P)
    (hg : 0 < P.gammaQF) {C N : ℝ} (hc : 0 < C) (hn : 0 < N) :
    eEq P < t1_env P C N := by
  let b := 5 * alphaEff P / (6 * P.gammaQF)
  have hb : 0 < b := by dsimp [b]; positivity
  let u := (2 / 5 : ℝ) * P.gammaQF * (b / 2) ^ 2 * (b / 2)
  let v := t1_K P C N * ((b / 2) ^ 2) ^ ((2 : ℝ) / 3)
  have hk := t1_K_pos P hc hn
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hmin : 0 < min u v := lt_min hu hv
  have hbound : eEq P + min u v ≤ t1_env P C N := by
    apply le_csInf
    · exact ⟨energyEnvelopePhi P C N 0, 0, le_rfl, rfl⟩
    · rintro y ⟨x, hx, rfl⟩
      rw [t1_phi_decomp]
      by_cases h : Real.sqrt x ≤ b / 2
      · have hs : (b / 2) ^ 2 ≤ (Real.sqrt x - b) ^ 2 := by
          nlinarith [mul_nonneg (show 0 ≤ b / 2 - Real.sqrt x by linarith)
            (show 0 ≤ 3 * b / 2 - Real.sqrt x by linarith)]
        have hfac : u ≤ eBulk P x - eEq P := by
          rw [t1_bulk_factor P ha hg hx]
          change (2 / 5 : ℝ) * P.gammaQF * (b / 2) ^ 2 * (b / 2) ≤
            (2 / 5 : ℝ) * P.gammaQF * (Real.sqrt x - b) ^ 2 *
              (Real.sqrt x + b / 2)
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left hs (by positivity))
            (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (by positivity) (by positivity)
        have hnterm : 0 ≤ t1_K P C N * x ^ ((2 : ℝ) / 3) := by positivity
        linarith only [hfac, hnterm, min_le_left u v]
      · have hbase : (b / 2) ^ 2 ≤ x := by
          have hsq := pow_le_pow_left₀ (show 0 ≤ b / 2 by positivity) (le_of_not_ge h) 2
          rwa [Real.sq_sqrt hx] at hsq
        have hterm : v ≤ t1_K P C N * x ^ ((2 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (sq_nonneg _) hbase (by norm_num)) hk.le
        linarith only [hterm, min_le_right u v, t1_bulk_lower P ha hg hx]
  linarith

private lemma t1_kinetic_lower (P : PhysicalParams) {C : ℝ} (hc : 0 < C)
    (ψ : H1State3D) (hm : 0 < mass ψ) {J : ℝ} (hj : 0 < J)
    (hw : J ≤ C * Real.sqrt (mass ψ) * gradFullNormSq ψ ^ ((3 : ℝ) / 2)) :
    mass ψ * (t1_K P C (mass ψ) * (J / mass ψ) ^ ((2 : ℝ) / 3)) ≤ kinetic P ψ := by
  have hG := gradFullNormSq_nonneg ψ
  have hh := P.hhbar
  have hp := P.hmass
  have hsq := pow_le_pow_left₀ hj.le hw 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hm.le, t1_sq32 hG] at hsq
  have hpow :
      mass ψ * (C ^ (-(2 : ℝ) / 3) * mass ψ ^ (-(2 : ℝ) / 3) *
        (J / mass ψ) ^ ((2 : ℝ) / 3)) ≤ gradFullNormSq ψ := by
    let z := mass ψ * (C ^ (-(2 : ℝ) / 3) * mass ψ ^ (-(2 : ℝ) / 3) *
      (J / mass ψ) ^ ((2 : ℝ) / 3))
    have hcube : z ^ 3 ≤ gradFullNormSq ψ ^ 3 := by
      dsimp [z]
      rw [show -(2 : ℝ) / 3 = -(2 / 3 : ℝ) by ring,
        Real.rpow_neg hc.le, Real.rpow_neg hm.le,
        mul_pow, mul_pow, mul_pow, inv_pow, inv_pow,
        t1_cube23 hc.le, t1_cube23 hm.le,
        t1_cube23 (div_pos hj hm).le]
      field_simp
      <;> linarith only [hsq]
    by_contra! h
    exact (not_lt_of_ge hcube) (pow_lt_pow_left₀ h hG (by decide : (3 : ℕ) ≠ 0))
  rw [t1_kinetic]
  unfold t1_K
  exact (show mass ψ * (P.hbar ^ 2 / (2 * P.mass) * C ^ (-(2 : ℝ) / 3) *
      mass ψ ^ (-(2 : ℝ) / 3) * (J / mass ψ) ^ ((2 : ℝ) / 3)) =
      P.hbar ^ 2 / (2 * P.mass) *
        (mass ψ * (C ^ (-(2 : ℝ) / 3) * mass ψ ^ (-(2 : ℝ) / 3) *
          (J / mass ψ) ^ ((2 : ℝ) / 3))) by ring).trans_le
    (mul_le_mul_of_nonneg_left hpow (by positivity))

private lemma t1_lhy_lower (ψ : H1State3D) (hm : 0 < mass ψ)
    {J : ℝ} (hj : 0 < J) (hr : J ≤ rhoL2Sq ψ) :
    mass ψ * (J / mass ψ) ^ ((3 : ℝ) / 2) ≤ lhyIntegralFun ψ.psi := by
  have hcube := (pow_le_pow_left₀ hj.le hr 3).trans (holder_rho_sq_le ψ)
  apply t1_sq_le (lhyIntegral_nonneg ψ)
  rw [mul_pow, t1_sq32 (div_pos hj hm).le]
  field_simp
  <;> linarith only [hcube]

private lemma t1_state_lower (P : PhysicalParams) (ha : 0 < alphaEff P)
    (hg : 0 < P.gammaQF) {C : ℝ} (hc : 0 < C)
    (hw : ∀ ψ : H1State3D, t1_strength P ψ ≤
      C * Real.sqrt (mass ψ) * gradFullNormSq ψ ^ ((3 : ℝ) / 2))
    (ψ : H1State3D) (hm : 0 < mass ψ) :
    mass ψ * t1_env P C (mass ψ) ≤ energyFree P ψ := by
  rw [t1_free_energy]
  by_cases hi : 0 ≤ interactionEnergy P ψ
  · have henv := mul_nonpos_of_nonneg_of_nonpos hm.le (t1_env_nonpos P ha hg hc hm)
    linarith only [henv, hi, kinetic_nonneg P ψ, lhyEnergy_nonneg P ψ]
  · have hi' : interactionEnergy P ψ < 0 := lt_of_not_ge hi
    have hj : 0 < t1_strength P ψ := by
      unfold t1_strength
      exact div_pos (mul_pos (by norm_num) (neg_pos.mpr hi')) ha
    let x := t1_strength P ψ / mass ψ
    have hx : 0 < x := div_pos hj hm
    have hen := mul_le_mul_of_nonneg_left (t1_env_le P ha hg hc hm hx.le) hm.le
    have ht := t1_kinetic_lower P hc ψ hm hj (hw ψ)
    have hl := t1_lhy_lower ψ hm hj (t1_strength_le P ha ψ)
    have hi'' : interactionEnergy P ψ = -(alphaEff P / 2) * x * mass ψ := by
      dsimp [x]
      have h := t1_strength_eq P ha ψ
      rw [mul_assoc, div_mul_cancel₀ _ hm.ne']
      linarith
    have hl' := mul_le_mul_of_nonneg_left hl
      (show 0 ≤ (2 / 5 : ℝ) * P.gammaQF by positivity)
    apply hen.trans
    rw [t1_phi_decomp]
    unfold eBulk
    change mass ψ * (t1_K P C (mass ψ) * x ^ ((2 : ℝ) / 3) +
      (-(alphaEff P / 2) * x + (2 / 5) * P.gammaQF * x ^ ((3 : ℝ) / 2))) ≤
      kinetic P ψ + interactionEnergy P ψ + (2 / 5) * P.gammaQF * lhyIntegralFun ψ.psi
    change mass ψ * (t1_K P C (mass ψ) * x ^ ((2 : ℝ) / 3)) ≤ kinetic P ψ at ht
    change (2 / 5 : ℝ) * P.gammaQF * (mass ψ * x ^ ((3 : ℝ) / 2)) ≤ _ at hl'
    linarith only [ht, hl', hi'']

private lemma t1_mass_witness {N : ℝ} (hn : 0 < N) :
    ∃ ψ : H1State3D, mass ψ = N := by
  obtain ⟨ψ, hp, _⟩ := gaussTrial_exists_sigmaState hn
    (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 1 by norm_num)
  refine ⟨ψ.toH1State3D, ?_⟩
  change massFun ψ.psi = N
  rw [hp]
  exact massFun_gaussTrial hn (by norm_num) (by norm_num)

private lemma t1_ground_lower (P : PhysicalParams) (ha : 0 < alphaEff P)
    (hg : 0 < P.gammaQF) {C : ℝ} (hc : 0 < C)
    (hw : ∀ ψ : H1State3D, t1_strength P ψ ≤
      C * Real.sqrt (mass ψ) * gradFullNormSq ψ ^ ((3 : ℝ) / 2))
    {N : ℝ} (hn : 0 < N) :
    N * t1_env P C N ≤ groundEnergyFree P N := by
  obtain ⟨φ, hφ⟩ := t1_mass_witness hn
  apply le_csInf
  · exact ⟨energyFree P φ, φ, hφ, rfl⟩
  · rintro y ⟨ψ, hψ, rfl⟩
    rw [← hψ] at hn ⊢
    exact t1_state_lower P ha hg hc hw ψ hn

private lemma t1_ground_trial (P : PhysicalParams) (ha : 0 < alphaEff P)
    (hg : 0 < P.gammaQF) {C : ℝ} (hc : 0 < C)
    (hw : ∀ ψ : H1State3D, t1_strength P ψ ≤
      C * Real.sqrt (mass ψ) * gradFullNormSq ψ ^ ((3 : ℝ) / 2))
    {N : ℝ} (hn : 0 < N) (ψ : H1State3D) (hm : mass ψ = N) :
    groundEnergyFree P N ≤ energyFree P ψ := by
  have hb : BddBelow {e : ℝ | ∃ φ : H1State3D, mass φ = N ∧ e = energyFree P φ} := by
    refine ⟨N * t1_env P C N, ?_⟩
    rintro e ⟨φ, hφ, rfl⟩
    rw [← hφ] at hn ⊢
    exact t1_state_lower P ha hg hc hw φ hn
  exact csInf_le hb ⟨ψ, hm, rfl⟩

private lemma t1_gauss_upper (P : PhysicalParams) (ha : 0 < alphaEff P)
    (hg : 0 < P.gammaQF) {C : ℝ} (hc : 0 < C)
    (hw : ∀ ψ : H1State3D, t1_strength P ψ ≤
      C * Real.sqrt (mass ψ) * gradFullNormSq ψ ^ ((3 : ℝ) / 2))
    {N : ℝ} (hn : 0 < N) {R : ℝ} (hr : 0 < R) :
    groundEnergyFree P N ≤
      (P.hbar ^ 2 / (2 * P.mass)) * N / R ^ 2 +
      (P.hbar ^ 2 / (2 * P.mass)) * N / (2 * R ^ 2) +
      (P.g / 2 - P.Cdd / 6 * fDip 1) *
        (N ^ 2 / ((2 * Real.pi) ^ ((3 : ℝ) / 2) * R ^ 2 * R)) +
      P.gammaQF * ((2 : ℝ) / 5) ^ ((5 : ℝ) / 2) * Real.pi ^ (-(9 : ℝ) / 4) *
        N ^ ((5 : ℝ) / 2) * R ^ (-(3 : ℝ)) * R ^ (-(3 : ℝ) / 2) := by
  obtain ⟨ψ, hp, hgrad⟩ := gaussTrial_exists_sigmaState hn hr hr
  obtain ⟨hm, hkp, hkz, _, _, hrho, hl, hd⟩ :=
    gaussTrial_energy_evals P TrapParams.free rfl hn hr hr
  have hmass : mass ψ.toH1State3D = N := by
    change massFun ψ.psi = N
    rw [hp, hm]
  apply (t1_ground_trial P ha hg hc hw hn ψ.toH1State3D hmass).trans
  rw [t1_free_energy]
  change kineticPerpFun P ψ.grad + kineticZFun P ψ.grad +
    (P.g / 2 * rhoL2SqFun ψ.psi + dipolarEnergyFun P ψ.psi) +
    lhyEnergyFun P ψ.psi ≤ _
  rw [hp, hgrad, hkp, hkz, hl, hd, div_self hr.ne', hrho]
  exact le_of_eq (by ring)

private lemma t1_ground_nonpos (P : PhysicalParams) (ha : 0 < alphaEff P)
    (hg : 0 < P.gammaQF) {C : ℝ} (hc : 0 < C)
    (hw : ∀ ψ : H1State3D, t1_strength P ψ ≤
      C * Real.sqrt (mass ψ) * gradFullNormSq ψ ^ ((3 : ℝ) / 2))
    {N : ℝ} (hn : 0 < N) :
    groundEnergyFree P N ≤ 0 := by
  let a := (P.hbar ^ 2 / (2 * P.mass)) * N
  let b := (P.g / 2 - P.Cdd / 6 * fDip 1) * N ^ 2 /
    ((2 * Real.pi) ^ ((3 : ℝ) / 2))
  let c := P.gammaQF * ((2 : ℝ) / 5) ^ ((5 : ℝ) / 2) * Real.pi ^ (-(9 : ℝ) / 4) *
    N ^ ((5 : ℝ) / 2)
  let f := fun u : ℝ => a * u ^ 2 + a / 2 * u ^ 2 + b * u ^ 3 +
    c * u ^ 3 * u ^ ((3 : ℝ) / 2)
  have hf : ContinuousAt f 0 := by
    unfold f
    fun_prop (disch := norm_num)
  have hf0 : f 0 = 0 := by
    simp [f]
  have hlim : Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    simpa only [ContinuousWithinAt, hf0] using
      (hf.continuousWithinAt (s := Set.Ioi (0 : ℝ)))
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with u hu
  change 0 < u at hu
  have hu' : 0 < u⁻¹ := by positivity
  apply (t1_gauss_upper P ha hg hc hw hn hu').trans
  have h3 : (u⁻¹) ^ (-(3 : ℝ)) = u ^ 3 := by
    rw [Real.rpow_neg hu'.le, Real.inv_rpow hu.le, inv_inv]
    norm_num
  have h32 : (u⁻¹) ^ (-(3 : ℝ) / 2) = u ^ ((3 : ℝ) / 2) := by
    rw [show -(3 : ℝ) / 2 = -(3 / 2 : ℝ) by ring,
      Real.rpow_neg hu'.le, Real.inv_rpow hu.le, inv_inv]
  rw [h3, h32]
  dsimp [f, a, b, c]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_pow, inv_inv]
  exact le_of_eq (by ring)

private lemma t1_sixth_root {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 6)) ^ 6 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma t1_third_root {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma t1_sixth_powers {y : ℝ} (hy : 0 ≤ y) :
    (y ^ 6) ^ ((2 : ℝ) / 3) = y ^ 4 ∧
    (y ^ 6) ^ ((3 : ℝ) / 2) = y ^ 9 ∧
    Real.sqrt (y ^ 6) = y ^ 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast y 6, ← Real.rpow_mul hy]
    norm_num
  · rw [← Real.rpow_natCast y 6, ← Real.rpow_mul hy]
    norm_num
  · rw [show y ^ 6 = (y ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]

private lemma t1_K_cube (P : PhysicalParams) {C N : ℝ}
    (hc : 0 < C) (hn : 0 < N) :
    t1_K P C N ^ 3 * N ^ 2 * C ^ 2 = (P.hbar ^ 2 / P.mass) ^ 3 / 8 := by
  have hm := P.hmass
  unfold t1_K
  rw [show -(2 : ℝ) / 3 = -(2 / 3 : ℝ) by ring,
    Real.rpow_neg hc.le, Real.rpow_neg hn.le,
    mul_pow, mul_pow, inv_pow, inv_pow, t1_cube23 hc.le, t1_cube23 hn.le]
  field_simp
  <;> ring

private lemma t1_env_threshold (P : PhysicalParams) (ha : 0 < alphaEff P)
    (hg : 0 < P.gammaQF) {C N : ℝ} (hc : 0 < C) (hn : 0 < N) :
    (N ≤ t1_floor P C → t1_env P C N = 0) ∧
    (t1_floor P C < N → t1_env P C N < 0) := by
  let v := (alphaEff P / (2 * P.gammaQF)) ^ ((1 : ℝ) / 3)
  let L := (3 / 5 : ℝ) * P.gammaQF * v ^ 5
  let K := t1_K P C N
  let F := t1_floor P C
  have hv : 0 < v := by unfold v; positivity
  have hv3 : v ^ 3 = alphaEff P / (2 * P.gammaQF) :=
    t1_third_root (by positivity)
  have hav : alphaEff P = 2 * P.gammaQF * v ^ 3 := by
    rw [hv3]
    field_simp
  have hL : 0 < L := by unfold L; positivity
  have hK : 0 < K := t1_K_pos P hc hn
  have hF : 0 < F := t1_floor_pos P ha hg hc
  have hL3 : L ^ 3 * P.gammaQF ^ 2 = (27 / 4000 : ℝ) * alphaEff P ^ 5 := by
    rw [hav]
    unfold L
    ring
  have hbalance : K ^ 3 * N ^ 2 = L ^ 3 * F ^ 2 := by
    apply mul_right_cancel₀ (show C ^ 2 * P.gammaQF ^ 2 ≠ 0 by positivity)
    calc
      _ = (K ^ 3 * N ^ 2 * C ^ 2) * P.gammaQF ^ 2 := by ring
      _ = ((P.hbar ^ 2 / P.mass) ^ 3 / 8) * P.gammaQF ^ 2 := by
        rw [show K ^ 3 * N ^ 2 * C ^ 2 = _ from t1_K_cube P hc hn]
      _ = (27 / 4000 : ℝ) * (F ^ 2 * (alphaEff P ^ 5 * C ^ 2)) := by
        unfold F
        rw [t1_floor_sq P ha hc]
        ring
      _ = (L ^ 3 * P.gammaQF ^ 2) * (F ^ 2 * C ^ 2) := by
        rw [hL3]
        ring
      _ = _ := by ring
  have hiff : K < L ↔ F < N := by
    constructor
    · intro h
      by_contra! h'
      have h₁ := mul_lt_mul_of_pos_right
        (pow_lt_pow_left₀ h hK.le (by decide : (3 : ℕ) ≠ 0))
        (sq_pos_of_pos hn)
      have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le h' 2)
        (show 0 ≤ L ^ 3 by positivity)
      linarith only [hbalance, h₁, h₂]
    · intro h
      by_contra! h'
      have h₁ := mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ h hF.le (by decide : (2 : ℕ) ≠ 0))
        (show 0 < L ^ 3 by positivity)
      have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL.le h' 3)
        (sq_nonneg N)
      linarith only [hbalance, h₁, h₂]
  have hphi : ∀ y : ℝ, 0 ≤ y →
      energyEnvelopePhi P C N (y ^ 6) =
        y ^ 4 * (K - L + P.gammaQF / 5 * (y - v) ^ 2 *
          (2 * y ^ 3 + 4 * y ^ 2 * v + 6 * y * v ^ 2 + 3 * v ^ 3)) := by
    intro y hy
    rw [t1_phi_decomp]
    unfold eBulk
    rw [(t1_sixth_powers hy).1, (t1_sixth_powers hy).2.1, hav]
    unfold K L
    ring
  constructor
  · intro hN
    have hKL : L ≤ K := le_of_not_gt fun h => (not_lt_of_ge hN) (hiff.mp h)
    apply le_antisymm (t1_env_nonpos P ha hg hc hn)
    apply le_csInf
    · exact ⟨energyEnvelopePhi P C N 0, 0, le_rfl, rfl⟩
    · rintro z ⟨x, hx, rfl⟩
      let y := x ^ ((1 : ℝ) / 6)
      have hy : 0 ≤ y := by unfold y; positivity
      have hy6 : y ^ 6 = x := t1_sixth_root hx
      rw [← hy6, hphi y hy]
      have hdiff := sub_nonneg.mpr hKL
      positivity
  · intro hN
    have hKL := hiff.mpr hN
    apply lt_of_le_of_lt (t1_env_le P ha hg hc hn
      (show 0 ≤ v ^ 6 by positivity))
    rw [hphi v hv.le, sub_self]
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul, add_zero]
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hKL)

private lemma t1_env_quadratic (P : PhysicalParams) (ha : 0 < alphaEff P)
    (hg : 0 < P.gammaQF) {C : ℝ} (hc : 0 < C) :
    ∃ M : ℝ, 0 < M ∧ ∀ N : ℝ, 0 < N →
      let K := t1_K P C N
      let W := (rhoEq P) ^ ((2 : ℝ) / 3)
      eEq P + K * W - M * K ^ 2 ≤ t1_env P C N ∧
      t1_env P C N ≤ eEq P + K * W := by
  let b := 5 * alphaEff P / (6 * P.gammaQF)
  let v := b ^ ((1 : ℝ) / 3)
  let B := P.gammaQF * b / 5
  let D := 4 * v / 3
  let M := D ^ 2 / (4 * B)
  have hb : 0 < b := by unfold b; positivity
  have hv : 0 < v := by unfold v; positivity
  have hB : 0 < B := by unfold B; positivity
  have hD : 0 < D := by unfold D; positivity
  have hM : 0 < M := by unfold M; positivity
  have hM' : 4 * B * M = D ^ 2 := by
    unfold M
    field_simp
  have hv3 : v ^ 3 = b := t1_third_root hb.le
  have hv6 : v ^ 6 = rhoEq P := by
    change v ^ 6 = b ^ 2
    rw [← hv3]
    ring
  have hv4 : (rhoEq P) ^ ((2 : ℝ) / 3) = v ^ 4 := by
    rw [← hv6, (t1_sixth_powers hv.le).1]
  have hbulk : ∀ y : ℝ, 0 ≤ y →
      eBulk P (y ^ 6) - eEq P =
        (2 / 5) * P.gammaQF * (y ^ 3 - b) ^ 2 * (y ^ 3 + b / 2) := by
    intro y hy
    rw [t1_bulk_factor P ha hg (show 0 ≤ y ^ 6 by positivity),
      (t1_sixth_powers hy).2.2]
  refine ⟨M, hM, ?_⟩
  intro N hn K W
  have hK : 0 < K := t1_K_pos P hc hn
  have hW : W = v ^ 4 := hv4
  rw [hW]
  constructor
  · apply le_csInf
    · exact ⟨energyEnvelopePhi P C N 0, 0, le_rfl, rfl⟩
    · rintro z ⟨x, hx, rfl⟩
      let y := x ^ ((1 : ℝ) / 6)
      have hy : 0 ≤ y := by unfold y; positivity
      have hy6 : y ^ 6 = x := t1_sixth_root hx
      rw [← hy6, t1_phi_decomp, (t1_sixth_powers hy).1]
      change eEq P + K * v ^ 4 - M * K ^ 2 ≤ K * y ^ 4 + eBulk P (y ^ 6)
      have htangent : D * (y ^ 3 - b) ≤ y ^ 4 - v ^ 4 := by
        have he : y ^ 4 - v ^ 4 - D * (y ^ 3 - b) =
            (y - v) ^ 2 * (y ^ 2 + (2 / 3) * v * y + (1 / 3) * v ^ 2) := by
          unfold D
          rw [← hv3]
          ring
        apply sub_nonneg.mp
        rw [he]
        positivity
      have hbulk' : B * (y ^ 3 - b) ^ 2 ≤ eBulk P (y ^ 6) - eEq P := by
        rw [hbulk y hy]
        unfold B
        have hp : 0 ≤ P.gammaQF * (y ^ 3 - b) ^ 2 * y ^ 3 := by positivity
        linarith only [hp]
      have hquad : -(M * K ^ 2) ≤
          B * (y ^ 3 - b) ^ 2 + K * (D * (y ^ 3 - b)) := by
        apply le_of_mul_le_mul_left _ (show 0 < 4 * B by positivity)
        have he : 4 * B * M * K ^ 2 = D ^ 2 * K ^ 2 := by rw [hM']
        linarith only [he, sq_nonneg (2 * B * (y ^ 3 - b) + K * D)]
      have ht := mul_le_mul_of_nonneg_left htangent hK.le
      linarith only [ht, hbulk', hquad]
  · have he : eBulk P (v ^ 6) = eEq P := by
      have h := hbulk v hv.le
      rw [hv3, sub_self] at h
      simpa using sub_eq_zero.mp (show eBulk P (v ^ 6) - eEq P = 0 by simpa using h)
    apply (t1_env_le P ha hg hc hn (show 0 ≤ v ^ 6 by positivity)).trans
    rw [t1_phi_decomp, (t1_sixth_powers hv.le).1, he]
    change K * v ^ 4 + eEq P ≤ eEq P + K * v ^ 4
    exact le_of_eq (add_comm _ _)

private lemma t1_env_expansion (P : PhysicalParams) (ha : 0 < alphaEff P)
    (hg : 0 < P.gammaQF) {C : ℝ} (hc : 0 < C) :
    (fun N : ℝ => N * t1_env P C N -
      (-N * |eEq P| + (P.hbar ^ 2 / (2 * P.mass)) * C ^ (-(2 : ℝ) / 3) *
        (rhoEq P) ^ ((2 : ℝ) / 3) * N ^ ((1 : ℝ) / 3)))
      =O[atTop] (fun N : ℝ => N ^ (-(1 : ℝ) / 3)) := by
  obtain ⟨M, hM, hbound⟩ := t1_env_quadratic P ha hg hc
  let A := (P.hbar ^ 2 / (2 * P.mass)) * C ^ (-(2 : ℝ) / 3)
  let W := (rhoEq P) ^ ((2 : ℝ) / 3)
  refine Asymptotics.IsBigO.of_bound (M * A ^ 2) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hn
  let K := t1_K P C N
  have h := hbound N hn
  change eEq P + K * W - M * K ^ 2 ≤ t1_env P C N ∧
    t1_env P C N ≤ eEq P + K * W at h
  have hNK : N * K = A * N ^ ((1 : ℝ) / 3) := by
    change N * (A * N ^ (-(2 : ℝ) / 3)) = _
    rw [show (1 : ℝ) / 3 = 1 + -(2 : ℝ) / 3 by norm_num,
      Real.rpow_add hn, Real.rpow_one]
    ring
  have hNK2 : N * K ^ 2 = A ^ 2 * N ^ (-(1 : ℝ) / 3) := by
    change N * (A * N ^ (-(2 : ℝ) / 3)) ^ 2 = _
    rw [mul_pow, sq (N ^ (-(2 : ℝ) / 3)), ← Real.rpow_add hn]
    conv_rhs =>
      rw [show -(1 : ℝ) / 3 = 1 + (-(2 : ℝ) / 3 + -(2 : ℝ) / 3) by norm_num,
        Real.rpow_add hn, Real.rpow_one]
    ring
  have hmain : -N * |eEq P| + A * W * N ^ ((1 : ℝ) / 3) =
      N * (eEq P + K * W) := by
    rw [neg_mul, ← mul_neg, t1_eq_abs P ha hg]
    linarith only [congrArg (fun z : ℝ => z * W) hNK]
  have hrem : N * (M * K ^ 2) = M * A ^ 2 * N ^ (-(1 : ℝ) / 3) := by
    linarith only [congrArg (fun z : ℝ => M * z) hNK2]
  change ‖N * t1_env P C N -
      (-N * |eEq P| + A * W * N ^ ((1 : ℝ) / 3))‖ ≤
    M * A ^ 2 * ‖N ^ (-(1 : ℝ) / 3)‖
  rw [hmain, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (show 0 < N ^ (-(1 : ℝ) / 3) by positivity),
    abs_of_nonpos (sub_nonpos.mpr (mul_le_mul_of_nonneg_left h.2 hn.le))]
  linarith only [hrem, mul_le_mul_of_nonneg_left h.1 hn.le]

private noncomputable def t1_diag_moment (d : Fin 3 → ℝ) (ψ : H1State3D) : ℝ :=
  (∫ k : Vec3, kHatZSq (t1_diag d k) * ‖rhoHat ψ k‖ ^ 2) / (2 * Real.pi) ^ 3

private lemma t1_diag_inner (d : Fin 3 → ℝ) (k x : Vec3) :
    inner ℝ (t1_diag d k) x = inner ℝ k (t1_diag d x) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [t1_diag_apply, t1_diag_apply]
  simp only [Real.inner_apply]
  ring

private lemma t1_diag_fourier (d : Fin 3 → ℝ) (hd : ∀ i, 0 < d i)
    {ψ φ : H1State3D}
    (hφ : φ.psi = fun x => ψ.psi (t1_diag d x)) (k : Vec3) :
    rhoHat φ (t1_diag d k) = (∏ i, d i)⁻¹ • rhoHat ψ k := by
  unfold rhoHat rhoHatFun fourier3
  rw [hφ]
  simp only [t1_diag_inner]
  exact t1_diag_int d hd (fun x : Vec3 =>
    Complex.exp (-Complex.I * ((inner ℝ k x : ℝ) : ℂ)) * (rhoFun ψ.psi x : ℂ))

private lemma t1_moment_rescale (d : Fin 3 → ℝ) (hd : ∀ i, 0 < d i)
    {ψ φ : H1State3D}
    (hφ : φ.psi = fun x => ψ.psi (t1_diag d x)) :
    t1_moment φ = (∏ i, d i)⁻¹ * t1_diag_moment d ψ := by
  let V := (∏ i, d i)⁻¹
  have hv : 0 < V := inv_pos.mpr (t1_diag_prod_pos hd)
  have he :
      (fun k : Vec3 => kHatZSq (t1_diag d k) * ‖rhoHat φ (t1_diag d k)‖ ^ 2) =
      (fun k : Vec3 => V ^ 2 * (kHatZSq (t1_diag d k) * ‖rhoHat ψ k‖ ^ 2)) := by
    funext k
    have hf : rhoHat φ (t1_diag d k) = V • rhoHat ψ k :=
      t1_diag_fourier d hd hφ k
    rw [hf, norm_smul, Real.norm_eq_abs, abs_of_pos hv]
    ring
  have h := t1_diag_int d hd (fun k => kHatZSq k * ‖rhoHat φ k‖ ^ 2)
  change (∫ k : Vec3, kHatZSq (t1_diag d k) * ‖rhoHat φ (t1_diag d k)‖ ^ 2) =
    V • (∫ k : Vec3, kHatZSq k * ‖rhoHat φ k‖ ^ 2) at h
  rw [he, integral_const_mul, smul_eq_mul] at h
  change t1_moment φ = V * t1_diag_moment d ψ
  apply mul_left_cancel₀ hv.ne'
  unfold t1_moment t1_diag_moment
  rw [← mul_div_assoc, ← h]
  ring

private def t1_radial (ψ : H1State3D) : Prop :=
  ∀ x y : Vec3, rSq x = rSq y → rho ψ x = rho ψ y

private lemma t1_rsq_inner (x : Vec3) : rSq x = inner ℝ x x := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Real.inner_apply, rSq, sq]

private lemma t1_rsq_norm (x : Vec3) : rSq x = ‖x‖ ^ 2 := by
  rw [t1_rsq_inner, real_inner_self_eq_norm_sq]

private lemma t1_reflection (u y : Vec3) (he : rSq u = rSq y) :
    ∃ L : Vec3 →ₗ[ℝ] Vec3, L u = y ∧
      (∀ x, L (L x) = x) ∧
      ∀ x z, inner ℝ (L x) (L z) = inner ℝ x z := by
  by_cases huy : u = y
  · exact ⟨LinearMap.id, huy, fun _ => rfl, fun _ _ => rfl⟩
  let v := u - y
  have hv : v ≠ 0 := sub_ne_zero.mpr huy
  have hvv : inner ℝ v v ≠ 0 := by
    rw [← t1_rsq_inner]
    exact (rSq_pos_of_ne_zero hv).ne'
  have hden : 2 * inner ℝ v u = inner ℝ v v := by
    rw [t1_rsq_inner, t1_rsq_inner] at he
    dsimp [v]
    simp only [inner_sub_left, inner_sub_right, real_inner_comm y u]
    linarith only [he]
  let c : Vec3 →ₗ[ℝ] ℝ :=
    (2 / inner ℝ v v) • (innerSL ℝ v).toLinearMap
  have hc (x : Vec3) : c x = 2 / inner ℝ v v * inner ℝ v x := rfl
  have hcu : c u = 1 := by
    rw [hc, div_mul_eq_mul_div, hden, div_self hvv]
  have hcv : c v = 2 := by
    rw [hc, div_mul_cancel₀ _ hvv]
  let L : Vec3 →ₗ[ℝ] Vec3 := LinearMap.id - c.smulRight v
  have hL (x : Vec3) : L x = x - c x • v := rfl
  have hLL (x : Vec3) : L (L x) = x := by
    have hcx : c (L x) = -c x := by
      rw [hL, map_sub, map_smul, smul_eq_mul, hcv]
      ring
    rw [hL (L x), hcx, hL, neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hsym (x z : Vec3) : inner ℝ (L x) z = inner ℝ x (L z) := by
    rw [hL, hL, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right,
      real_inner_comm v x, hc, hc]
    simp only [conj_trivial]
    ring
  refine ⟨L, ?_, hLL, ?_⟩
  · rw [hL, hcu, one_smul]
    exact sub_sub_cancel _ _
  · intro x z
    rw [hsym, hLL]

private lemma t1_involution_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : Vec3 →ₗ[ℝ] Vec3)
    (hL : ∀ x, L (L x) = x) (f : Vec3 → E) :
    (∫ x : Vec3, f (L x)) = ∫ x : Vec3, f x := by
  have hid : L.comp L = LinearMap.id := LinearMap.ext hL
  have hd : LinearMap.det L * LinearMap.det L = 1 := by
    rw [← LinearMap.det_comp, hid, LinearMap.det_id]
  have hd' : LinearMap.det L ≠ 0 := by
    intro h
    rw [h, zero_mul] at hd
    norm_num at hd
  have habs : |LinearMap.det L| = 1 := by
    apply t1_sq_eq (abs_nonneg _) zero_le_one
    rw [sq_abs, sq, hd, one_pow]
  rw [integral_comp_linearMap_vec3 L hd' f, habs, inv_one, one_smul]

private lemma t1_rotated_fourier (ψ : H1State3D) (hψ : t1_radial ψ)
    (L : Vec3 →ₗ[ℝ] Vec3) (hL : ∀ x, L (L x) = x)
    (hi : ∀ x y, inner ℝ (L x) (L y) = inner ℝ x y) (k : Vec3) :
    rhoHat ψ (L k) = rhoHat ψ k := by
  have hr (x : Vec3) : rho ψ (L x) = rho ψ x := by
    apply hψ
    rw [t1_rsq_inner, t1_rsq_inner, hi]
  change (∫ x : Vec3, Complex.exp (-Complex.I * ((inner ℝ (L k) x : ℝ) : ℂ)) *
      (rho ψ x : ℂ)) =
    ∫ x : Vec3, Complex.exp (-Complex.I * ((inner ℝ k x : ℝ) : ℂ)) *
      (rho ψ x : ℂ)
  rw [← t1_involution_integral L hL (fun x : Vec3 =>
    Complex.exp (-Complex.I * ((inner ℝ (L k) x : ℝ) : ℂ)) * (rho ψ x : ℂ))]
  simp only [hi, hr]

private noncomputable def t1_kernel (a z : ℝ) (x y : Vec3) : ℝ :=
  min (max (z ^ 2 * (inner ℝ x y) ^ 2 /
    (a ^ 2 * rSq x * rSq y + (z ^ 2 - a ^ 2) * (inner ℝ x y) ^ 2)) 0) 1

private lemma t1_kernel_symm (a z : ℝ) (x y : Vec3) :
    t1_kernel a z x y = t1_kernel a z y x := by
  unfold t1_kernel
  rw [real_inner_comm x y,
    show a ^ 2 * rSq x * rSq y = a ^ 2 * rSq y * rSq x by ring]

private lemma t1_kernel_measurable (a z : ℝ) :
    Measurable (fun p : Vec3 × Vec3 => t1_kernel a z p.1 p.2) := by
  have hi : Continuous (fun p : Vec3 × Vec3 => inner ℝ p.1 p.2) := by
    fun_prop
  have hr : Continuous rSq := by
    unfold rSq
    fun_prop
  have hn : Continuous (fun p : Vec3 × Vec3 =>
      z ^ 2 * (inner ℝ p.1 p.2) ^ 2) :=
    continuous_const.mul (hi.pow 2)
  have hd : Continuous (fun p : Vec3 × Vec3 =>
      a ^ 2 * rSq p.1 * rSq p.2 +
        (z ^ 2 - a ^ 2) * (inner ℝ p.1 p.2) ^ 2) :=
    ((continuous_const.mul (hr.comp continuous_fst)).mul
      (hr.comp continuous_snd)).add (continuous_const.mul (hi.pow 2))
  exact ((hn.measurable.div hd.measurable).max measurable_const).min measurable_const

private lemma t1_kernel_rotation (a z : ℝ) (y : Vec3) (hy : y ≠ 0) :
    ∃ L : Vec3 →ₗ[ℝ] Vec3, (∀ x, L (L x) = x) ∧
      (∀ x w, inner ℝ (L x) (L w) = inner ℝ x w) ∧
      ∀ x, t1_kernel a z (L x) y = kHatZSq (t1_diag ![a, a, z] x) := by
  let u : Vec3 := WithLp.toLp 2 ![0, 0, ‖y‖]
  have hu : rSq u = rSq y := by
    change (0 : ℝ) ^ 2 + 0 ^ 2 + ‖y‖ ^ 2 = rSq y
    rw [t1_rsq_norm y]
    ring
  obtain ⟨L, hLu, hL, hi⟩ := t1_reflection u y hu
  refine ⟨L, hL, hi, ?_⟩
  intro x
  have hxy : inner ℝ (L x) y = ‖y‖ * x 2 := by
    calc
      _ = inner ℝ (L x) (L u) := by rw [hLu]
      _ = inner ℝ x u := hi x u
      _ = _ := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [u, Real.inner_apply]
        <;> ring
  have hr : rSq (L x) = rSq x := by
    rw [t1_rsq_inner, t1_rsq_inner, hi]
  let d : Fin 3 → ℝ := ![a, a, z]
  have hd : a ^ 2 * rSq x * rSq y +
      (z ^ 2 - a ^ 2) * (‖y‖ * x 2) ^ 2 =
      rSq (t1_diag d x) * ‖y‖ ^ 2 := by
    rw [t1_rsq_norm y]
    change a ^ 2 * ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) * ‖y‖ ^ 2 +
        (z ^ 2 - a ^ 2) * (‖y‖ * x 2) ^ 2 =
      ((a * x 0) ^ 2 + (a * x 1) ^ 2 + (z * x 2) ^ 2) * ‖y‖ ^ 2
    ring
  have hn : z ^ 2 * (‖y‖ * x 2) ^ 2 =
      (t1_diag d x 2) ^ 2 * ‖y‖ ^ 2 := by
    change z ^ 2 * (‖y‖ * x 2) ^ 2 = (z * x 2) ^ 2 * ‖y‖ ^ 2
    ring
  have hk (k : Vec3) : (k 2) ^ 2 / rSq k = kHatZSq k := by
    unfold kHatZSq
    split
    · rename_i h
      rw [h, div_zero]
    · rfl
  have hy2 : ‖y‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hy)).ne'
  unfold t1_kernel
  rw [hxy, hr, hd, hn, mul_div_mul_right _ _ hy2, hk,
    max_eq_left (kHatZSq_nonneg _), min_eq_left (kHatZSq_le_one _)]

private lemma t1_angular_integral (a z : ℝ) (ψ φ : H1State3D)
    (hψ : t1_radial ψ) :
    (∫ y : Vec3, ∫ x : Vec3, t1_kernel a z x y *
      (‖rhoHat ψ x‖ ^ 2 * ‖rhoHat φ y‖ ^ 2)) =
    (∫ x : Vec3, kHatZSq (t1_diag ![a, a, z] x) * ‖rhoHat ψ x‖ ^ 2) *
      (∫ y : Vec3, ‖rhoHat φ y‖ ^ 2) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_kHatPerpSq_mul_kHatZSq_pos] with y hy
  have hy' : y ≠ 0 := by
    intro he
    rw [he] at hy
    simp [kHatZSq, rSq] at hy
  obtain ⟨L, hL, hi, hk⟩ := t1_kernel_rotation a z y hy'
  rw [← integral_mul_const,
    ← t1_involution_integral L hL (fun x : Vec3 =>
      t1_kernel a z x y * (‖rhoHat ψ x‖ ^ 2 * ‖rhoHat φ y‖ ^ 2))]
  apply integral_congr_ae
  filter_upwards with x
  rw [hk, t1_rotated_fourier ψ hψ L hL hi]
  ring

private lemma t1_radial_exchange (a z : ℝ) (ha : 0 < a) (hz : 0 < z)
    (ψ φ : H1State3D) (hψ : t1_radial ψ) (hφ : t1_radial φ) :
    t1_diag_moment ![a, a, z] ψ * rhoL2Sq φ =
      t1_diag_moment ![a, a, z] φ * rhoL2Sq ψ := by
  let F := fun x y : Vec3 => t1_kernel a z x y *
    (‖rhoHat ψ x‖ ^ 2 * ‖rhoHat φ y‖ ^ 2)
  have hp : Integrable (fun p : Vec3 × Vec3 =>
      ‖rhoHat ψ p.1‖ ^ 2 * ‖rhoHat φ p.2‖ ^ 2)
      ((volume : Measure Vec3).prod volume) :=
    (plancherel3_rho ψ).1.mul_prod (plancherel3_rho φ).1
  have hI : Integrable (Function.uncurry F)
      ((volume : Measure Vec3).prod volume) := by
    apply hp.mono' ((t1_kernel_measurable a z).aestronglyMeasurable.mul
      hp.aestronglyMeasurable)
    filter_upwards with p
    have hk : 0 ≤ t1_kernel a z p.1 p.2 := by
      unfold t1_kernel
      exact le_min (le_max_right _ _) zero_le_one
    have hk' : t1_kernel a z p.1 p.2 ≤ 1 := min_le_right _ _
    change ‖t1_kernel a z p.1 p.2 *
        (‖rhoHat ψ p.1‖ ^ 2 * ‖rhoHat φ p.2‖ ^ 2)‖ ≤
      ‖rhoHat ψ p.1‖ ^ 2 * ‖rhoHat φ p.2‖ ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity) hk'
  have he :
      (∫ x : Vec3, kHatZSq (t1_diag ![a, a, z] x) * ‖rhoHat ψ x‖ ^ 2) *
        (∫ y : Vec3, ‖rhoHat φ y‖ ^ 2) =
      (∫ y : Vec3, kHatZSq (t1_diag ![a, a, z] y) * ‖rhoHat φ y‖ ^ 2) *
        (∫ x : Vec3, ‖rhoHat ψ x‖ ^ 2) := by
    rw [← t1_angular_integral a z ψ φ hψ, ← t1_angular_integral a z φ ψ hφ]
    refine (integral_integral_swap (f := F) hI).symm.trans ?_
    apply integral_congr_ae
    filter_upwards with x
    apply integral_congr_ae
    filter_upwards with y
    dsimp only [F]
    rw [t1_kernel_symm a z x y, mul_comm (‖rhoHat ψ x‖ ^ 2)]
  unfold t1_diag_moment
  rw [← (plancherel3_rho φ).2, ← (plancherel3_rho ψ).2,
    div_mul_div_comm, div_mul_div_comm, he]

private lemma t1_shape_bound {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    (1 - fDip q) / 3 ≤ 2 * (q ^ 2 * (1 + Real.log q⁻¹)) := by
  let f := fun u : ℝ => q ^ 2 * u ^ 2 / (1 + (q ^ 2 - 1) * u ^ 2)
  let g := fun u : ℝ => q ^ 2 / (1 + q ^ 2 - u)
  let H := fun u : ℝ => -(q ^ 2) * Real.log (1 + q ^ 2 - u)
  have hq2 : 0 < q ^ 2 := sq_pos_of_pos hq
  have hq2' : q ^ 2 ≤ 1 := pow_le_one₀ hq.le hq1
  have hden : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < 1 + (q ^ 2 - 1) * u ^ 2 := by
    intro u hu
    have hu2 : u ^ 2 ≤ 1 := pow_le_one₀ hu.1 hu.2
    have h := mul_nonneg (sub_nonneg.mpr hq2') (sub_nonneg.mpr hu2)
    linarith
  have hden' : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < 1 + q ^ 2 - u := by
    intro u hu
    linarith [hu.2]
  have hf : ContinuousOn f (Set.Icc 0 1) := by
    intro u hu
    have hn := (hden u hu).ne'
    unfold f
    fun_prop
  have hg : ContinuousOn g (Set.Icc 0 1) := by
    intro u hu
    have hn := (hden' u hu).ne'
    unfold g
    fun_prop
  have hfg : ∀ u ∈ Set.Icc (0 : ℝ) 1, f u ≤ g u := by
    intro u hu
    unfold f g
    apply (div_le_div_iff₀ (hden u hu) (hden' u hu)).2
    have hfac : 0 ≤ q ^ 2 * (1 - u) * (1 + u - u ^ 2) := by
      have hu2 : u ^ 2 ≤ 1 := pow_le_one₀ hu.1 hu.2
      have hp : 0 ≤ 1 + u - u ^ 2 := by linarith [hu.1]
      exact mul_nonneg (mul_nonneg hq2.le (sub_nonneg.mpr hu.2)) hp
    linarith only [hfac]
  have hfi : IntervalIntegrable f volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact hf
  have hgi : IntervalIntegrable g volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact hg
  have hder : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt H (g u) u := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    intro u hu
    have hd := (((hasDerivAt_const u (1 + q ^ 2)).sub
      (hasDerivAt_id' u)).log (hden' u hu).ne').const_mul (-(q ^ 2))
    unfold H g
    convert hd using 1 <;> ring <;> rfl
  have hint : (∫ u in (0 : ℝ)..1, g u) = H 1 - H 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hder hgi
  have hmono : (∫ u in (0 : ℝ)..1, f u) ≤ ∫ u in (0 : ℝ)..1, g u :=
    intervalIntegral.integral_mono_on (by norm_num) hfi hgi hfg
  rw [hint] at hmono
  have hlog : Real.log (1 + q ^ 2) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 + q ^ 2 by positivity)
    linarith
  have hH : H 1 - H 0 =
      q ^ 2 * (Real.log (1 + q ^ 2) + 2 * Real.log q⁻¹) := by
    unfold H
    rw [show 1 + q ^ 2 - 1 = q ^ 2 by ring, sub_zero,
      Real.log_pow, Real.log_inv]
    norm_num
    <;> ring
  rw [hH] at hmono
  change (1 - (1 - 3 * (∫ u in (0 : ℝ)..1, f u))) / 3 ≤ _
  have hm := mul_le_mul_of_nonneg_left hlog hq2.le
  linarith only [hmono, hm, hq2]

private lemma t1_radial_gaussian :
    ∃ ψ : H1State3D, t1_radial ψ ∧ 0 < rhoL2Sq ψ ∧
      ∀ a z : ℝ, 0 < a → 0 < z →
        t1_diag_moment ![a, a, z] ψ =
          ((1 - fDip (z / a)) / 3) * rhoL2Sq ψ := by
  have h1 : (0 : ℝ) < 1 := by norm_num
  obtain ⟨σ, hσ, _⟩ := gaussTrial_exists_sigmaState h1 h1 h1
  let ψ := σ.toH1State3D
  have hp : ψ.psi = gaussTrialFun 1 1 1 := hσ
  have hm : mass ψ = 1 := by
    change massFun ψ.psi = 1
    rw [hp]
    exact massFun_gaussTrial h1 h1 h1
  have hr : t1_radial ψ := by
    intro x y hxy
    have he :
        rPerpSq x / (2 * (1 : ℝ) ^ 2) + (x 2) ^ 2 / (2 * (1 : ℝ) ^ 2) =
        rPerpSq y / (2 * (1 : ℝ) ^ 2) + (y 2) ^ 2 / (2 * (1 : ℝ) ^ 2) := by
      rw [rSq_eq_rPerpSq_add, rSq_eq_rPerpSq_add] at hxy
      linarith
    unfold rho rhoFun
    rw [hp]
    unfold gaussTrialFun
    rw [he]
  refine ⟨ψ, hr, rhoL2Sq_pos_of_mass_pos (by rw [hm]; exact h1), ?_⟩
  intro a z ha hz
  let d : Fin 3 → ℝ := ![a, a, z]
  let V := (a * a * z)⁻¹
  have hv : 0 < V := by unfold V; positivity
  have hd : ∀ i, 0 < d i := by
    intro i
    fin_cases i
    · exact ha
    · exact ha
    · exact hz
  have hvol : (∏ i, d i)⁻¹ = V := by
    rw [Fin.prod_univ_three]
    rfl
  obtain ⟨φ, hφ, _, hrφ, _⟩ := t1_diag_state ψ d hd 1
  simp only [Complex.ofReal_one, one_mul] at hφ
  simp only [one_pow, one_mul, hvol] at hrφ
  have hcoef :
      Real.sqrt V * Real.pi ^ (-(3 : ℝ) / 4) * (a⁻¹)⁻¹ *
        (Real.sqrt z⁻¹)⁻¹ =
      Real.sqrt 1 * Real.pi ^ (-(3 : ℝ) / 4) * (1 : ℝ)⁻¹ *
        (Real.sqrt 1)⁻¹ := by
    apply t1_sq_eq (by positivity) (by positivity)
    simp only [mul_pow, inv_inv, inv_pow, Real.sq_sqrt hv.le,
      Real.sq_sqrt (show 0 ≤ z⁻¹ by positivity), Real.sqrt_one, one_pow,
      inv_one, one_mul, mul_one]
    unfold V
    field_simp
    <;> ring
  have hgauss : φ.psi = gaussTrialFun V a⁻¹ z⁻¹ := by
    funext x
    have he :
        rPerpSq (t1_diag d x) / (2 * (1 : ℝ) ^ 2) +
          (t1_diag d x 2) ^ 2 / (2 * (1 : ℝ) ^ 2) =
        rPerpSq x / (2 * (a⁻¹) ^ 2) + (x 2) ^ 2 / (2 * (z⁻¹) ^ 2) := by
      unfold rPerpSq
      simp only [t1_diag_apply]
      change ((a * x 0) ^ 2 + (a * x 1) ^ 2) / (2 * (1 : ℝ) ^ 2) +
        (z * x 2) ^ 2 / (2 * (1 : ℝ) ^ 2) = _
      field_simp
      <;> ring
    rw [hφ, hp]
    change gaussTrialFun 1 1 1 (t1_diag d x) = gaussTrialFun V a⁻¹ z⁻¹ x
    unfold gaussTrialFun
    rw [he, hcoef]
  let P : PhysicalParams :=
    ⟨1, 1, 0, 6, 0, h1, h1, by norm_num, le_rfl⟩
  have hdip : dipolarEnergyFun P φ.psi =
      -(6 / 6 : ℝ) * rhoL2Sq φ * fDip (z / a) := by
    have hratio : a⁻¹ / z⁻¹ = z / a := by field_simp
    change dipolarEnergyFun P φ.psi =
      -(P.Cdd / 6) * rhoL2SqFun φ.psi * fDip (z / a)
    rw [hgauss, ← hratio]
    exact (gaussTrial_energy_evals P TrapParams.free rfl hv
      (show 0 < a⁻¹ by positivity) (show 0 < z⁻¹ by positivity)).2.2.2.2.2.2.2
  have hi := t1_interaction P φ
  change (0 : ℝ) / 2 * rhoL2Sq φ + dipolarEnergyFun P φ.psi =
    -((6 / 3 - 0) / 2) * rhoL2Sq φ + 6 / 2 * t1_moment φ at hi
  rw [hdip, hrφ, t1_moment_rescale d hd hφ, hvol] at hi
  change t1_diag_moment d ψ = _
  apply mul_left_cancel₀ hv.ne'
  linarith only [hi]

private lemma t1_radial_moment_bound (ψ : H1State3D) (hψ : t1_radial ψ)
    {a z : ℝ} (hz : 0 < z) (hza : z ≤ a) :
    t1_diag_moment ![a, a, z] ψ ≤
      2 * rhoL2Sq ψ * ((z / a) ^ 2 * (1 + Real.log (a / z))) := by
  have ha := hz.trans_le hza
  obtain ⟨φ, hφ, hp, he⟩ := t1_radial_gaussian
  have h := t1_radial_exchange a z ha hz ψ φ hψ hφ
  rw [he a z ha hz] at h
  have heq : t1_diag_moment ![a, a, z] ψ =
      ((1 - fDip (z / a)) / 3) * rhoL2Sq ψ := by
    apply mul_right_cancel₀ hp.ne'
    rw [h]
    ring
  have hq := div_pos hz ha
  have hq1 : z / a ≤ 1 := (div_le_iff₀ ha).2 (by simpa using hza)
  have hb := t1_shape_bound hq hq1
  rw [inv_div] at hb
  rw [heq]
  exact (mul_le_mul_of_nonneg_right hb (rhoL2Sq_nonneg ψ)).trans_eq (by ring)

private lemma t1_uniform_dilation (ψ : H1State3D) {t : ℝ} (ht : 0 < t) :
    ∃ φ : H1State3D,
      φ.psi = (fun x : Vec3 => ψ.psi (t • x)) ∧
      mass φ = (t ^ 3)⁻¹ * mass ψ ∧
      rhoL2Sq φ = (t ^ 3)⁻¹ * rhoL2Sq ψ ∧
      gradFullNormSq φ = t ^ 2 * ((t ^ 3)⁻¹ * gradFullNormSq ψ) ∧
      lhyIntegralFun φ.psi = (t ^ 3)⁻¹ * lhyIntegralFun ψ.psi := by
  let d := fun _ : Fin 3 => t
  have hd : ∀ i, 0 < d i := fun _ => ht
  have hd' (x : Vec3) : t1_diag d x = t • x := by
    ext i
    rfl
  have hprod : (∏ i, d i) = t ^ 3 := by
    rw [Fin.prod_univ_three]
    change t * t * t = t ^ 3
    ring
  obtain ⟨φ, hφ, hm, hr, hg⟩ := t1_diag_state ψ d hd 1
  simp only [Complex.ofReal_one, one_mul] at hφ
  simp only [hprod, one_pow, one_mul] at hm hr hg
  refine ⟨φ, ?_, hm, hr, ?_, ?_⟩
  · rw [hφ]
    funext x
    rw [hd']
  · unfold gradFullNormSq
    rw [hg 0, hg 1, hg 2]
    dsimp [d]
    ring
  · unfold lhyIntegralFun
    rw [hφ]
    have h := t1_diag_int d hd (fun x => rhoFun ψ.psi x ^ ((5 : ℝ) / 2))
    rw [hprod, smul_eq_mul] at h
    exact h

private lemma t1_radial_dilation {ψ φ : H1State3D} {t : ℝ}
    (hψ : t1_radial ψ) (hφ : φ.psi = fun x : Vec3 => ψ.psi (t • x)) :
    t1_radial φ := by
  intro x y hxy
  have he (u : Vec3) : rSq (t • u) = t ^ 2 * rSq u := by
    change (t * u 0) ^ 2 + (t * u 1) ^ 2 + (t * u 2) ^ 2 = _
    unfold rSq
    ring
  unfold rho
  rw [hφ]
  apply hψ
  rw [he, he, hxy]

private lemma t1_compact_mul_integrable {f g : Vec3 → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hk : HasCompactSupport f) :
    Integrable (fun x => f x * g x) volume := by
  apply (hf.mul hg).integrable_of_hasCompactSupport
  have hc : IsCompact (tsupport f) := hk
  apply hc.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hc.isClosed
  intro x hx
  apply subset_closure
  change f x ≠ 0
  intro he
  apply hx
  change f x * g x = 0
  rw [he, zero_mul]

private lemma t1_classical_state (f : Vec3 → ℂ)
    (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f) :
    ∃ ψ : H1State3D, ψ.psi = f ∧
      ∀ x j, ψ.grad x j = fderiv ℝ f x (EuclideanSpace.single j 1) := by
  let e := fun j : Fin 3 => (EuclideanSpace.single j 1 : Vec3)
  let g := fun x : Vec3 => fun j : Fin 3 => fderiv ℝ f x (e j)
  have hgc (j : Fin 3) : Continuous (fun x => g x j) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hgk (j : Fin 3) : HasCompactSupport (fun x => g x j) :=
    hk.fderiv_apply (𝕜 := ℝ) (e j)
  have hlp (p : ENNReal) : MemLp f p volume := by
    apply hf.continuous.memLp_of_hasCompactSupport
    exact hk
  have hglp (j : Fin 3) : MemLp (fun x => g x j) 2 volume := by
    apply (hgc j).memLp_of_hasCompactSupport
    exact hgk j
  have hw (j : Fin 3) : IsWeakPartialDeriv f (fun x => g x j) j := by
    intro φ hφ hφk
    have hφc : Continuous (fun x => fderiv ℝ φ x (e j)) :=
      (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := volume) (f := f) (g := φ) (v := e j)
      (t1_compact_mul_integrable (hgc j) hφ.continuous (hgk j))
      (t1_compact_mul_integrable hf.continuous hφc hk)
      (t1_compact_mul_integrable hf.continuous hφ.continuous hk)
      (fun x _ => hf.differentiable (by norm_num) x)
      (fun x _ => hφ.differentiable (by norm_num) x)
  exact ⟨⟨f, g, hlp 2, hglp, hw, hlp 4, hlp 5⟩, rfl, fun _ _ => rfl⟩

private noncomputable def t1_cutoff (s : ℝ) : ℂ :=
  ((1 - Real.smoothTransition s : ℝ) : ℂ)

private lemma t1_cutoff_smooth : ContDiff ℝ 1 t1_cutoff := by
  have ht : ContDiff ℝ 1 Real.smoothTransition :=
    Real.smoothTransition.contDiff
  exact Complex.ofRealCLM.contDiff.comp (contDiff_const.sub ht)

private lemma t1_cutoff_bound (s : ℝ) : ‖t1_cutoff s‖ ≤ 1 := by
  have h0 : 0 ≤ Real.smoothTransition s := by
    apply Real.smoothTransition.nonneg
  have h1 : Real.smoothTransition s ≤ 1 := by
    apply Real.smoothTransition.le_one
  unfold t1_cutoff
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h1)]
  linarith

private lemma t1_rsq_smooth : ContDiff ℝ 1 rSq := by
  unfold rSq
  exact (((EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).contDiff.pow 2).add
    ((EuclideanSpace.proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ).contDiff.pow 2)).add
    ((EuclideanSpace.proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).contDiff.pow 2)

private lemma t1_cutoff_derivative_bound :
    ∃ M : ℝ, ∀ (x : Vec3) (s : ℝ) (j : Fin 3),
      ‖x‖ ≤ 2 → -1 ≤ s → s ≤ 4 →
      ‖fderiv ℝ t1_cutoff s
        (fderiv ℝ rSq x (EuclideanSpace.single j 1))‖ ≤ M := by
  let e := fun j : Fin 3 => (EuclideanSpace.single j 1 : Vec3)
  let K := (Metric.closedBall (0 : Vec3) 2 ×ˢ Set.Icc (-1 : ℝ) 4) ×ˢ
    Set.range e
  have hK : IsCompact K :=
    ((isCompact_closedBall (0 : Vec3) 2).prod isCompact_Icc).prod
      (Set.finite_range e).isCompact
  let J := fun p : (Vec3 × ℝ) × Vec3 =>
    fderiv ℝ t1_cutoff p.1.2 (fderiv ℝ rSq p.1.1 p.2)
  have hχ := t1_cutoff_smooth.continuous_fderiv (by norm_num)
  have hq := t1_rsq_smooth.continuous_fderiv (by norm_num)
  have hJ : Continuous J :=
    (hχ.comp continuous_fst.snd).clm_apply
      ((hq.comp continuous_fst.fst).clm_apply continuous_snd)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hJ.continuousOn
  refine ⟨M, ?_⟩
  intro x s j hx hs hs'
  have hx' : x ∈ Metric.closedBall (0 : Vec3) 2 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  exact hM ((x, s), e j) ⟨⟨hx', hs, hs'⟩, j, rfl⟩

private lemma t1_flat_derivative {f : Vec3 → ℂ} {x : Vec3} {c : ℂ}
    (he : f =ᶠ[𝓝 x] fun _ => c) :
    f x = c ∧ ∀ j : Fin 3, fderiv ℝ f x (EuclideanSpace.single j 1) = 0 := by
  have hd : HasFDerivAt f (0 : Vec3 →L[ℝ] ℂ) x := by
    apply HasFDerivAt.congr_of_eventuallyEq _ he
    exact hasFDerivAt_const ..
  refine ⟨he.eq_of_nhds, ?_⟩
  intro j
  rw [hd.fderiv]
  rfl

private lemma t1_raw_profiles (b : ℝ) (hb : 0 < b) :
    ∃ D : ℝ, 0 < D ∧ ∀ R : ℝ, 1 ≤ R →
      ∃ ψ : H1State3D,
        t1_radial ψ ∧ 0 < mass ψ ∧
        (∀ x : Vec3, rho ψ x ≤ b ^ 2) ∧
        (∀ x : Vec3, ‖x‖ ≤ 1 →
          rho ψ x = b ^ 2 ∧ ∀ j, ψ.grad x j = 0) ∧
        (∀ x : Vec3, 1 + 1 / R ≤ ‖x‖ →
          rho ψ x = 0 ∧ ∀ j, ψ.grad x j = 0) ∧
        (∀ (x : Vec3) (j : Fin 3), ‖ψ.grad x j‖ ^ 2 ≤ D * R ^ 2 * b ^ 2) := by
  obtain ⟨M, hM⟩ := t1_cutoff_derivative_bound
  refine ⟨1 + M ^ 2, by positivity, ?_⟩
  intro R hR
  have hr : 0 < R := by linarith
  have hfrac : 1 / R ≤ 1 := (div_le_iff₀ hr).2 (by linarith)
  have hfrac' : 0 < 1 / R := by positivity
  let u := fun x : Vec3 => R * (rSq x - 1) - 1 / 2
  let f := fun x : Vec3 => (b : ℂ) * t1_cutoff (u x)
  have hu : ContDiff ℝ 1 u := by
    exact (contDiff_const.mul (t1_rsq_smooth.sub contDiff_const)).sub contDiff_const
  have hf : ContDiff ℝ 1 f :=
    contDiff_const.mul (t1_cutoff_smooth.comp hu)
  have hwidth : R * ((1 + 1 / R) ^ 2 - 1) = 2 + 1 / R := by
    field_simp
    <;> ring
  have huin (x : Vec3) (hx : ‖x‖ ≤ 1) : u x < 0 := by
    have hx2 := pow_le_one₀ (norm_nonneg x) hx (n := 2)
    have h := mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr hx2)
    dsimp [u]
    rw [t1_rsq_norm]
    linarith only [h]
  have huout (x : Vec3) (hx : 1 + 1 / R ≤ ‖x‖) : 1 < u x := by
    have hx2 := pow_le_pow_left₀ (by positivity) hx 2
    have h := mul_le_mul_of_nonneg_left (sub_le_sub_right hx2 1) hr.le
    dsimp [u]
    rw [t1_rsq_norm]
    linarith only [h, hwidth, hfrac']
  have hin (x : Vec3) (hx : ‖x‖ ≤ 1) :
      f x = (b : ℂ) ∧
      ∀ j : Fin 3, fderiv ℝ f x (EuclideanSpace.single j 1) = 0 := by
    apply t1_flat_derivative
    filter_upwards [hu.continuous.continuousAt.eventually
      (gt_mem_nhds (huin x hx))] with y hy
    change u y < 0 at hy
    simp [f, t1_cutoff, Real.smoothTransition.zero_of_nonpos hy.le]
  have hout (x : Vec3) (hx : 1 + 1 / R ≤ ‖x‖) :
      f x = 0 ∧
      ∀ j : Fin 3, fderiv ℝ f x (EuclideanSpace.single j 1) = 0 := by
    apply t1_flat_derivative
    filter_upwards [hu.continuous.continuousAt.eventually
      (lt_mem_nhds (huout x hx))] with y hy
    change 1 < u y at hy
    simp [f, t1_cutoff, Real.smoothTransition.one_of_one_le hy.le]
  have hk : HasCompactSupport f := by
    apply (isCompact_closedBall (0 : Vec3) 2).of_isClosed_subset
      (isClosed_tsupport _)
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hx'
    exact hx (hout x (by linarith)).1
  obtain ⟨ψ, hψ, hgrad⟩ := t1_classical_state f hf hk
  have hρ (x : Vec3) : rho ψ x = ‖f x‖ ^ 2 := by
    unfold rho rhoFun
    rw [hψ]
  have hinner (x : Vec3) (hx : ‖x‖ ≤ 1) :
      rho ψ x = b ^ 2 ∧ ∀ j, ψ.grad x j = 0 := by
    obtain ⟨he, hd⟩ := hin x hx
    constructor
    · rw [hρ, he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
    · intro j
      rw [hgrad, hd]
  have houter (x : Vec3) (hx : 1 + 1 / R ≤ ‖x‖) :
      rho ψ x = 0 ∧ ∀ j, ψ.grad x j = 0 := by
    obtain ⟨he, hd⟩ := hout x hx
    constructor
    · rw [hρ, he, norm_zero]
      norm_num
    · intro j
      rw [hgrad, hd]
  refine ⟨ψ, ?_, ?_, ?_, hinner, houter, ?_⟩
  · intro x y hxy
    rw [hρ, hρ]
    dsimp only [f, u]
    rw [hxy]
  · have hc : Continuous (rho ψ) := by
      unfold rho rhoFun
      rw [hψ]
      exact hf.continuous.norm.pow 2
    have hp : 0 < rho ψ 0 := by
      rw [(hinner 0 (by simp)).1]
      positivity
    change 0 < ∫ x : Vec3, rho ψ x
    apply integral_pos_of_integrable_nonneg_nonzero
    all_goals first
      | exact hc
      | exact rho_integrable ψ
      | exact rho_nonneg ψ
      | exact hp.ne'
      | exact hp
      | exact (0 : Vec3)
  · intro x
    rw [hρ]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    dsimp only [f]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
    exact mul_le_of_le_one_right hb.le (t1_cutoff_bound _)
  · intro x j
    by_cases hx : ‖x‖ ≤ 1
    · rw [(hinner x hx).2 j, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      positivity
    by_cases hx' : 1 + 1 / R ≤ ‖x‖
    · rw [(houter x hx').2 j, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      positivity
    have hx1 : 1 ≤ ‖x‖ := le_of_not_ge hx
    have hx2 : ‖x‖ ≤ 2 := by linarith
    have hs : -1 ≤ u x := by
      have hq : 1 ≤ ‖x‖ ^ 2 := one_le_pow₀ hx1
      have h := mul_nonneg hr.le (sub_nonneg.mpr hq)
      dsimp [u]
      rw [t1_rsq_norm]
      linarith only [h]
    have hs' : u x ≤ 4 := by
      have hq := pow_le_pow_left₀ (norm_nonneg x) (le_of_not_ge hx') 2
      have h := mul_le_mul_of_nonneg_left (sub_le_sub_right hq 1) hr.le
      dsimp [u]
      rw [t1_rsq_norm]
      linarith only [h, hwidth, hfrac]
    have hbound := hM x (u x) j hx2 hs hs'
    have hdu : HasFDerivAt u (R • fderiv ℝ rSq x) x := by
      have hq := (t1_rsq_smooth.differentiable (by norm_num) x).hasFDerivAt
      exact ((hq.sub_const (1 : ℝ)).const_smul R).sub_const (1 / 2 : ℝ)
    have hdχ := (t1_cutoff_smooth.differentiable (by norm_num) (u x)).hasFDerivAt
    have hdf : HasFDerivAt f
        ((b : ℂ) • ((fderiv ℝ t1_cutoff (u x)).comp
          (R • fderiv ℝ rSq x))) x :=
      (hdχ.comp x hdu).const_smul (b : ℂ)
    rw [hgrad, hdf.fderiv]
    have hev : ((b : ℂ) • (fderiv ℝ t1_cutoff (u x)).comp (R • fderiv ℝ rSq x))
        (EuclideanSpace.single j 1) =
        (b : ℂ) • (R • fderiv ℝ t1_cutoff (u x) (fderiv ℝ rSq x (EuclideanSpace.single j 1))) := by
      change (b : ℂ) • fderiv ℝ t1_cutoff (u x) (R • fderiv ℝ rSq x (EuclideanSpace.single j 1)) = _
      rw [map_smul]
    rw [hev, norm_smul, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hb, Real.norm_eq_abs, abs_of_pos hr]
    calc
      _ ≤ (b * (R * M)) ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hbound hr.le) hb.le) 2
      _ = M ^ 2 * R ^ 2 * b ^ 2 := by ring
      _ ≤ _ := by
        have hnn : 0 ≤ R ^ 2 * b ^ 2 := by positivity
        linarith only [hnn]

private lemma t1_shell_width {R : ℝ} (hR : 1 ≤ R) :
    let t := 1 + 1 / R
    1 ≤ t ∧ t ≤ 2 ∧
    1 - (t ^ 3)⁻¹ ≤ 7 / R ∧
    t ^ 3 - (t ^ 3)⁻¹ ≤ 14 / R := by
  intro t
  have hr : 0 < R := by linarith
  have hfrac : 1 / R ≤ 1 := (div_le_iff₀ hr).2 (by linarith)
  have ht : 1 ≤ t := by
    unfold t
    exact le_add_of_nonneg_right (by positivity)
  have ht2 : t ≤ 2 := by unfold t; linarith
  have htp : 0 < t := by linarith
  have h3 : 1 ≤ t ^ 3 := one_le_pow₀ ht
  have h3p : 0 < t ^ 3 := by positivity
  have hpoly : t ^ 2 + t + 1 ≤ 7 := by
    nlinarith [pow_le_pow_left₀ htp.le ht2 2]
  have hupper : t ^ 3 - 1 ≤ 7 / R := by
    calc
      _ = (1 / R) * (t ^ 2 + t + 1) := by
        have he : 1 / R = t - 1 := by unfold t; ring
        rw [he]
        ring
      _ ≤ (1 / R) * 7 :=
        mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ = _ := by ring
  have hlower : 1 - (t ^ 3)⁻¹ ≤ t ^ 3 - 1 := by
    have h : 0 ≤ (t ^ 3 - 1) ^ 2 := sq_nonneg _
    apply le_of_mul_le_mul_right _ h3p
    rw [sub_mul, one_mul, inv_mul_cancel₀ h3p.ne']
    linarith only [h]
  refine ⟨ht, ht2, hlower.trans hupper, ?_⟩
  calc
    _ = (t ^ 3 - 1) + (1 - (t ^ 3)⁻¹) := by ring
    _ ≤ 7 / R + 7 / R := add_le_add hupper (hlower.trans hupper)
    _ = _ := by ring

private lemma t1_profile_lhy (b : ℝ) (hb : 0 < b) (ψ : H1State3D)
    (hρ : ∀ x : Vec3, rho ψ x ≤ b ^ 2) :
    lhyIntegralFun ψ.psi ≤ b ^ 3 * mass ψ := by
  have hp (x : Vec3) :
      rho ψ x ^ ((5 : ℝ) / 2) ≤ b ^ 3 * rho ψ x := by
    have hx := rho_nonneg ψ x
    apply t1_sq_le (by positivity)
    rw [t1_sq52 hx, mul_pow]
    calc
      _ = rho ψ x ^ 3 * rho ψ x ^ 2 := by ring
      _ ≤ (b ^ 2) ^ 3 * rho ψ x ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx (hρ x) 3) (sq_nonneg _)
      _ = _ := by ring
  have h := integral_mono (rho_lhy_integrable ψ)
    ((rho_integrable ψ).const_mul (b ^ 3)) hp
  rw [integral_const_mul] at h
  exact h

private lemma t1_profile_rho_upper (b : ℝ) (ψ : H1State3D)
    (hρ : ∀ x : Vec3, rho ψ x ≤ b ^ 2) :
    rhoL2Sq ψ ≤ b ^ 2 * mass ψ := by
  have hp (x : Vec3) : rho ψ x ^ 2 ≤ b ^ 2 * rho ψ x := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hρ x) (rho_nonneg ψ x)
  have h := integral_mono (rho_sq_integrable ψ)
    ((rho_integrable ψ).const_mul (b ^ 2)) hp
  rw [integral_const_mul] at h
  exact h

private lemma t1_profile_estimates (b D R : ℝ) (hb : 0 < b)
    (hD : 0 < D) (hR : 1 ≤ R) (ψ : H1State3D)
    (hρ : ∀ x : Vec3, rho ψ x ≤ b ^ 2)
    (hin : ∀ x : Vec3, ‖x‖ ≤ 1 →
      rho ψ x = b ^ 2 ∧ ∀ j, ψ.grad x j = 0)
    (hout : ∀ x : Vec3, 1 + 1 / R ≤ ‖x‖ →
      rho ψ x = 0 ∧ ∀ j, ψ.grad x j = 0)
    (hder : ∀ (x : Vec3) (j : Fin 3), ‖ψ.grad x j‖ ^ 2 ≤ D * R ^ 2 * b ^ 2) :
    gradFullNormSq ψ ≤ 42 * D * R * mass ψ ∧
    b ^ 2 * mass ψ - rhoL2Sq ψ ≤ (7 * b ^ 2 / R) * mass ψ := by
  let t := 1 + 1 / R
  have hr : 0 < R := by linarith
  obtain ⟨ht, ht2, hwidth, hwidth'⟩ := t1_shell_width hR
  change 1 ≤ t at ht
  change t ≤ 2 at ht2
  change 1 - (t ^ 3)⁻¹ ≤ 7 / R at hwidth
  change t ^ 3 - (t ^ 3)⁻¹ ≤ 14 / R at hwidth'
  have htp : 0 < t := by linarith
  obtain ⟨φ, hφ, hmφ, _, _, _⟩ := t1_uniform_dilation ψ htp
  obtain ⟨χ, hχ, hmχ, _, _, _⟩ :=
    t1_uniform_dilation ψ (show 0 < t⁻¹ by positivity)
  rw [inv_pow, inv_inv] at hmχ
  have hφρ (x : Vec3) : rho φ x = rho ψ (t • x) := by
    unfold rho rhoFun
    rw [hφ]
  have hχρ (x : Vec3) : rho χ x = rho ψ (t⁻¹ • x) := by
    unfold rho rhoFun
    rw [hχ]
  have hφzero (x : Vec3) (hx : 1 ≤ ‖x‖) : rho φ x = 0 := by
    rw [hφρ]
    apply (hout _ _).1
    change t ≤ ‖t • x‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos htp]
    exact le_mul_of_one_le_right htp.le hx
  have hχfull (x : Vec3) (hx : ‖x‖ ≤ t) : rho χ x = b ^ 2 := by
    rw [hχρ]
    apply (hin _ _).1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr htp)]
    calc
      _ ≤ t⁻¹ * t := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = 1 := inv_mul_cancel₀ htp.ne'
  have hdiff (x : Vec3) : 0 ≤ rho χ x - rho φ x := by
    apply sub_nonneg.mpr
    by_cases hx : ‖x‖ ≤ t
    · rw [hχfull x hx, hφρ]
      exact hρ _
    · rw [hφzero x (by linarith)]
      exact rho_nonneg χ x
  have hg (j : Fin 3) : gradNormSq ψ j ≤ 14 * D * R * mass ψ := by
    have hp (x : Vec3) :
        ‖ψ.grad x j‖ ^ 2 ≤ D * R ^ 2 * (rho χ x - rho φ x) := by
      by_cases hx : ‖x‖ ≤ 1
      · rw [(hin x hx).2 j, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
        exact mul_nonneg (by positivity) (hdiff x)
      by_cases hx' : t ≤ ‖x‖
      · rw [(hout x hx').2 j, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
        exact mul_nonneg (by positivity) (hdiff x)
      rw [hχfull x (le_of_not_ge hx'), hφzero x (le_of_not_ge hx), sub_zero]
      exact hder x j
    have hsub : Integrable (fun x : Vec3 => rho χ x - rho φ x) volume :=
      (rho_integrable χ).sub (rho_integrable φ)
    have hright : Integrable
        (fun x : Vec3 => D * R ^ 2 * (rho χ x - rho φ x)) volume :=
      hsub.const_mul (D * R ^ 2)
    have hi :
        (∫ x : Vec3, ‖ψ.grad x j‖ ^ 2) ≤
        ∫ x : Vec3, D * R ^ 2 * (rho χ x - rho φ x) := by
      exact integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun x => sq_nonneg ‖ψ.grad x j‖)
        hright (Filter.Eventually.of_forall hp)
    rw [integral_const_mul, integral_sub (rho_integrable χ) (rho_integrable φ)] at hi
    change gradNormSq ψ j ≤ D * R ^ 2 * (mass χ - mass φ) at hi
    rw [hmχ, hmφ] at hi
    have hmass := mass_nonneg ψ
    calc
      _ ≤ _ := hi
      _ = D * R ^ 2 * ((t ^ 3 - (t ^ 3)⁻¹) * mass ψ) := by ring
      _ ≤ D * R ^ 2 * ((14 / R) * mass ψ) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hwidth' hmass) (by positivity)
      _ = _ := by field_simp <;> ring
  constructor
  · unfold gradFullNormSq
    linarith only [hg 0, hg 1, hg 2]
  · have hp (x : Vec3) : b ^ 2 * rho φ x ≤ rho ψ x ^ 2 := by
      by_cases hx : ‖x‖ ≤ 1
      · rw [(hin x hx).1, hφρ]
        exact (mul_le_mul_of_nonneg_left (hρ (t • x)) (sq_nonneg b)).trans_eq
          (by ring)
      · rw [hφzero x (le_of_not_ge hx), mul_zero]
        exact sq_nonneg _
    have hi := integral_mono ((rho_integrable φ).const_mul (b ^ 2))
      (rho_sq_integrable ψ) hp
    rw [integral_const_mul] at hi
    change b ^ 2 * mass φ ≤ rhoL2Sq ψ at hi
    rw [hmφ] at hi
    calc
      _ ≤ b ^ 2 * mass ψ - b ^ 2 * ((t ^ 3)⁻¹ * mass ψ) :=
        sub_le_sub_left hi _
      _ = b ^ 2 * ((1 - (t ^ 3)⁻¹) * mass ψ) := by ring
      _ ≤ b ^ 2 * ((7 / R) * mass ψ) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hwidth (mass_nonneg ψ)) (sq_nonneg _)
      _ = _ := by ring

private lemma t1_flat_profiles (b : ℝ) (hb : 0 < b) :
    ∃ A : ℝ, 0 < A ∧ ∀ R : ℝ, 1 ≤ R →
      ∃ ψ : H1State3D,
        mass ψ = 1 ∧
        gradFullNormSq ψ ≤ A * R ∧
        b ^ 2 - rhoL2Sq ψ ≤ A / R ∧
        lhyIntegralFun ψ.psi ≤ b ^ 3 ∧
        ∀ a z : ℝ, 0 < z → z ≤ a →
          t1_diag_moment ![a, a, z] ψ ≤
            A * ((z / a) ^ 2 * (1 + Real.log (a / z))) := by
  obtain ⟨D, hD, hraw⟩ := t1_raw_profiles b hb
  obtain ⟨ψ₀, _, _, _, hin₀, _, _⟩ := hraw 1 le_rfl
  obtain ⟨χ, hχ, _, _, _, _⟩ :=
    t1_uniform_dilation ψ₀ (show (0 : ℝ) < 1 / 2 by norm_num)
  let U := 1 + mass χ
  let A := 42 * D * U + 7 * b ^ 2 + 2 * b ^ 2
  have hχm := mass_nonneg χ
  have hU : 0 < U := by unfold U; positivity
  have hA : 0 < A := by unfold A; positivity
  have hA₁ : 42 * D * U ≤ A := by
    unfold A
    linarith [sq_nonneg b]
  have hA₂ : 7 * b ^ 2 ≤ A := by
    unfold A
    linarith [mul_pos hD hU, sq_nonneg b]
  have hA₃ : 2 * b ^ 2 ≤ A := by
    unfold A
    linarith [mul_pos hD hU, sq_nonneg b]
  refine ⟨A, hA, ?_⟩
  intro R hR
  have hr : 0 < R := by linarith
  obtain ⟨ψ, hrad, hm, hρ, hin, hout, hder⟩ := hraw R hR
  have hmass : mass ψ ≤ mass χ := by
    apply integral_mono (rho_integrable ψ) (rho_integrable χ)
    intro x
    by_cases hx : ‖x‖ ≤ 2
    · have he : rho χ x = b ^ 2 := by
        unfold rho
        rw [hχ]
        apply (hin₀ _ _).1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith
      rw [he]
      exact hρ x
    · have hfrac : 1 / R ≤ 1 := (div_le_iff₀ hr).2 (by linarith)
      rw [(hout x (by linarith)).1]
      exact rho_nonneg χ x
  obtain ⟨hg, hdef⟩ := t1_profile_estimates b D R hb hD hR ψ hρ hin hout hder
  let t := mass ψ ^ ((1 : ℝ) / 3)
  have ht : 0 < t := by unfold t; positivity
  have ht3 : t ^ 3 = mass ψ := t1_third_root hm.le
  have ht2 : t ^ 2 ≤ U := by
    unfold U
    by_cases h : t ≤ 1
    · exact (pow_le_one₀ ht.le h).trans (le_add_of_nonneg_right hχm)
    · have h' : 1 ≤ t := le_of_not_ge h
      have hsq : t ^ 2 ≤ t ^ 3 := by
        have hmul := le_mul_of_one_le_right (sq_nonneg t) h'
        linarith only [hmul]
      exact hsq.trans (ht3.le.trans (hmass.trans
        (le_add_of_nonneg_left zero_le_one)))
  obtain ⟨φ, hφ, hmφ, hrφ, hgφ, hlφ⟩ := t1_uniform_dilation ψ ht
  rw [ht3, inv_mul_cancel₀ hm.ne'] at hmφ
  rw [ht3] at hrφ hgφ hlφ
  have hradφ := t1_radial_dilation hrad hφ
  have hρφ : rhoL2Sq φ ≤ b ^ 2 := by
    rw [hrφ]
    calc
      _ ≤ (mass ψ)⁻¹ * (b ^ 2 * mass ψ) :=
        mul_le_mul_of_nonneg_left (t1_profile_rho_upper b ψ hρ) (by positivity)
      _ = _ := by field_simp
  refine ⟨φ, hmφ, ?_, ?_, ?_, ?_⟩
  · rw [hgφ]
    calc
      _ ≤ t ^ 2 * ((mass ψ)⁻¹ * (42 * D * R * mass ψ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hg (by positivity)) (sq_nonneg _)
      _ = 42 * D * t ^ 2 * R := by field_simp <;> ring
      _ ≤ 42 * D * U * R :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ht2 (by positivity)) hr.le
      _ ≤ A * R := mul_le_mul_of_nonneg_right hA₁ hr.le
  · rw [hrφ]
    calc
      _ = (mass ψ)⁻¹ * (b ^ 2 * mass ψ - rhoL2Sq ψ) := by
        field_simp
        <;> ring
      _ ≤ (mass ψ)⁻¹ * ((7 * b ^ 2 / R) * mass ψ) :=
        mul_le_mul_of_nonneg_left hdef (by positivity)
      _ = 7 * b ^ 2 / R := by field_simp
      _ ≤ A / R := div_le_div_of_nonneg_right hA₂ hr.le
  · rw [hlφ]
    calc
      _ ≤ (mass ψ)⁻¹ * (b ^ 3 * mass ψ) :=
        mul_le_mul_of_nonneg_left (t1_profile_lhy b hb ψ hρ) (by positivity)
      _ = _ := by field_simp
  · intro a z hz hza
    have hlog : 0 ≤ Real.log (a / z) :=
      Real.log_nonneg ((one_le_div hz).2 hza)
    have hcoef : 2 * rhoL2Sq φ ≤ A :=
      (mul_le_mul_of_nonneg_left hρφ (by norm_num : (0 : ℝ) ≤ 2)).trans hA₃
    exact (t1_radial_moment_bound φ hradφ hz hza).trans
      (mul_le_mul_of_nonneg_right hcoef (by positivity))

private lemma t1_flat_rescaled (P : PhysicalParams) (ha : 0 < alphaEff P)
    (hg : 0 < P.gammaQF) :
    ∃ C : ℝ, 0 < C ∧ ∀ N R : ℝ, 0 < N → 1 ≤ R → R ^ 3 ≤ N →
      (P.Cdd = 0 ∨ (1 ≤ Real.log N ∧ R ^ 7 * Real.log N ≤ N ^ 2)) →
      ∃ φ : H1State3D, mass φ = N ∧
        energyFree P φ ≤ -N * |eEq P| + C * (N / R) := by
  let b := 5 * alphaEff P / (6 * P.gammaQF)
  let K := P.hbar ^ 2 / (2 * P.mass)
  have hb : 0 < b := by unfold b; positivity
  have hh := P.hhbar
  have hm := P.hmass
  have hK : 0 < K := by unfold K; positivity
  have hdd := P.hCdd
  obtain ⟨A, hA, hprofiles⟩ := t1_flat_profiles b hb
  refine ⟨K * A + alphaEff P / 2 * A + P.Cdd * A, by positivity, ?_⟩
  intro N R hn hR hRN hcase
  have hr : 0 < R := by linarith
  obtain ⟨ψ, hmass, hgrad, hrho, hlhy, hspec⟩ := hprofiles R hR
  let a := R⁻¹
  let z := R ^ 2 / N
  let d : Fin 3 → ℝ := ![a, a, z]
  have hap : 0 < a := by unfold a; positivity
  have hzp : 0 < z := by unfold z; positivity
  have hza : z ≤ a := by
    unfold z a
    rw [← one_div, div_le_div_iff₀ hn hr]
    linarith only [hRN]
  have hd : ∀ i, 0 < d i := by
    intro i
    fin_cases i
    · exact hap
    · exact hap
    · exact hzp
  have hvol : (∏ i, d i)⁻¹ = N := by
    simp only [Fin.prod_univ_three]
    change (a * a * z)⁻¹ = N
    unfold a z
    field_simp
  obtain ⟨φ, hφ, hmφ, hrφ, hgφ⟩ := t1_diag_state ψ d hd 1
  simp only [Complex.ofReal_one, one_mul] at hφ
  simp only [one_pow, one_mul, hvol, hmass, mul_one] at hmφ hrφ hgφ
  refine ⟨φ, hmφ, ?_⟩
  have hg' : gradFullNormSq φ ≤ A * (N / R) := by
    have hz' := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hzp.le hza 2)
      (mul_nonneg hn.le (gradNormSq_nonneg ψ 2))
    calc
      _ ≤ a ^ 2 * (N * gradFullNormSq ψ) := by
        unfold gradFullNormSq
        rw [hgφ 0, hgφ 1, hgφ 2]
        change a ^ 2 * (N * gradNormSq ψ 0) +
          a ^ 2 * (N * gradNormSq ψ 1) + z ^ 2 * (N * gradNormSq ψ 2) ≤ _
        linarith only [hz']
      _ ≤ a ^ 2 * (N * (A * R)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hgrad hn.le) (sq_nonneg _)
      _ = _ := by
        unfold a
        field_simp
        <;> ring
  have ht : kinetic P φ ≤ K * (A * (N / R)) := by
    rw [t1_kinetic]
    exact mul_le_mul_of_nonneg_left hg' hK.le
  have hlφ : lhyIntegralFun φ.psi = N * lhyIntegralFun ψ.psi := by
    unfold lhyIntegralFun
    rw [hφ]
    have he := t1_diag_int d hd
      (fun x => (rhoFun ψ.psi x) ^ ((5 : ℝ) / 2))
    rw [hvol, smul_eq_mul] at he
    exact he
  have hl : lhyEnergy P φ ≤ (2 / 5 : ℝ) * P.gammaQF * (N * b ^ 3) := by
    unfold lhyEnergy lhyEnergyFun
    rw [hlφ]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hlhy hn.le) (by positivity)
  have hi : -(alphaEff P / 2) * rhoL2Sq φ ≤
      -(alphaEff P / 2) * (N * b ^ 2) + alphaEff P / 2 * A * (N / R) := by
    rw [hrφ]
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hrho hn.le)
      (show 0 ≤ alphaEff P / 2 by positivity)
    rw [show N * (A / R) = A * (N / R) by ring] at h
    linarith only [h]
  have hmoment : P.Cdd / 2 * t1_moment φ ≤ P.Cdd * A * (N / R) := by
    rcases hcase with hzero | ⟨hlog, hscale⟩
    · simp [hzero]
    · have hratio : z / a = R ^ 3 / N := by
        unfold z a
        field_simp
        <;> ring
      have hinv : a / z = N / R ^ 3 := by
        unfold a z
        field_simp
        <;> ring
      have hlog' : Real.log (a / z) ≤ Real.log N := by
        apply Real.log_le_log (div_pos hap hzp)
        rw [hinv]
        exact div_le_self hn.le (one_le_pow₀ hR)
      have hweight : (z / a) ^ 2 * (1 + Real.log (a / z)) ≤ 2 / R := by
        calc
          _ ≤ (z / a) ^ 2 * (2 * Real.log N) :=
            mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
          _ ≤ _ := by
            rw [hratio]
            field_simp
            <;> linarith only [hscale]
      have hbound : t1_diag_moment d ψ ≤ A * (2 / R) :=
        (hspec a z hzp hza).trans (mul_le_mul_of_nonneg_left hweight hA.le)
      rw [t1_moment_rescale d hd hφ, hvol]
      calc
        _ ≤ P.Cdd / 2 * (N * (A * (2 / R))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hbound hn.le) (by positivity)
        _ = _ := by ring
  have hbulk : -N * |eEq P| =
      N * (-(alphaEff P / 2) * b ^ 2 + (2 / 5) * P.gammaQF * b ^ 3) := by
    rw [neg_mul, ← mul_neg, t1_eq_abs P ha hg]
    unfold eEq b
    field_simp
    <;> ring
  rw [t1_free_energy, t1_interaction, hbulk]
  linarith only [ht, hi, hl, hmoment]

private lemma t1_flat_trials_contact (P : PhysicalParams) (ha : 0 < alphaEff P)
    (hg : 0 < P.gammaQF) (hd : P.Cdd = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ (N : ℝ) in atTop,
      ∃ ψ : H1State3D, mass ψ = N ∧
        energyFree P ψ ≤ -N * |eEq P| + C * N ^ ((2 : ℝ) / 3) := by
  obtain ⟨C, hc, htrial⟩ := t1_flat_rescaled P ha hg
  refine ⟨C, hc, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hn
  have hn' : 0 < N := by linarith
  let R := N ^ ((1 : ℝ) / 3)
  have hr : 0 < R := by unfold R; positivity
  have hR : 1 ≤ R := Real.one_le_rpow hn (by norm_num)
  have hR3 : R ^ 3 = N := t1_third_root hn'.le
  obtain ⟨ψ, hm, he⟩ := htrial N R hn' hR hR3.le (Or.inl hd)
  have hpow : N / R = N ^ ((2 : ℝ) / 3) := by
    apply (div_eq_iff hr.ne').2
    unfold R
    rw [← Real.rpow_add hn']
    norm_num
  refine ⟨ψ, hm, ?_⟩
  rwa [hpow] at he

private lemma t1_flat_trials_dipolar (P : PhysicalParams) (ha : 0 < alphaEff P)
    (hg : 0 < P.gammaQF) (hd : 0 < P.Cdd) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ (N : ℝ) in atTop,
      ∃ ψ : H1State3D, mass ψ = N ∧
        energyFree P ψ ≤ -N * |eEq P| +
          C * N ^ ((5 : ℝ) / 7) * (Real.log N) ^ ((1 : ℝ) / 7) := by
  obtain ⟨C, hc, htrial⟩ := t1_flat_rescaled P ha hg
  refine ⟨C, hc, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1),
    eventually_ge_atTop (1 : ℝ)] with N hexp hn
  have hn' : 0 < N := by linarith
  have hlog : 1 ≤ Real.log N := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
  have hl : 0 < Real.log N := by linarith
  let R := N ^ ((2 : ℝ) / 7) / (Real.log N) ^ ((1 : ℝ) / 7)
  have hr : 0 < R := by unfold R; positivity
  have hN7 : (N ^ ((2 : ℝ) / 7)) ^ 7 = N ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]
    norm_num
  have hL7 : ((Real.log N) ^ ((1 : ℝ) / 7)) ^ 7 = Real.log N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le]
    norm_num
  have hbalance : R ^ 7 * Real.log N = N ^ 2 := by
    unfold R
    rw [div_pow, hN7, hL7, div_mul_cancel₀ _ hl.ne']
  have hR : 1 ≤ R := by
    by_contra! h
    have h7 := pow_lt_pow_left₀ h hr.le (by decide : (7 : ℕ) ≠ 0)
    rw [one_pow] at h7
    have hlt := mul_lt_mul_of_pos_right h7 hl
    have hupper : Real.log N ≤ N ^ 2 := by
      nlinarith [Real.log_le_sub_one_of_pos hn']
    linarith only [hbalance, hlt, hupper]
  have hRN : R ^ 3 ≤ N := by
    apply t1_sq_le hn'.le
    calc
      _ = R ^ 6 := by ring
      _ ≤ R ^ 7 := by
        have h := le_mul_of_one_le_right
          (show 0 ≤ R ^ 6 by positivity) hR
        linarith only [h]
      _ ≤ R ^ 7 * Real.log N :=
        le_mul_of_one_le_right (by positivity) hlog
      _ = _ := hbalance
  obtain ⟨ψ, hm, he⟩ := htrial N R hn' hR hRN (Or.inr ⟨hlog, hbalance.le⟩)
  have hpow : N / R = N ^ ((5 : ℝ) / 7) * (Real.log N) ^ ((1 : ℝ) / 7) := by
    apply (div_eq_iff hr.ne').2
    have hN : N ^ ((5 : ℝ) / 7) * N ^ ((2 : ℝ) / 7) = N := by
      rw [← Real.rpow_add hn']
      norm_num
    unfold R
    calc
      N = N ^ ((5 : ℝ) / 7) * N ^ ((2 : ℝ) / 7) := hN.symm
      _ = _ := by
        field_simp
        <;> ring
  refine ⟨ψ, hm, ?_⟩
  rw [hpow] at he
  linarith only [he]

private lemma t1_thermodynamic (P : PhysicalParams) (ha : 0 < alphaEff P)
    (hg : 0 < P.gammaQF)
    (hl : ∀ N : ℝ, 0 < N → N * eEq P ≤ groundEnergyFree P N)
    (h0 : P.Cdd = 0 → ∃ C : ℝ, 0 < C ∧ ∀ᶠ (N : ℝ) in atTop,
      groundEnergyFree P N ≤ -N * |eEq P| + C * N ^ ((2 : ℝ) / 3))
    (hd : 0 < P.Cdd → ∃ C : ℝ, 0 < C ∧ ∀ᶠ (N : ℝ) in atTop,
      groundEnergyFree P N ≤ -N * |eEq P| +
        C * N ^ ((5 : ℝ) / 7) * (Real.log N) ^ ((1 : ℝ) / 7)) :
    Tendsto (fun N : ℝ => groundEnergyFree P N / N) atTop (𝓝 (eEq P)) := by
  have hupper : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in atTop,
      groundEnergyFree P N ≤ N * eEq P + C * N ^ ((6 : ℝ) / 7) := by
    rcases P.hCdd.eq_or_lt with h | h
    · obtain ⟨C, hc, hev⟩ := h0 h.symm
      refine ⟨C, hc, ?_⟩
      filter_upwards [hev, eventually_ge_atTop (1 : ℝ)] with N hN hn
      have hpow := Real.rpow_le_rpow_of_exponent_le hn
        (show (2 : ℝ) / 3 ≤ 6 / 7 by norm_num)
      have he : -N * |eEq P| = N * eEq P := by
        rw [neg_mul, ← mul_neg, t1_eq_abs P ha hg]
      rw [he] at hN
      exact hN.trans (add_le_add_right (mul_le_mul_of_nonneg_left hpow hc.le) _)
    · obtain ⟨C, hc, hev⟩ := hd h
      refine ⟨C, hc, ?_⟩
      filter_upwards [hev, eventually_ge_atTop (1 : ℝ)] with N hN hn
      have hn' : 0 < N := by linarith
      have hlog : Real.log N ≤ N := by linarith [Real.log_le_sub_one_of_pos hn']
      have hpow := Real.rpow_le_rpow (Real.log_nonneg hn) hlog
        (show (0 : ℝ) ≤ 1 / 7 by norm_num)
      have he : -N * |eEq P| = N * eEq P := by
        rw [neg_mul, ← mul_neg, t1_eq_abs P ha hg]
      rw [he] at hN
      calc
        _ ≤ _ := hN
        _ ≤ N * eEq P + C * N ^ ((5 : ℝ) / 7) * N ^ ((1 : ℝ) / 7) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hpow (by positivity)) _
        _ = _ := by
          rw [mul_assoc C, ← Real.rpow_add hn']
          norm_num
  obtain ⟨C, hc, hev⟩ := hupper
  have hlim : Tendsto (fun N : ℝ => eEq P + C * N ^ (-(1 : ℝ) / 7))
      atTop (𝓝 (eEq P)) := by
    have hr : Tendsto (fun N : ℝ => N ^ (-(1 : ℝ) / 7)) atTop (𝓝 0) := by
      rw [show -(1 : ℝ) / 7 = -(1 / 7 : ℝ) by ring]
      exact tendsto_rpow_neg_atTop (by norm_num)
    simpa using (tendsto_const_nhds (x := eEq P)).add
      ((tendsto_const_nhds (x := C)).mul hr)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := eEq P)) hlim
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hn
    apply (le_div_iff₀ hn).2
    rw [mul_comm]
    exact hl N hn
  · filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with N hN hn
    apply (div_le_iff₀ hn).2
    have he : N ^ ((6 : ℝ) / 7) = N ^ (-(1 : ℝ) / 7) * N := by
      rw [show (6 : ℝ) / 7 = -(1 : ℝ) / 7 + 1 by ring,
        Real.rpow_add hn, Real.rpow_one]
    rw [he] at hN
    linarith only [hN]

theorem theorem_1_d_energy_bracket_proof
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
      groundEnergyFree P N ≤ -N * |eEq P| + C * N ^ ((5 : ℝ) / 7) * (Real.log N) ^ ((1 : ℝ) / 7)) := by
  intro Ceff Nfloor envMin
  obtain ⟨hc, hw⟩ := t1_effective_bound P halpha hQ2D hHLS hW2D hW3D
  change 0 < Ceff at hc
  have hlow : ∀ N : ℝ, 0 < N → N * envMin N ≤ groundEnergyFree P N :=
    fun _ hn => t1_ground_lower P halpha hgamma hc hw hn
  have hstrict : ∀ N : ℝ, 0 < N → eEq P < envMin N :=
    fun _ hn => t1_env_strict P halpha hgamma hc hn
  have h0 : P.Cdd = 0 → ∃ C : ℝ, 0 < C ∧ ∀ᶠ (N : ℝ) in atTop,
      groundEnergyFree P N ≤ -N * |eEq P| + C * N ^ ((2 : ℝ) / 3) := by
    intro hd
    obtain ⟨C, hC, hev⟩ := t1_flat_trials_contact P halpha hgamma hd
    refine ⟨C, hC, ?_⟩
    filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with N hN hn
    obtain ⟨ψ, hm, he⟩ := hN
    exact (t1_ground_trial P halpha hgamma hc hw hn ψ hm).trans he
  have hd : 0 < P.Cdd → ∃ C : ℝ, 0 < C ∧ ∀ᶠ (N : ℝ) in atTop,
      groundEnergyFree P N ≤ -N * |eEq P| +
        C * N ^ ((5 : ℝ) / 7) * (Real.log N) ^ ((1 : ℝ) / 7) := by
    intro hdd
    obtain ⟨C, hC, hev⟩ := t1_flat_trials_dipolar P halpha hgamma hdd
    refine ⟨C, hC, ?_⟩
    filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with N hN hn
    obtain ⟨ψ, hm, he⟩ := hN
    exact (t1_ground_trial P halpha hgamma hc hw hn ψ hm).trans he
  refine ⟨?_, t1_env_expansion P halpha hgamma hc,
    t1_thermodynamic P halpha hgamma ?_ h0 hd, h0, hd⟩
  · intro N hn
    refine ⟨?_, hlow N hn, t1_ground_nonpos P halpha hgamma hc hw hn,
      t1_env_threshold P halpha hgamma hc hn⟩
    rw [neg_mul, ← mul_neg, t1_eq_abs P halpha hgamma]
    exact mul_lt_mul_of_pos_left (hstrict N hn) hn
  · intro N hn
    exact (mul_le_mul_of_nonneg_left (hstrict N hn).le hn.le).trans (hlow N hn)

end DipolarFluid
