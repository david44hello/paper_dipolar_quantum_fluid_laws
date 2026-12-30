-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DipolarFluid.Proofs.Lemma0
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

open scoped Classical
open Filter Topology MeasureTheory

@[expose] public section

namespace DipolarFluid

/-! ## Proofs of Theorem 2(a)--(c) -/

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

private noncomputable def shapeIntegrand (a u : ℝ) : ℝ :=
  a ^ 2 * u ^ 2 / (1 + (a ^ 2 - 1) * u ^ 2)

private lemma shape_denom_pos (a : ℝ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    0 < 1 + (a ^ 2 - 1) * u ^ 2 := by
  have hu2 : u ^ 2 < 1 := by nlinarith [hu.1, hu.2]
  nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg u)]

private lemma shape_bounds (a : ℝ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ shapeIntegrand a u ∧ shapeIntegrand a u ≤ 1 := by
  have hd := shape_denom_pos a hu
  unfold shapeIntegrand
  constructor
  · exact div_nonneg (by positivity) hd.le
  · apply (div_le_iff₀ hd).2
    nlinarith [hu.1, hu.2]

private lemma shape_measurable (a : ℝ) :
    Measurable (shapeIntegrand a) := by
  unfold shapeIntegrand
  fun_prop

private lemma shape_integrable (a : ℝ) :
    Integrable (shapeIntegrand a) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  refine (integrable_const (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
    (1 : ℝ)).mono' (shape_measurable a).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (shape_bounds a hu).1]
  exact (shape_bounds a hu).2

private lemma shape_formula (a : ℝ) :
    fDip a = 1 - 3 * ∫ u in Set.Ioo (0 : ℝ) 1, shapeIntegrand a u := by
  unfold fDip shapeIntegrand
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo]

private lemma shape_continuous : Continuous fDip := by
  have hi : Continuous (fun a : ℝ =>
      ∫ u in Set.Ioo (0 : ℝ) 1, shapeIntegrand a u) := by
    rw [continuous_iff_continuousAt]
    intro a
    unfold ContinuousAt
    refine tendsto_integral_filter_of_dominated_convergence
      (F := shapeIntegrand) (fun _ : ℝ => (1 : ℝ))
      (Eventually.of_forall fun b => (shape_measurable b).aestronglyMeasurable)
      ?_ (integrable_const _) ?_
    · refine Eventually.of_forall fun b => ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (shape_bounds b hu).1]
      exact (shape_bounds b hu).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      change Tendsto (fun b : ℝ => shapeIntegrand b u) (𝓝 a)
        (𝓝 (shapeIntegrand a u))
      have hd := (shape_denom_pos a hu).ne'
      unfold shapeIntegrand
      exact (show ContinuousAt (fun b : ℝ =>
        b ^ 2 * u ^ 2 / (1 + (b ^ 2 - 1) * u ^ 2)) a from
          ContinuousAt.div (by fun_prop) (by fun_prop) hd).tendsto
  have he : fDip = fun a : ℝ =>
      1 - 3 * ∫ u in Set.Ioo (0 : ℝ) 1, shapeIntegrand a u :=
    funext shape_formula
  rw [he]
  exact continuous_const.sub (continuous_const.mul hi)

private lemma shape_zero : fDip 0 = 1 := by
  simp [fDip]

private lemma shape_one : fDip 1 = 0 := by
  unfold fDip
  simp only [one_pow, one_mul, sub_self, zero_mul, add_zero, div_one]
  rw [integral_pow]
  norm_num

private lemma shape_lower (a : ℝ) : -2 ≤ fDip a := by
  rw [shape_formula]
  have hle :
      (∫ u in Set.Ioo (0 : ℝ) 1, shapeIntegrand a u) ≤
      ∫ _u in Set.Ioo (0 : ℝ) 1, (1 : ℝ) := by
    apply integral_mono_ae (shape_integrable a) (integrable_const _)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact (shape_bounds a hu).2
  have hc : (∫ _u in Set.Ioo (0 : ℝ) 1, (1 : ℝ)) = 1 := by
    simp [Real.volume_Ioo]
  linarith

private lemma shape_strict {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    fDip b < fDip a := by
  have hp : ∀ u ∈ Set.Ioo (0 : ℝ) 1, shapeIntegrand a u < shapeIntegrand b u := by
    intro u hu
    have hd1 := shape_denom_pos a hu
    have hd2 := shape_denom_pos b hu
    have hu2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hab2 : 0 < b ^ 2 - a ^ 2 := by nlinarith
    have hprod := mul_pos (mul_pos hab2 (sq_pos_of_pos hu.1)) hu2
    unfold shapeIntegrand
    apply (div_lt_div_iff₀ hd1 hd2).2
    nlinarith only [hprod]
  let μ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hpos : 0 < ∫ u, (shapeIntegrand b u - shapeIntegrand a u) ∂μ := by
    have hi : Integrable (fun u => shapeIntegrand b u - shapeIntegrand a u) μ :=
      (shape_integrable b).sub (shape_integrable a)
    have hn : ∀ᵐ u ∂μ, 0 ≤ shapeIntegrand b u - shapeIntegrand a u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact (sub_pos.mpr (hp u hu)).le
    apply (integral_pos_iff_support_of_nonneg_ae hn hi).2
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆
        Function.support (fun u => shapeIntegrand b u - shapeIntegrand a u) := by
      intro u hu
      exact (sub_pos.mpr (hp u hu)).ne'
    have hm : 0 < μ (Set.Ioo (0 : ℝ) 1) := by
      simp [μ, Measure.restrict_apply, measurableSet_Ioo, Real.volume_Ioo]
    exact lt_of_lt_of_le hm (measure_mono hsub)
  rw [integral_sub (shape_integrable b) (shape_integrable a)] at hpos
  rw [shape_formula, shape_formula]
  linarith

private lemma exists_attractive_shape (P : PhysicalParams)
    (hg : 0 ≤ P.g) (hsup : 3 * P.g < P.Cdd) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ P.g / 2 - P.Cdd / 6 * fDip a < 0 := by
  have h0 : P.g / 2 - P.Cdd / 6 * fDip 0 < 0 := by
    rw [shape_zero]
    linarith
  have hc : Continuous (fun a => P.g / 2 - P.Cdd / 6 * fDip a) :=
    continuous_const.sub (continuous_const.mul shape_continuous)
  have he : ∀ᶠ a in 𝓝[>] (0 : ℝ), P.g / 2 - P.Cdd / 6 * fDip a < 0 :=
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds h0)
  have hlt : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < 1 :=
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a :=
    self_mem_nhdsWithin
  obtain ⟨a, ha, ha1, han⟩ :=
    (hpos.and (hlt.and he)).exists
  exact ⟨a, ha, ha1, han⟩

private lemma gaussian_mf (P : PhysicalParams) (V : TrapParams) (haxi : V.IsAxisym)
    {N x z : ℝ} (hN : 0 < N) (hx : 0 < x) (hz : 0 < z) :
    ∃ ψ : SigmaState3D,
      mass ψ.toH1State3D = N ∧
      kineticPerp P ψ.toH1State3D = P.hbar ^ 2 / (2 * P.mass) * N / x ^ 2 ∧
      energyMF P V ψ.toH1State3D =
        (P.hbar ^ 2 / (2 * P.mass) * N / x ^ 2 +
          P.hbar ^ 2 / (2 * P.mass) * N / (2 * z ^ 2)) +
        (P.mass / 2 * V.omegaX ^ 2 * N * x ^ 2 +
          P.mass / 2 * V.omegaZ ^ 2 * N * (z ^ 2 / 2)) +
        (P.g / 2 - P.Cdd / 6 * fDip (x / z)) *
          (N ^ 2 / ((2 * Real.pi) ^ ((3 : ℝ) / 2) * x ^ 2 * z)) := by
  obtain ⟨ψ, hψ, hgrad⟩ := gaussTrial_exists_sigmaState hN hx hz
  obtain ⟨hm, hkp, hkz, htp, htz, hr, _, hd⟩ :=
    gaussTrial_energy_evals P V haxi hN hx hz
  refine ⟨ψ, ?_, ?_, ?_⟩
  · change massFun ψ.psi = N
    rw [hψ, hm]
  · change kineticPerpFun P ψ.grad = _
    rw [hgrad, hkp]
  · change kineticPerpFun P ψ.grad + kineticZFun P ψ.grad +
      (trapPerpFun P V ψ.psi + trapZFun P V ψ.psi) +
      (P.g / 2 * rhoL2SqFun ψ.psi + dipolarEnergyFun P ψ.psi) = _
    rw [hψ, hgrad, hkp, hkz, htp, htz, hd, hr]
    ring

private lemma cubic_dominates (K W J M : ℝ) (hJ : J < 0) :
    ∃ l : ℝ, 0 < l ∧ K * l ^ 2 + W / l ^ 2 + J * l ^ 3 < M := by
  let l := max 1 ((K + |W| + |M| + 1) / (-J))
  have hl : 1 ≤ l := le_max_left _ _
  have hl0 : 0 < l := by linarith
  have hl2 : 1 ≤ l ^ 2 := by nlinarith
  have hJ' : 0 < -J := by linarith
  have hc : K + |W| + |M| + 1 ≤ l * (-J) :=
    (div_le_iff₀ hJ').1 (le_max_right _ _)
  have hW : W / l ^ 2 ≤ |W| := by
    apply (div_le_iff₀ (by positivity : 0 < l ^ 2)).2
    exact (le_abs_self W).trans (le_mul_of_one_le_right (abs_nonneg W) hl2)
  have hW' : |W| ≤ |W| * l ^ 2 :=
    le_mul_of_one_le_right (abs_nonneg W) hl2
  have hM : |M| ≤ |M| * l ^ 2 :=
    le_mul_of_one_le_right (abs_nonneg M) hl2
  have hmul := mul_le_mul_of_nonneg_right hc (sq_nonneg l)
  refine ⟨l, hl0, ?_⟩
  nlinarith only [hmul, hW, hW', hM, neg_le_abs M, hl2]

theorem theorem_2_a_unbounded_below_proof
    (P : PhysicalParams) (V : TrapParams) (haxi : V.IsAxisym)
    (hg : 0 ≤ P.g) (hsup : 3 * P.g < P.Cdd) (hmf : P.gammaQF = 0)
    (hwP : 0 < V.omegaX) (hwZ : 0 < V.omegaZ)
    (N : ℝ) (hN : 0 < N) :
    ∀ M : ℝ, ∃ ψ : SigmaState3D, mass ψ.toH1State3D = N ∧ energyMF P V ψ.toH1State3D < M := by
  intro M
  obtain ⟨a, ha, _, han⟩ := exists_attractive_shape P hg hsup
  let K := P.hbar ^ 2 / (2 * P.mass) * N * (1 + a ^ 2 / 2)
  let W := P.mass / 2 * N * (V.omegaX ^ 2 + V.omegaZ ^ 2 / (2 * a ^ 2))
  let J := (P.g / 2 - P.Cdd / 6 * fDip a) *
    (N ^ 2 * a / (2 * Real.pi) ^ ((3 : ℝ) / 2))
  have hJ : J < 0 := mul_neg_of_neg_of_pos han (by positivity)
  obtain ⟨l, hl, hM⟩ := cubic_dominates K W J M hJ
  obtain ⟨ψ, hm, _, he⟩ := gaussian_mf P V haxi hN
    (show 0 < l⁻¹ by positivity) (show 0 < l⁻¹ / a by positivity)
  refine ⟨ψ, hm, ?_⟩
  rw [he, show l⁻¹ / (l⁻¹ / a) = a by field_simp]
  have hmass := P.hmass
  have hpi := Real.pi_pos
  have hpow : 0 < (2 * Real.pi) ^ ((3 : ℝ) / 2) := by positivity
  apply lt_of_eq_of_lt _ hM
  dsimp [K, W, J]
  field_simp
  <;> ring

private lemma rpow_three_halves {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rcases hx.eq_or_lt with h | h
  · subst x
    rw [Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0)]
    simp
  · rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add h,
      Real.rpow_one, Real.sqrt_eq_rpow]

private lemma lengths_pos (P : PhysicalParams) (V : TrapParams)
    (hwP : 0 < V.omegaX) (hwZ : 0 < V.omegaZ) :
    0 < V.aPerp P ∧ 0 < V.aZ P ∧ 0 < V.kappa := by
  have hh := P.hhbar
  have hm := P.hmass
  unfold TrapParams.aPerp TrapParams.aZ TrapParams.kappa
  exact ⟨by positivity, by positivity, by positivity⟩

private lemma length_perp_sq (P : PhysicalParams) (V : TrapParams)
    (hwP : 0 < V.omegaX) :
    V.aPerp P ^ 2 = P.hbar / (P.mass * V.omegaX) := by
  have hh := P.hhbar
  have hm := P.hmass
  exact Real.sq_sqrt (by positivity)

private lemma length_z_sq (P : PhysicalParams) (V : TrapParams)
    (hwZ : 0 < V.omegaZ) :
    V.aZ P ^ 2 = P.hbar / (P.mass * V.omegaZ) := by
  have hh := P.hhbar
  have hm := P.hmass
  exact Real.sq_sqrt (by positivity)

private lemma length_ratio (P : PhysicalParams) (V : TrapParams)
    (hwP : 0 < V.omegaX) (hwZ : 0 < V.omegaZ) :
    V.aPerp P / V.aZ P = Real.sqrt V.kappa := by
  obtain ⟨hp, hz, hk⟩ := lengths_pos P V hwP hwZ
  have hh := P.hhbar
  have hm := P.hmass
  have hs : (V.aPerp P / V.aZ P) ^ 2 = (Real.sqrt V.kappa) ^ 2 := by
    rw [div_pow, length_perp_sq P V hwP, length_z_sq P V hwZ,
      Real.sq_sqrt hk.le]
    unfold TrapParams.kappa
    field_simp
  nlinarith [Real.sqrt_nonneg V.kappa, div_pos hp hz]

private lemma length_bar_z (P : PhysicalParams) (V : TrapParams) (haxi : V.IsAxisym)
    (hwP : 0 < V.omegaX) (hwZ : 0 < V.omegaZ) :
    0 < V.aBar P ∧ V.aZ P = V.aBar P * V.kappa ^ (-(1 : ℝ) / 3) := by
  have hh := P.hhbar
  have hm := P.hmass
  obtain ⟨_, hz, hk⟩ := lengths_pos P V hwP hwZ
  have hy : V.omegaX = V.omegaY := haxi
  have hwb : 0 < V.omegaBar := by
    unfold TrapParams.omegaBar
    rw [← hy]
    positivity
  have hb : 0 < V.aBar P := by
    unfold TrapParams.aBar
    positivity
  refine ⟨hb, ?_⟩
  have hw : V.omegaBar = V.omegaX * V.kappa ^ ((1 : ℝ) / 3) := by
    have he : V.omegaX * V.omegaY * V.omegaZ =
        V.omegaX ^ 3 * V.kappa := by
      rw [← hy]
      unfold TrapParams.kappa
      field_simp
      <;> ring
    unfold TrapParams.omegaBar
    rw [he, Real.mul_rpow (by positivity) hk.le]
    have hc : (V.omegaX ^ 3) ^ ((1 : ℝ) / 3) = V.omegaX := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hwP.le]
      norm_num
    rw [hc]
  have hbs : V.aBar P ^ 2 = P.hbar / (P.mass * V.omegaBar) :=
    Real.sq_sqrt (by positivity)
  have he : V.aBar P = V.aZ P * V.kappa ^ ((1 : ℝ) / 3) := by
    have hs : V.aBar P ^ 2 = (V.aZ P * V.kappa ^ ((1 : ℝ) / 3)) ^ 2 := by
      rw [hbs, hw, mul_pow, length_z_sq P V hwZ]
      have hwz : V.omegaZ = V.omegaX * V.kappa := by
        unfold TrapParams.kappa
        field_simp
      have hp : (V.kappa ^ ((1 : ℝ) / 3)) ^ 3 = V.kappa := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hk.le]
        norm_num
      have hk3 : 0 < V.kappa ^ ((1 : ℝ) / 3) := by positivity
      rw [hwz]
      field_simp
      <;> nlinarith [congrArg (fun x : ℝ => P.hbar * x) hp]
    have hpos : 0 < V.aZ P * V.kappa ^ ((1 : ℝ) / 3) := by positivity
    nlinarith
  rw [he, mul_assoc, ← Real.rpow_add hk]
  norm_num

private lemma length_bar_perp (P : PhysicalParams) (V : TrapParams) (haxi : V.IsAxisym)
    (hwP : 0 < V.omegaX) (hwZ : 0 < V.omegaZ) :
    V.aPerp P = V.aBar P * V.kappa ^ ((1 : ℝ) / 6) := by
  obtain ⟨_, hz, hk⟩ := lengths_pos P V hwP hwZ
  have hr := (div_eq_iff hz.ne').1 (length_ratio P V hwP hwZ)
  rw [hr, (length_bar_z P V haxi hwP hwZ).2, Real.sqrt_eq_rpow]
  calc
    _ = V.aBar P * (V.kappa ^ ((1 : ℝ) / 2) * V.kappa ^ (-(1 : ℝ) / 3)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hk]
      norm_num

private lemma interaction_gaussian (P : PhysicalParams) (V : TrapParams)
    (haxi : V.IsAxisym) {N x z : ℝ} (hN : 0 < N) (hx : 0 < x) (hz : 0 < z) :
    interactionEnergyFun P (gaussTrialFun N x z) =
      (P.g / 2 - P.Cdd / 6 * fDip (x / z)) *
        (N ^ 2 / ((2 * Real.pi) ^ ((3 : ℝ) / 2) * x ^ 2 * z)) := by
  obtain ⟨_, _, _, _, _, hr, _, hd⟩ := gaussTrial_energy_evals P V haxi hN hx hz
  unfold interactionEnergyFun contactEnergyFun
  rw [hd, hr]
  ring

private lemma eta_range (P : PhysicalParams) (hg : 0 ≤ P.g)
    (hsup : 3 * P.g < P.Cdd) :
    0 < P.Cdd ∧ 0 < etaStar P ∧ etaStar P < 1 := by
  have hc : 0 < P.Cdd := by linarith
  unfold etaStar alphaEff
  refine ⟨hc, div_pos (by linarith) hc, ?_⟩
  apply (div_lt_iff₀ hc).2
  linarith

private lemma aDD_pos (P : PhysicalParams) (hc : 0 < P.Cdd) : 0 < aDD P := by
  have hm := P.hmass
  have hh := P.hhbar
  unfold aDD
  positivity

private lemma axial_integrable (ψ : H1State3D) :
    Integrable (fun k : Vec3 => kHatZSq k * ‖rhoHat ψ k‖ ^ 2) volume := by
  have hi := (plancherel3_rho ψ).1
  have hm : Measurable kHatZSq := by
    have he : kHatZSq = fun k : Vec3 => (k 2) ^ 2 / rSq k := by
      funext k
      unfold kHatZSq
      split
      · next h => simp [h]
      · rfl
    rw [he]
    unfold rSq
    fun_prop
  refine hi.mono' (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards with k
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (kHatZSq_nonneg k) (sq_nonneg _))]
  exact mul_le_of_le_one_left (sq_nonneg _) (kHatZSq_le_one k)

private lemma interaction_cone (P : PhysicalParams) (hc : 0 < P.Cdd)
    (ψ : H1State3D) :
    interactionEnergy P ψ = -(P.Cdd / 2) * coneFunctional (etaStar P) ψ := by
  have hi := (plancherel3_rho ψ).1
  have hj := axial_integrable ψ
  have h1 :
      (∫ k : Vec3, (etaStar P - kHatZSq k) * ‖rhoHat ψ k‖ ^ 2) =
      etaStar P * (∫ k : Vec3, ‖rhoHat ψ k‖ ^ 2) -
        ∫ k : Vec3, kHatZSq k * ‖rhoHat ψ k‖ ^ 2 := by
    simp_rw [sub_mul]
    rw [integral_sub (hi.const_mul _) hj, integral_const_mul]
  have h2 :
      (∫ k : Vec3, (kHatZSq k - 1 / 3) * ‖rhoHat ψ k‖ ^ 2) =
      (∫ k : Vec3, kHatZSq k * ‖rhoHat ψ k‖ ^ 2) -
        (1 / 3) * ∫ k : Vec3, ‖rhoHat ψ k‖ ^ 2 := by
    simp_rw [sub_mul]
    rw [integral_sub hj (hi.const_mul _), integral_const_mul]
  change P.g / 2 * rhoL2Sq ψ +
      P.Cdd / 2 * ((∫ k : Vec3, (kHatZSq k - 1 / 3) * ‖rhoHat ψ k‖ ^ 2) /
        (2 * Real.pi) ^ 3) = _
  unfold coneFunctional
  rw [h1, h2, ← (plancherel3_rho ψ).2]
  unfold etaStar alphaEff
  have hpi := Real.pi_pos
  field_simp
  <;> ring

private lemma interaction_lower (P : PhysicalParams) (hg : 0 ≤ P.g)
    (hsup : 3 * P.g < P.Cdd) {Q : ℝ} (hQ : 0 < Q)
    (hHLS : LiebHLS2D) (hW : Weinstein2D Q) (ψ : H1State3D) :
    -(P.Cdd / 2) *
        (coneWeightEta (etaStar P) * constC2D Q * Real.sqrt (mass ψ) *
          gradPerpNormSq ψ ^ ((3 : ℝ) / 2)) ≤ interactionEnergy P ψ := by
  obtain ⟨hc, hη, hη'⟩ := eta_range P hg hsup
  rw [interaction_cone P hc ψ]
  have hb := ((lemma_0_a_axial_cone_proof hQ hHLS hW).2.2.1
    (etaStar P) hη hη').2 ψ
  exact mul_le_mul_of_nonpos_left hb (by linarith)

private lemma pancake_constant_pos (P : PhysicalParams) (hg : 0 ≤ P.g)
    (hsup : 3 * P.g < P.Cdd) {Q : ℝ} (hQ : 0 < Q)
    (hHLS : LiebHLS2D) (hW : Weinstein2D Q) :
    0 < pancakeB0 Q (etaStar P) := by
  obtain ⟨a, ha, _, han⟩ := exists_attractive_shape P hg hsup
  obtain ⟨ψ, hψ, _⟩ := gaussTrial_exists_sigmaState
    (show (0 : ℝ) < 1 by norm_num) ha (show (0 : ℝ) < 1 by norm_num)
  have hi : interactionEnergy P ψ.toH1State3D < 0 := by
    change interactionEnergyFun P ψ.psi < 0
    rw [hψ, interaction_gaussian P TrapParams.free (by rfl)
      (by norm_num : (0 : ℝ) < 1) ha (by norm_num : (0 : ℝ) < 1), div_one]
    exact mul_neg_of_neg_of_pos han (by positivity)
  have hb := interaction_lower P hg hsup hQ hHLS hW ψ.toH1State3D
  have hc := (eta_range P hg hsup).1
  have hweight : 0 < coneWeightEta (etaStar P) * constC2D Q := by
    by_contra hn
    have hn' := le_of_not_gt hn
    have hnon : coneWeightEta (etaStar P) * constC2D Q *
        Real.sqrt (mass ψ.toH1State3D) *
        gradPerpNormSq ψ.toH1State3D ^ ((3 : ℝ) / 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hn' (Real.sqrt_nonneg _))
        (Real.rpow_nonneg (gradPerpNormSq_nonneg _) _)
    have := mul_nonneg_of_nonpos_of_nonpos
      (show -(P.Cdd / 2) ≤ 0 by linarith) hnon
    linarith
  unfold pancakeB0
  rw [mul_assoc (12 * Real.sqrt 2 * Real.pi)]
  exact mul_pos (by positivity) hweight

private lemma perp_kinetic_formula (P : PhysicalParams) (ψ : H1State3D) :
    kineticPerp P ψ = P.hbar ^ 2 / (2 * P.mass) * gradPerpNormSq ψ := by
  unfold kineticPerp kineticPerpFun kineticJFun gradPerpNormSq gradNormSq
  ring

private lemma interaction_scaled_lower (P : PhysicalParams) (hg : 0 ≤ P.g)
    (hsup : 3 * P.g < P.Cdd) {Q : ℝ} (hQ : 0 < Q)
    (hHLS : LiebHLS2D) (hW : Weinstein2D Q)
    (V : TrapParams) (hwP : 0 < V.omegaX) (ψ : H1State3D) (hN : 0 < mass ψ) :
    let N := mass ψ
    let S := N * P.hbar * V.omegaX
    let D := N * aDD P / V.aPerp P
    let t := kineticPerp P ψ / S
    (-S * (pancakeB0 Q (etaStar P) * D) * t ^ ((3 : ℝ) / 2)) ≤
      interactionEnergy P ψ := by
  let N := mass ψ
  let S := N * P.hbar * V.omegaX
  let t := kineticPerp P ψ / S
  let a := V.aPerp P
  have hh := P.hhbar
  have hm := P.hmass
  have hN' : 0 < N := hN
  have hS : 0 < S := by unfold S; positivity
  have ha : 0 < a := by
    unfold a TrapParams.aPerp
    positivity
  have ht : 0 ≤ t := div_nonneg (kineticPerp_nonneg P ψ) hS.le
  have ha2 : a ^ 2 = P.hbar / (P.mass * V.omegaX) :=
    length_perp_sq P V hwP
  have hgrad : gradPerpNormSq ψ = 2 * (N * t) / a ^ 2 := by
    unfold t S
    rw [perp_kinetic_formula, ha2]
    field_simp
    <;> ring
  have hsqrt : Real.sqrt (gradPerpNormSq ψ) =
      Real.sqrt 2 * (Real.sqrt N * Real.sqrt t) / a := by
    rw [hgrad, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
      Real.sqrt_mul hN'.le, Real.sqrt_sq ha.le]
  have hS' : S = N * P.hbar ^ 2 / (a ^ 2 * P.mass) := by
    unfold S
    rw [ha2]
    field_simp
    <;> ring
  change -S * (pancakeB0 Q (etaStar P) * (N * aDD P / a)) *
    t ^ ((3 : ℝ) / 2) ≤ interactionEnergy P ψ
  apply le_trans _ (interaction_lower P hg hsup hQ hHLS hW ψ)
  apply le_of_eq
  rw [rpow_three_halves ht, rpow_three_halves (gradPerpNormSq_nonneg ψ),
    hsqrt, hgrad]
  change -S * (pancakeB0 Q (etaStar P) * (N * aDD P / a)) * (t * Real.sqrt t) =
    -(P.Cdd / 2) * (coneWeightEta (etaStar P) * constC2D Q * Real.sqrt N *
      (2 * (N * t) / a ^ 2 * (Real.sqrt 2 * (Real.sqrt N * Real.sqrt t) / a)))
  rw [hS']
  unfold pancakeB0 aDD
  have hpi := Real.pi_pos
  have hsN := Real.sq_sqrt hN'.le
  field_simp
  <;> ring_nf
  <;> rw [hsN]
  <;> ring

private noncomputable def coordMoment (ψ : SigmaState3D) (j : Fin 3) : ℝ :=
  ∫ r : Vec3, (r j) ^ 2 * rho ψ.toH1State3D r

private lemma coordMoment_integrable (ψ : SigmaState3D) (j : Fin 3) :
    Integrable (fun r : Vec3 => (r j) ^ 2 * rho ψ.toH1State3D r) volume := by
  have hi : Integrable (fun r : Vec3 => ‖(‖r‖ : ℂ) * ψ.psi r‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm ψ.memLp_r.aestronglyMeasurable).1 ψ.memLp_r
  have hm : Measurable (fun r : Vec3 => (r j) ^ 2) := by fun_prop
  refine hi.mono' (hm.aestronglyMeasurable.mul
    (rho_integrable ψ.toH1State3D).aestronglyMeasurable) ?_
  filter_upwards with r
  have hj : ‖r j‖ ≤ ‖r‖ := PiLp.norm_apply_le r j
  have hj2 : (r j) ^ 2 ≤ ‖r‖ ^ 2 := by
    rw [Real.norm_eq_abs] at hj
    nlinarith [sq_abs (r j), abs_nonneg (r j), norm_nonneg r]
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (sq_nonneg _) (rho_nonneg _ _))]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_norm, mul_pow]
  exact mul_le_mul_of_nonneg_right hj2 (rho_nonneg _ _)

private lemma coordMoment_nonneg (ψ : SigmaState3D) (j : Fin 3) :
    0 ≤ coordMoment ψ j := by
  apply integral_nonneg
  intro r
  exact mul_nonneg (sq_nonneg _) (rho_nonneg _ _)

private lemma test_translate_compact {g : Vec3 → ℂ} (hg : HasCompactSupport g)
    (h : Vec3) : HasCompactSupport (fun r => g (r - h)) := by
  have hk : IsCompact ((fun r : Vec3 => r + h) '' tsupport g) :=
    (show IsCompact (tsupport g) from hg).image
      (continuous_id.add continuous_const)
  apply hk.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hk.isClosed
  intro r hr
  exact ⟨r - h, subset_tsupport g hr, sub_add_cancel r h⟩

private lemma weak_pairing_deriv (ψ : SigmaState3D) (j : Fin 3)
    {g : Vec3 → ℂ} (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) (s : ℝ) :
    let e : Vec3 := EuclideanSpace.single j (1 : ℝ)
    HasDerivAt (fun x : ℝ => ∫ r : Vec3, ψ.psi r * g (r - x • e))
      (∫ r : Vec3, ψ.grad r j * g (r - s • e)) s := by
  let e : Vec3 := EuclideanSpace.single j (1 : ℝ)
  let F := fun (x : ℝ) (r : Vec3) => ψ.psi r * g (r - x • e)
  let F' := fun (x : ℝ) (r : Vec3) =>
    ψ.psi r * (-(fderiv ℝ g (r - x • e) e))
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hgc : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
  have hge : Continuous (fun r : Vec3 => fderiv ℝ g r e) :=
    hgc.clm_apply continuous_const
  have htest (x : ℝ) : ContDiff ℝ 1 (fun r : Vec3 => g (r - x • e)) :=
    hg.comp (contDiff_id.sub contDiff_const)
  have hFi (x : ℝ) : Integrable (F x) volume := by
    have hg2 : MemLp (fun r : Vec3 => g (r - x • e)) 2 volume :=
      (htest x).continuous.memLp_of_hasCompactSupport
        (test_translate_compact hs (x • e))
    exact ψ.memLp_psi.integrable_mul hg2
  have hFm : AEStronglyMeasurable (F' s) volume := by
    have hcont : Continuous (fun r : Vec3 => -(fderiv ℝ g (r - s • e) e)) :=
      (hge.comp (continuous_id.sub continuous_const)).neg
    exact ψ.memLp_psi.aestronglyMeasurable.mul hcont.aestronglyMeasurable
  let I := Set.Icc (s - 1) (s + 1)
  have hI : I ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  let K := (fun p : Vec3 × ℝ => p.1 + p.2 • e) '' (tsupport g ×ˢ I)
  have hK : IsCompact K := by
    have hk := (show IsCompact (tsupport g) from hs).prod
      (show IsCompact I from isCompact_Icc)
    exact hk.image (by fun_prop)
  obtain ⟨M, hM⟩ := (show IsCompact (tsupport g) from hs).exists_bound_of_continuousOn
    hge.continuousOn
  let B := fun r : Vec3 =>
    ‖ψ.psi r‖ ^ 2 + K.indicator (fun _ => M ^ 2) r
  have hBi : Integrable B volume := by
    have hi : Integrable (fun r : Vec3 => ‖ψ.psi r‖ ^ 2) volume :=
      rho_integrable ψ.toH1State3D
    have hk : Integrable (K.indicator (fun _ : Vec3 => M ^ 2)) volume := by
      apply (integrable_indicator_iff hK.measurableSet).2
      letI : IsFiniteMeasure (volume.restrict K) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
      exact integrable_const _
    exact hi.add hk
  have hbound : ∀ᵐ r ∂volume, ∀ x ∈ I, ‖F' x r‖ ≤ B r := by
    filter_upwards with r
    intro x hx
    by_cases hr : r - x • e ∈ tsupport g
    · have hrK : r ∈ K :=
        ⟨(r - x • e, x), ⟨hr, hx⟩, sub_add_cancel r (x • e)⟩
      unfold F' B
      rw [norm_mul, norm_neg, Set.indicator_of_mem hrK]
      have hm := mul_le_mul_of_nonneg_left (hM _ hr) (norm_nonneg (ψ.psi r))
      exact hm.trans (by nlinarith [sq_nonneg (‖ψ.psi r‖ - M)])
    · have hzero : g =ᶠ[𝓝 (r - x • e)] (fun _ => 0) := by
        have hopen : IsOpen (tsupport g)ᶜ := isClosed_closure.isOpen_compl
        filter_upwards [hopen.mem_nhds hr] with y hy
        exact not_ne_iff.mp (fun h => hy (subset_tsupport g h))
      have hd : fderiv ℝ g (r - x • e) = 0 := by
        rw [hzero.fderiv_eq]
        simp
      have he0 : fderiv ℝ g (r - x • e) e = 0 :=
        congrArg (fun L : Vec3 →L[ℝ] ℂ => L e) hd
      unfold F' B
      rw [he0, neg_zero, mul_zero, norm_zero]
      by_cases hrK : r ∈ K
      · rw [Set.indicator_of_mem hrK]
        exact add_nonneg (sq_nonneg _) (sq_nonneg M)
      · rw [Set.indicator_of_notMem hrK, add_zero]
        exact sq_nonneg _
  have hdiff : ∀ᵐ r ∂volume, ∀ x ∈ I,
      HasDerivAt (fun y => F y r) (F' x r) x := by
    filter_upwards with r
    intro x _
    have hp : HasDerivAt (fun y : ℝ => r - y • e) (-e) x := by
      simpa using ((hasDerivAt_id' x).smul_const e).const_sub r
    have hq : HasDerivAt (fun y : ℝ => g (r - y • e))
        (-(fderiv ℝ g (r - x • e) e)) x := by
      simpa only [Function.comp_def, map_neg] using
        (hgd (r - x • e)).hasFDerivAt.comp_hasDerivAt x hp
    exact hq.const_mul (ψ.psi r)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := F) (F' := F') (bound := B) hI
    (Eventually.of_forall fun x => (hFi x).aestronglyMeasurable)
    (hFi s) hFm hbound hBi hdiff).2
  have he (r : Vec3) :
      fderiv ℝ (fun y : Vec3 => g (y - s • e)) r e =
        fderiv ℝ g (r - s • e) e := by
    have hp : HasFDerivAt (fun y : Vec3 => y - s • e)
        (ContinuousLinearMap.id ℝ Vec3) r :=
      (hasFDerivAt_id (𝕜 := ℝ) r).sub_const _
    have hq := (hgd (r - s • e)).hasFDerivAt.comp r hp
    exact congrArg (fun L : Vec3 →L[ℝ] ℂ => L e) hq.fderiv
  have hw := ψ.weakDeriv j (fun r => g (r - s • e)) (htest s)
    (test_translate_compact hs (s • e))
  change (∫ r : Vec3, ψ.psi r *
    fderiv ℝ (fun y : Vec3 => g (y - s • e)) r e) =
    -(∫ r : Vec3, ψ.grad r j * g (r - s • e)) at hw
  simp_rw [he] at hw
  have hid : (∫ r, F' s r) = ∫ r : Vec3, ψ.grad r j * g (r - s • e) := by
    unfold F'
    simp_rw [mul_neg]
    rw [integral_neg, hw, neg_neg]
  rw [hid] at hd
  exact hd

private noncomputable def shiftL2 (u : Vec3 → ℂ) (hu : MemLp u 2 volume)
    (h : Vec3) : Lp (α := Vec3) ℂ 2 volume :=
  (hu.comp_measurePreserving (measurePreserving_add_right volume h)).toLp _

private lemma shiftL2_ae (u : Vec3 → ℂ) (hu : MemLp u 2 volume) (h : Vec3) :
    (shiftL2 u hu h : Vec3 → ℂ) =ᵐ[volume] fun r => u (r + h) := by
  exact (hu.comp_measurePreserving
    (measurePreserving_add_right volume h)).coeFn_toLp

private lemma l2_sq_as_integral (f : Lp (α := Vec3) ℂ 2 volume)
    {g : Vec3 → ℂ} (he : (f : Vec3 → ℂ) =ᵐ[volume] g) :
    ‖f‖ ^ 2 = ∫ r : Vec3, ‖g r‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he] with r hr
  rw [hr, real_inner_self_eq_norm_sq]

private lemma shiftL2_norm_sq (u : Vec3 → ℂ) (hu : MemLp u 2 volume) (h : Vec3) :
    ‖shiftL2 u hu h‖ ^ 2 = ∫ r : Vec3, ‖u r‖ ^ 2 := by
  rw [l2_sq_as_integral _ (shiftL2_ae u hu h)]
  exact integral_add_right_eq_self (fun r => ‖u r‖ ^ 2) h

private lemma translated_inner_eq (u : Vec3 → ℂ) (hu : MemLp u 2 volume)
    (f : Lp (α := Vec3) ℂ 2 volume) {g : Vec3 → ℂ}
    (hfg : (f : Vec3 → ℂ) =ᵐ[volume] g) (h : Vec3) :
    (∫ r : Vec3, u r * star (g (r - h))) = inner ℂ f (shiftL2 u hu h) := by
  rw [← integral_add_right_eq_self (fun r : Vec3 => u r * star (g (r - h))) h,
    L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hfg, shiftL2_ae u hu h] with r hr hr'
  rw [hr, hr', add_sub_cancel_right]
  rfl

private lemma weak_translation_bound (ψ : SigmaState3D) (j : Fin 3)
    {t : ℝ} (ht : 0 < t) :
    let h : Vec3 := t • EuclideanSpace.single j (1 : ℝ)
    Integrable (fun r : Vec3 => ‖ψ.psi (r + h) - ψ.psi r‖ ^ 2) volume ∧
      (∫ r : Vec3, ‖ψ.psi (r + h) - ψ.psi r‖ ^ 2) ≤
        t ^ 2 * gradNormSq ψ.toH1State3D j := by
  let e : Vec3 := EuclideanSpace.single j (1 : ℝ)
  let U := fun x : ℝ => shiftL2 ψ.psi ψ.memLp_psi (x • e)
  let w := fun r : Vec3 => ψ.grad r j
  have hw : MemLp w 2 volume := ψ.memLp_grad j
  let D := U t - U 0
  let G := Real.sqrt (gradNormSq ψ.toH1State3D j)
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hG2 : G ^ 2 = gradNormSq ψ.toH1State3D j :=
    Real.sq_sqrt (gradNormSq_nonneg _ _)
  have hshift (x : ℝ) : ‖shiftL2 w hw (x • e)‖ = G := by
    have hsq : ‖shiftL2 w hw (x • e)‖ ^ 2 = gradNormSq ψ.toH1State3D j :=
      shiftL2_norm_sq w hw (x • e)
    nlinarith [norm_nonneg (shiftL2 w hw (x • e))]
  have hD : (D : Vec3 → ℂ) =ᵐ[volume]
      fun r => ψ.psi (r + t • e) - ψ.psi r := by
    filter_upwards [Lp.coeFn_sub (U t) (U 0),
      shiftL2_ae ψ.psi ψ.memLp_psi (t • e),
      shiftL2_ae ψ.psi ψ.memLp_psi ((0 : ℝ) • e)] with r hr hr1 hr2
    change D r = U t r - U 0 r at hr
    change U t r = ψ.psi (r + t • e) at hr1
    change U 0 r = ψ.psi (r + (0 : ℝ) • e) at hr2
    rw [hr, hr1, hr2, zero_smul, add_zero]
  have hi : MemLp (fun r : Vec3 => ψ.psi (r + t • e) - ψ.psi r) 2 volume :=
    (Lp.memLp D).ae_eq hD
  have hclosed : IsClosed {f : Lp (α := Vec3) ℂ 2 volume |
      (inner ℂ f D).re ≤ t * (‖f‖ * G)} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hdense := Lp.dense_hasCompactSupport_contDiff
    (F := ℂ) (μ := (volume : Measure Vec3)) (p := 2) (by norm_num)
  have hdual : (inner ℂ D D).re ≤ t * (‖D‖ * G) := by
    refine closure_minimal ?_ hclosed (hdense D)
    rintro f ⟨g, hfg, hs, hg⟩
    change (inner ℂ f D).re ≤ t * (‖f‖ * G)
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
    have hgstar : ContDiff ℝ 1 (fun r => star (g r)) :=
      Complex.conjCLE.toContinuousLinearMap.contDiff.comp hg1
    have hsstar : HasCompactSupport (fun r => star (g r)) := by
      apply hs.mono
      intro r hr
      change star (g r) ≠ 0 at hr
      change g r ≠ 0
      exact fun h => hr (by rw [h, star_zero])
    let F := fun x : ℝ => ∫ r : Vec3, ψ.psi r * star (g (r - x • e))
    let J := fun x : ℝ => ∫ r : Vec3, w r * star (g (r - x • e))
    have hF (x : ℝ) : F x = inner ℂ f (U x) :=
      translated_inner_eq ψ.psi ψ.memLp_psi f hfg (x • e)
    have hJ (x : ℝ) : J x = inner ℂ f (shiftL2 w hw (x • e)) :=
      translated_inner_eq w hw f hfg (x • e)
    have hder (x : ℝ) : HasDerivAt (fun y => (F y).re) (J x).re x := by
      have hd : HasDerivAt F (J x) x :=
        weak_pairing_deriv ψ j hgstar hsstar x
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd
    have hcont : ContinuousOn (fun x => (F x).re) (Set.Icc 0 t) :=
      fun x _ => (hder x).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ (fun x => (F x).re) (Set.Ioo 0 t) :=
      fun x _ => (hder x).differentiableAt.differentiableWithinAt
    obtain ⟨x, _, he⟩ := exists_deriv_eq_slope (fun y => (F y).re) ht hcont hdiff
    have hle : (J x).re ≤ ‖f‖ * G := by
      apply (Complex.re_le_norm _).trans
      rw [hJ]
      exact (norm_inner_le_norm _ _).trans_eq (by rw [hshift])
    rw [← (hder x).deriv, he, sub_zero, div_le_iff₀ ht, hF, hF] at hle
    unfold D
    rw [inner_sub_right, Complex.sub_re]
    exact hle.trans_eq (mul_comm _ _)
  have hself : (inner ℂ D D).re = ‖D‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) D
  have hn : ‖D‖ ≤ t * G := by
    rw [hself] at hdual
    nlinarith [norm_nonneg D, mul_nonneg ht.le hG]
  have hs := pow_le_pow_left₀ (norm_nonneg D) hn 2
  rw [l2_sq_as_integral D hD, mul_pow, hG2] at hs
  exact ⟨(memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).1 hi, hs⟩

private lemma coordinate_difference_algebra {a b t x u v d : ℝ}
    (hab : 0 ≤ a * b) (hd : (u - v) ^ 2 ≤ d) :
    a * b * t ^ 2 * (u ^ 2 + v ^ 2) + 2 * a * b * t * (x * u ^ 2) ≤
      (2 * a ^ 2 + a * b * t ^ 2) * d +
        b ^ 2 * t ^ 2 * (x ^ 2 * u ^ 2 + (x + t) ^ 2 * v ^ 2) +
        2 * a * b * t * ((x + t) * v ^ 2) := by
  have hc : 0 ≤ 2 * a ^ 2 + a * b * t ^ 2 :=
    add_nonneg (by positivity) (mul_nonneg hab (sq_nonneg _))
  have hmul := mul_le_mul_of_nonneg_left hd hc
  nlinarith only [hmul, sq_nonneg (a * (u - v) - b * t * x * u),
    sq_nonneg (a * (u - v) - b * t * (x + t) * v)]

private lemma weak_coordinate_square (ψ : SigmaState3D) (j : Fin 3) (a b : ℝ) :
    a * b * mass ψ.toH1State3D ≤
      a ^ 2 * gradNormSq ψ.toH1State3D j + b ^ 2 * coordMoment ψ j := by
  rcases le_total (a * b) 0 with hab | hab
  · exact (mul_nonpos_of_nonpos_of_nonneg hab (mass_nonneg _)).trans
      (add_nonneg (mul_nonneg (sq_nonneg _) (gradNormSq_nonneg _ _))
        (mul_nonneg (sq_nonneg _) (coordMoment_nonneg _ _)))
  let U := rho ψ.toH1State3D
  let X := fun r : Vec3 => r j * U r
  let Y := fun r : Vec3 => (r j) ^ 2 * U r
  have hu : Integrable U volume := rho_integrable _
  have hy : Integrable Y volume := coordMoment_integrable ψ j
  have hx : Integrable X volume := by
    have hm : Measurable (fun r : Vec3 => r j) := by fun_prop
    refine (hy.add hu).mono'
      (hm.aestronglyMeasurable.mul hu.aestronglyMeasurable) ?_
    filter_upwards with r
    have hr : 0 ≤ U r := rho_nonneg _ _
    have hle : |r j| ≤ (r j) ^ 2 + 1 := by
      nlinarith [sq_nonneg (|r j| - 1), sq_abs (r j)]
    change ‖r j * U r‖ ≤ (r j) ^ 2 * U r + U r
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hr]
    nlinarith only [mul_le_mul_of_nonneg_right hle hr]
  let G := gradNormSq ψ.toH1State3D j
  let F := fun t : ℝ =>
    (a ^ 2 + a * b * t ^ 2 / 2) * G + b ^ 2 * coordMoment ψ j
  have hbound : ∀ t : ℝ, 0 < t → a * b * mass ψ.toH1State3D ≤ F t := by
    intro t ht
    let h : Vec3 := t • EuclideanSpace.single j (1 : ℝ)
    let tr := fun (f : Vec3 → ℝ) (r : Vec3) => f (r + h)
    let D := fun r : Vec3 => ‖ψ.psi (r + h) - ψ.psi r‖ ^ 2
    have hmp : MeasurePreserving (fun r : Vec3 => r + h) volume volume :=
      measurePreserving_add_right volume h
    have htr (f : Vec3 → ℝ) (hf : Integrable f volume) :
        Integrable (tr f) volume := by
      have hf' : Integrable f (Measure.map (fun r : Vec3 => r + h) volume) := by
        rw [hmp.map_eq]
        exact hf
      exact (integrable_map_measure hf'.aestronglyMeasurable
        hmp.measurable.aemeasurable).1 hf'
    have he (f : Vec3 → ℝ) : (∫ r, tr f r) = ∫ r, f r := by
      exact integral_add_right_eq_self f h
    obtain ⟨hd, hd'⟩ := weak_translation_bound ψ j ht
    change Integrable D volume at hd
    change (∫ r, D r) ≤ t ^ 2 * G at hd'
    have htu := htr U hu
    have htx := htr X hx
    have hty := htr Y hy
    have hpoint : ∀ r : Vec3,
        a * b * t ^ 2 * (U r + tr U r) + 2 * a * b * t * X r ≤
          (2 * a ^ 2 + a * b * t ^ 2) * D r +
            b ^ 2 * t ^ 2 * (Y r + tr Y r) + 2 * a * b * t * tr X r := by
      intro r
      have hj : (r + h) j = r j + t := by
        simp [h, EuclideanSpace.single]
      have hnorm : (‖ψ.psi r‖ - ‖ψ.psi (r + h)‖) ^ 2 ≤ D r := by
        have hk := abs_norm_sub_norm_le (ψ.psi r) (ψ.psi (r + h))
        rw [norm_sub_rev] at hk
        unfold D
        nlinarith [sq_abs (‖ψ.psi r‖ - ‖ψ.psi (r + h)‖),
          abs_nonneg (‖ψ.psi r‖ - ‖ψ.psi (r + h)‖),
          norm_nonneg (ψ.psi (r + h) - ψ.psi r)]
      dsimp only [tr, X, Y, U, rho, rhoFun]
      rw [hj]
      exact coordinate_difference_algebra hab hnorm
    have plus {f g : Vec3 → ℝ} (hf : Integrable f volume)
        (hg : Integrable g volume) :
        Integrable (fun r => f r + g r) volume := hf.add hg
    have hi := integral_mono
      (plus ((plus hu htu).const_mul (a * b * t ^ 2))
        (hx.const_mul (2 * a * b * t)))
      (plus (plus (hd.const_mul (2 * a ^ 2 + a * b * t ^ 2))
        ((plus hy hty).const_mul (b ^ 2 * t ^ 2)))
          (htx.const_mul (2 * a * b * t))) hpoint
    rw [integral_add ((plus hu htu).const_mul _) (hx.const_mul _),
      integral_add (plus (hd.const_mul _) ((plus hy hty).const_mul _))
        (htx.const_mul _),
      integral_add (hd.const_mul _) ((plus hy hty).const_mul _)] at hi
    simp only [integral_const_mul, integral_add hu htu, integral_add hy hty,
      he U, he X, he Y] at hi
    have hc : 0 ≤ 2 * a ^ 2 + a * b * t ^ 2 :=
      add_nonneg (by positivity) (mul_nonneg hab (sq_nonneg _))
    have hmul := mul_le_mul_of_nonneg_left hd' hc
    change a * b * (∫ r, U r) ≤
      (a ^ 2 + a * b * t ^ 2 / 2) * G + b ^ 2 * (∫ r, Y r)
    apply le_of_mul_le_mul_left _ (show 0 < 2 * t ^ 2 by positivity)
    linarith only [hi, hmul]
  have hcont : Continuous F := by
    unfold F
    fun_prop
  have hlim : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (F 0)) :=
    hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hzero := ge_of_tendsto hlim (hpos.mono fun t ht => hbound t ht)
  simpa [F, G] using hzero

private lemma trap_perp_moment (P : PhysicalParams) (V : TrapParams)
    (haxi : V.IsAxisym) (ψ : SigmaState3D) :
    trapPerp P V ψ.toH1State3D =
      P.mass / 2 * V.omegaX ^ 2 * (coordMoment ψ 0 + coordMoment ψ 1) := by
  have hy : V.omegaX = V.omegaY := haxi
  change P.mass / 2 *
    (∫ r : Vec3, (V.omegaX ^ 2 * (r 0) ^ 2 + V.omegaY ^ 2 * (r 1) ^ 2) *
      rho ψ.toH1State3D r) = _
  rw [← hy]
  simp_rw [add_mul, mul_assoc]
  rw [integral_add ((coordMoment_integrable ψ 0).const_mul _)
    ((coordMoment_integrable ψ 1).const_mul _), integral_const_mul, integral_const_mul]
  unfold coordMoment
  ring

private lemma axial_oscillator (P : PhysicalParams) (V : TrapParams)
    (ψ : SigmaState3D) :
    (1 / 2) * mass ψ.toH1State3D * P.hbar * V.omegaZ ≤
      kineticZ P ψ.toH1State3D + trapZ P V ψ.toH1State3D := by
  have hm := P.hmass
  have h := weak_coordinate_square ψ 2 P.hbar (P.mass * V.omegaZ)
  change _ ≤ P.hbar ^ 2 / (2 * P.mass) * gradNormSq ψ.toH1State3D 2 +
    P.mass / 2 * V.omegaZ ^ 2 * coordMoment ψ 2
  field_simp
  <;> nlinarith only [h]

private lemma radial_oscillator (P : PhysicalParams) (V : TrapParams)
    (haxi : V.IsAxisym) (ψ : SigmaState3D) (s : ℝ) :
    s * (mass ψ.toH1State3D * P.hbar * V.omegaX) ≤
      s ^ 2 * kineticPerp P ψ.toH1State3D + trapPerp P V ψ.toH1State3D := by
  have hm := P.hmass
  have h0 := weak_coordinate_square ψ 0 (s * P.hbar) (P.mass * V.omegaX)
  have h1 := weak_coordinate_square ψ 1 (s * P.hbar) (P.mass * V.omegaX)
  rw [perp_kinetic_formula, trap_perp_moment P V haxi]
  unfold gradPerpNormSq
  field_simp
  <;> nlinarith only [h0, h1]

private lemma radial_uncertainty (P : PhysicalParams) (V : TrapParams)
    (haxi : V.IsAxisym) (hwP : 0 < V.omegaX)
    (ψ : SigmaState3D) (hN : 0 < mass ψ.toH1State3D)
    (hT : 0 < kineticPerp P ψ.toH1State3D) :
    let S := mass ψ.toH1State3D * P.hbar * V.omegaX
    S * (1 / (4 * (kineticPerp P ψ.toH1State3D / S))) ≤
      trapPerp P V ψ.toH1State3D := by
  let S := mass ψ.toH1State3D * P.hbar * V.omegaX
  let T := kineticPerp P ψ.toH1State3D
  have hh := P.hhbar
  have hS : 0 < S := by unfold S; positivity
  have hT' : 0 < T := hT
  have h := radial_oscillator P V haxi ψ (S / (2 * T))
  change S / (2 * T) * S ≤ (S / (2 * T)) ^ 2 * T +
    trapPerp P V ψ.toH1State3D at h
  change S * (1 / (4 * (T / S))) ≤ _
  have he : S * (1 / (4 * (T / S))) =
      S / (2 * T) * S - (S / (2 * T)) ^ 2 * T := by
    field_simp
    <;> ring
  rw [he]
  linarith

private lemma pancake_barrier (P : PhysicalParams) (hg : 0 ≤ P.g)
    (hsup : 3 * P.g < P.Cdd) {Q : ℝ} (hQ : 0 < Q)
    (hHLS : LiebHLS2D) (hW : Weinstein2D Q)
    (V : TrapParams) (haxi : V.IsAxisym) (hwP : 0 < V.omegaX)
    (ψ : SigmaState3D) (hN : 0 < mass ψ.toH1State3D)
    (hT : 0 < kineticPerp P ψ.toH1State3D) :
    let N := mass ψ.toH1State3D
    let S := N * P.hbar * V.omegaX
    let t := kineticPerp P ψ.toH1State3D / S
    pancakeBarrierF (pancakeB0 Q (etaStar P) * (N * aDD P / V.aPerp P)) t ≤
      (energyMF P V ψ.toH1State3D - 1 / 2 * N * P.hbar * V.omegaZ) / S := by
  let N := mass ψ.toH1State3D
  let S := N * P.hbar * V.omegaX
  let T := kineticPerp P ψ.toH1State3D
  let t := T / S
  let c := pancakeB0 Q (etaStar P) * (N * aDD P / V.aPerp P)
  have hh := P.hhbar
  have hS : 0 < S := by unfold S N; positivity
  have hz := axial_oscillator P V ψ
  have hr := radial_uncertainty P V haxi hwP ψ hN hT
  have hi := interaction_scaled_lower P hg hsup hQ hHLS hW V hwP
    ψ.toH1State3D hN
  change S * (1 / (4 * t)) ≤ trapPerp P V ψ.toH1State3D at hr
  change -S * c * t ^ ((3 : ℝ) / 2) ≤ interactionEnergy P ψ.toH1State3D at hi
  change pancakeBarrierF c t ≤
    (energyMF P V ψ.toH1State3D - 1 / 2 * N * P.hbar * V.omegaZ) / S
  apply (le_div_iff₀ hS).2
  have ht : t * S = T := div_mul_cancel₀ _ hS.ne'
  change (t + 1 / (4 * t) - c * t ^ ((3 : ℝ) / 2)) * S ≤
    T + kineticZ P ψ.toH1State3D +
      (trapPerp P V ψ.toH1State3D + trapZ P V ψ.toH1State3D) +
      interactionEnergy P ψ.toH1State3D - 1 / 2 * N * P.hbar * V.omegaZ
  change 1 / 2 * N * P.hbar * V.omegaZ ≤ _ at hz
  linarith only [hz, hr, hi, ht]

private noncomputable def trapMoment (V : TrapParams) (ψ : SigmaState3D) : ℝ :=
  ∫ r : Vec3,
    (V.omegaX ^ 2 * (r 0) ^ 2 + V.omegaY ^ 2 * (r 1) ^ 2 + V.omegaZ ^ 2 * (r 2) ^ 2) *
      rho ψ.toH1State3D r

private lemma trapMoment_nonneg (V : TrapParams) (ψ : SigmaState3D) :
    0 ≤ trapMoment V ψ := by
  apply integral_nonneg
  intro r
  exact mul_nonneg (by positivity) (rho_nonneg _ _)

private lemma trapMoment_formula (P : PhysicalParams) (V : TrapParams)
    (ψ : SigmaState3D) :
    trapEnergy P V ψ.toH1State3D = P.mass / 2 * trapMoment V ψ := by
  have hi0 := (coordMoment_integrable ψ 0).const_mul (V.omegaX ^ 2)
  have hi1 := (coordMoment_integrable ψ 1).const_mul (V.omegaY ^ 2)
  have hi2 := (coordMoment_integrable ψ 2).const_mul (V.omegaZ ^ 2)
  have hip : Integrable (fun r : Vec3 =>
      (V.omegaX ^ 2 * (r 0) ^ 2 + V.omegaY ^ 2 * (r 1) ^ 2) *
        rho ψ.toH1State3D r) volume := by
    simp_rw [add_mul, mul_assoc]
    exact hi0.add hi1
  unfold trapMoment
  simp_rw [add_mul (V.omegaX ^ 2 * _ + V.omegaY ^ 2 * _) (V.omegaZ ^ 2 * _),
    mul_assoc (V.omegaZ ^ 2)]
  rw [integral_add hip hi2, integral_const_mul]
  change P.mass / 2 *
    (∫ r : Vec3, (V.omegaX ^ 2 * (r 0) ^ 2 + V.omegaY ^ 2 * (r 1) ^ 2) *
      rho ψ.toH1State3D r) +
    P.mass / 2 * V.omegaZ ^ 2 * (∫ r : Vec3, (r 2) ^ 2 * rho ψ.toH1State3D r) = _
  ring

private lemma energy_decomposition (P : PhysicalParams) (V : TrapParams)
    (ψ : SigmaState3D) :
    energyMF P V ψ.toH1State3D =
      P.hbar ^ 2 / (2 * P.mass) * gradPerpNormSq ψ.toH1State3D +
      P.hbar ^ 2 / (2 * P.mass) * gradNormSq ψ.toH1State3D 2 +
      P.mass / 2 * trapMoment V ψ + interactionEnergy P ψ.toH1State3D := by
  unfold energyMF
  rw [trapMoment_formula]
  change kineticPerp P ψ.toH1State3D + kineticZ P ψ.toH1State3D + _ + _ = _
  rw [perp_kinetic_formula]
  rfl

private lemma norm_power_error (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ z w : ℂ,
      |‖z‖ ^ p - ‖w‖ ^ p| ≤ ε * ‖w‖ ^ p + C * ‖z - w‖ ^ p := by
  have hc : ContinuousAt (fun x : ℝ => x ^ p) 1 := by fun_prop
  obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousAt_iff.mp hc ε hε
  let C := (1 + 1 / δ) ^ p + (1 / δ) ^ p
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, fun z w => ?_⟩
  by_cases h : ‖z - w‖ < δ * ‖w‖
  · have hw : 0 < ‖w‖ := by
      by_contra hn
      have hw0 := le_of_not_gt hn
      have := mul_nonpos_of_nonneg_of_nonpos hδ.le hw0
      linarith [norm_nonneg (z - w)]
    have hr : dist (‖z‖ / ‖w‖) 1 < δ := by
      rw [Real.dist_eq, div_sub_one hw.ne', abs_div, abs_of_pos hw]
      exact (div_lt_iff₀ hw).2 ((abs_norm_sub_norm_le z w).trans_lt h)
    have hs := hsmall hr
    simp only [Real.dist_eq, one_pow, div_pow] at hs
    have hwp : 0 < ‖w‖ ^ p := by positivity
    rw [div_sub_one hwp.ne', abs_div, abs_of_pos hwp,
      div_lt_iff₀ hwp] at hs
    exact hs.le.trans (le_add_of_nonneg_right (by positivity))
  · have hw : ‖w‖ ≤ 1 / δ * ‖z - w‖ := by
      have h' := le_of_not_gt h
      rw [one_div, inv_mul_eq_div]
      exact (le_div_iff₀ hδ).2 (by linarith)
    have hz : ‖z‖ ≤ (1 + 1 / δ) * ‖z - w‖ := by
      have htri := norm_sub_norm_le z w
      linarith
    have hzp := pow_le_pow_left₀ (norm_nonneg _) hz p
    have hwp := pow_le_pow_left₀ (norm_nonneg _) hw p
    rw [mul_pow] at hzp hwp
    unfold C
    rw [add_mul]
    have hεw : 0 ≤ ε * ‖w‖ ^ p := by positivity
    have hz0 : 0 ≤ ‖z‖ ^ p := by positivity
    have hw0 : 0 ≤ ‖w‖ ^ p := by positivity
    apply abs_le.mpr
    constructor <;> linarith

private lemma norm_power_difference_integrable {f g : Vec3 → ℂ} {p : ℕ}
    (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume)
    (hi : Integrable (fun r => ‖f r‖ ^ p) volume)
    (hj : Integrable (fun r => ‖g r‖ ^ p) volume) :
    Integrable (fun r => ‖f r - g r‖ ^ p) volume := by
  have hc : Continuous (fun z : ℂ => ‖z‖ ^ p) := by fun_prop
  refine ((hi.add hj).const_mul ((2 : ℝ) ^ p)).mono'
    (hc.comp_aestronglyMeasurable (hf.sub hg)) ?_
  filter_upwards with r
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖f r - g r‖ ^ p)]
  have h := norm_sub_le (f r) (g r)
  rcases le_total ‖f r‖ ‖g r‖ with hfg | hgf
  · have hp := pow_le_pow_left₀ (norm_nonneg (f r - g r))
      (show ‖f r - g r‖ ≤ 2 * ‖g r‖ by linarith) p
    rw [mul_pow] at hp
    exact hp.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (by positivity)) (by positivity))
  · have hp := pow_le_pow_left₀ (norm_nonneg (f r - g r))
      (show ‖f r - g r‖ ≤ 2 * ‖f r‖ by linarith) p
    rw [mul_pow] at hp
    exact hp.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) (by positivity))

private lemma power_l1_convergence (u : ℕ → SigmaState3D) (v : SigmaState3D)
    (p : ℕ)
    (hi : ∀ ψ : H1State3D, Integrable (fun r => ‖ψ.psi r‖ ^ p) volume)
    (h : Tendsto (fun n => ∫ r : Vec3, ‖(u n).psi r - v.psi r‖ ^ p)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ r : Vec3, |‖(u n).psi r‖ ^ p - ‖v.psi r‖ ^ p|)
      atTop (𝓝 0) := by
  let A := ∫ r : Vec3, ‖v.psi r‖ ^ p
  have hA : 0 ≤ A := integral_nonneg fun r => by positivity
  rw [tendsto_order]
  constructor
  · intro a ha
    exact Eventually.of_forall fun n =>
      ha.trans_le (integral_nonneg fun r => abs_nonneg _)
  · intro b hb
    let ε := b / (2 * (A + 1))
    have hε : 0 < ε := by unfold ε; positivity
    have heq : ε * (2 * (A + 1)) = b :=
      div_mul_cancel₀ _ (by positivity)
    have hεA : ε * A < b / 2 := by linarith
    obtain ⟨C, hC, hpoint⟩ := norm_power_error p hε
    have hlim : Tendsto
        (fun n => C * (∫ r : Vec3, ‖(u n).psi r - v.psi r‖ ^ p))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul h
    filter_upwards [hlim.eventually
      (gt_mem_nhds (show (0 : ℝ) < b / 2 by positivity))] with n hn
    have hu := hi (u n).toH1State3D
    have hv := hi v.toH1State3D
    have hd := norm_power_difference_integrable
      (u n).memLp_psi.aestronglyMeasurable v.memLp_psi.aestronglyMeasurable hu hv
    have hle := integral_mono (hu.sub hv).abs
      ((hv.const_mul ε).add (hd.const_mul C))
      (fun r => hpoint ((u n).psi r) (v.psi r))
    simp only [Pi.add_apply, Pi.sub_apply] at hle
    rw [integral_add (hv.const_mul _) (hd.const_mul _),
      integral_const_mul, integral_const_mul] at hle
    change ε * (∫ r : Vec3, ‖v.psi r‖ ^ p) < b / 2 at hεA
    exact hle.trans_lt (by linarith)

private lemma integral_limit_majorant {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℕ → Vec3 → E} {g : Vec3 → E} {d : ℕ → Vec3 → ℝ}
    (hf : ∀ n, Integrable (f n) volume) (hg : Integrable g volume)
    (hd : ∀ n, Integrable (d n) volume)
    (hle : ∀ n r, ‖f n r - g r‖ ≤ d n r)
    (hlim : Tendsto (fun n => ∫ r, d n r) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ r, f n r) atTop (𝓝 (∫ r, g r)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn
  rw [dist_eq_norm, ← integral_sub (hf n) hg]
  exact lt_of_le_of_lt ((norm_integral_le_integral_norm _).trans
    (integral_mono ((hf n).sub hg).norm (hd n) (hle n))) hn

private lemma integral_limit_abs {f : ℕ → Vec3 → ℝ} {g : Vec3 → ℝ}
    (hf : ∀ n, Integrable (f n) volume) (hg : Integrable g volume)
    (hlim : Tendsto (fun n => ∫ r, |f n r - g r|) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ r, f n r) atTop (𝓝 (∫ r, g r)) := by
  exact integral_limit_majorant hf hg (fun n => ((hf n).sub hg).abs)
    (fun n r => (Real.norm_eq_abs _).le) hlim

private lemma density_fourier_pointwise (u : ℕ → SigmaState3D) (v : SigmaState3D)
    (h : Tendsto (fun n => ∫ r : Vec3,
      |rho (u n).toH1State3D r - rho v.toH1State3D r|) atTop (𝓝 0))
    (k : Vec3) :
    Tendsto (fun n => rhoHat (u n).toH1State3D k) atTop
      (𝓝 (rhoHat v.toH1State3D k)) := by
  let χ := fun r : Vec3 => Complex.exp (-Complex.I * ((inner ℝ k r : ℝ) : ℂ))
  have hχ : Continuous χ := by
    unfold χ
    fun_prop
  have hn : ∀ r, ‖χ r‖ = 1 := by
    intro r
    simp [χ, Complex.norm_exp]
  let F := fun (ψ : H1State3D) (r : Vec3) => χ r * (rho ψ r : ℂ)
  have hi (ψ : H1State3D) : Integrable (F ψ) volume := by
    have hr := rho_integrable ψ
    have hm := Complex.continuous_ofReal.comp_aestronglyMeasurable
      hr.aestronglyMeasurable
    refine hr.mono' (hχ.aestronglyMeasurable.mul hm) ?_
    filter_upwards with r
    simp [F, hn, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (rho_nonneg ψ r)]
  change Tendsto (fun n => ∫ r, F (u n).toH1State3D r) atTop
    (𝓝 (∫ r, F v.toH1State3D r))
  refine integral_limit_majorant (fun n => hi (u n).toH1State3D)
    (hi v.toH1State3D)
    (fun n => ((rho_integrable (u n).toH1State3D).sub
      (rho_integrable v.toH1State3D)).abs) ?_ h
  intro n r
  unfold F
  rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, hn, one_mul,
    Complex.norm_real, Real.norm_eq_abs, Pi.sub_apply]

private lemma nonnegative_l1_of_integral_limit {f : ℕ → Vec3 → ℝ} {g : Vec3 → ℝ}
    (hf : ∀ n, Integrable (f n) volume) (hg : Integrable g volume)
    (hf0 : ∀ n r, 0 ≤ f n r) (hg0 : ∀ r, 0 ≤ g r)
    (hpt : ∀ r, Tendsto (fun n => f n r) atTop (𝓝 (g r)))
    (hlim : Tendsto (fun n => ∫ r, f n r) atTop (𝓝 (∫ r, g r))) :
    Tendsto (fun n => ∫ r, |f n r - g r|) atTop (𝓝 0) := by
  let m := fun n r => min (f n r) (g r)
  have hm (n : ℕ) : AEStronglyMeasurable (m n) volume := by
    have hc : Continuous (fun p : ℝ × ℝ => min p.1 p.2) := by fun_prop
    exact hc.comp_aestronglyMeasurable
      ((hf n).aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
  have hb (n : ℕ) : ∀ᵐ r ∂volume, ‖m n r‖ ≤ g r := by
    filter_upwards with r
    have h0 : 0 ≤ m n r := le_min (hf0 n r) (hg0 r)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact min_le_right _ _
  have hi (n : ℕ) : Integrable (m n) volume := hg.mono' (hm n) (hb n)
  have hmin : Tendsto (fun n => ∫ r, m n r) atTop (𝓝 (∫ r, g r)) := by
    refine tendsto_integral_of_dominated_convergence g hm hg hb ?_
    filter_upwards with r
    simpa only [m, min_self] using
      (hpt r).min (tendsto_const_nhds (x := g r))
  have he (n : ℕ) :
      (∫ r, |f n r - g r|) =
        (∫ r, f n r) + (∫ r, g r) - 2 * (∫ r, m n r) := by
    have he' : (fun r => |f n r - g r|) =
        fun r => f n r + g r - 2 * m n r := by
      funext r
      unfold m
      rcases le_total (f n r) (g r) with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
        ring
    have hadd : Integrable (fun r => f n r + g r) volume := (hf n).add hg
    rw [he', integral_sub hadd ((hi n).const_mul _),
      integral_add (hf n) hg, integral_const_mul]
  simp_rw [he]
  have hh := (hlim.add (tendsto_const_nhds (x := ∫ r, g r))).sub
    ((tendsto_const_nhds (x := (2 : ℝ))).mul hmin)
  rw [show (∫ r, g r) + (∫ r, g r) - 2 * (∫ r, g r) = 0 by ring] at hh
  exact hh

private lemma interaction_fourier_split (P : PhysicalParams) (ψ : H1State3D) :
    interactionEnergy P ψ =
      P.g / 2 * rhoL2Sq ψ +
        P.Cdd / 2 * (((∫ k : Vec3, kHatZSq k * ‖rhoHat ψ k‖ ^ 2) -
          (1 / 3) * (∫ k : Vec3, ‖rhoHat ψ k‖ ^ 2)) / (2 * Real.pi) ^ 3) := by
  have hi := (plancherel3_rho ψ).1
  have hj := axial_integrable ψ
  change P.g / 2 * rhoL2Sq ψ +
    P.Cdd / 2 * ((∫ k : Vec3, (kHatZSq k - 1 / 3) * ‖rhoHat ψ k‖ ^ 2) /
      (2 * Real.pi) ^ 3) = _
  simp_rw [sub_mul]
  rw [integral_sub hj (hi.const_mul _), integral_const_mul]

private lemma mass_interaction_convergence (P : PhysicalParams)
    (u : ℕ → SigmaState3D) (v : SigmaState3D)
    (h2 : Tendsto (fun n => ∫ r : Vec3, ‖(u n).psi r - v.psi r‖ ^ 2) atTop (𝓝 0))
    (h4 : Tendsto (fun n => ∫ r : Vec3, ‖(u n).psi r - v.psi r‖ ^ 4) atTop (𝓝 0)) :
    Tendsto (fun n => mass (u n).toH1State3D) atTop (𝓝 (mass v.toH1State3D)) ∧
    Tendsto (fun n => interactionEnergy P (u n).toH1State3D) atTop
      (𝓝 (interactionEnergy P v.toH1State3D)) := by
  have hρ : Tendsto (fun n => ∫ r : Vec3,
      |rho (u n).toH1State3D r - rho v.toH1State3D r|) atTop (𝓝 0) :=
    power_l1_convergence u v 2 (fun ψ => rho_integrable ψ) h2
  have hm : Tendsto (fun n => mass (u n).toH1State3D) atTop
      (𝓝 (mass v.toH1State3D)) :=
    integral_limit_abs (fun n => rho_integrable (u n).toH1State3D)
      (rho_integrable v.toH1State3D) hρ
  have hpow (z : ℂ) : ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 := by ring
  have hi4 (ψ : H1State3D) :
      Integrable (fun r => ‖ψ.psi r‖ ^ 4) volume := by
    simp_rw [hpow]
    exact rho_sq_integrable ψ
  have hρ4 := power_l1_convergence u v 4 hi4 h4
  simp_rw [hpow] at hρ4
  have hsq : Tendsto (fun n => rhoL2Sq (u n).toH1State3D) atTop
      (𝓝 (rhoL2Sq v.toH1State3D)) :=
    integral_limit_abs (fun n => rho_sq_integrable (u n).toH1State3D)
      (rho_sq_integrable v.toH1State3D) hρ4
  let H := fun (ψ : H1State3D) (k : Vec3) => ‖rhoHat ψ k‖ ^ 2
  have hH (ψ : H1State3D) : Integrable (H ψ) volume := (plancherel3_rho ψ).1
  have he (ψ : H1State3D) :
      (∫ k, H ψ k) = rhoL2Sq ψ * (2 * Real.pi) ^ 3 :=
    (div_eq_iff (by positivity : (2 * Real.pi) ^ 3 ≠ 0)).1
      (plancherel3_rho ψ).2
  have htotal : Tendsto (fun n => ∫ k, H (u n).toH1State3D k) atTop
      (𝓝 (∫ k, H v.toH1State3D k)) := by
    simp_rw [he]
    exact hsq.mul tendsto_const_nhds
  have hpt (k : Vec3) : Tendsto (fun n => H (u n).toH1State3D k) atTop
      (𝓝 (H v.toH1State3D k)) :=
    (density_fourier_pointwise u v hρ k).norm.pow 2
  have hdiff := nonnegative_l1_of_integral_limit
    (fun n => hH (u n).toH1State3D) (hH v.toH1State3D)
    (fun n k => sq_nonneg _) (fun k => sq_nonneg _) hpt htotal
  have hax : Tendsto
      (fun n => ∫ k : Vec3, kHatZSq k * H (u n).toH1State3D k)
      atTop (𝓝 (∫ k : Vec3, kHatZSq k * H v.toH1State3D k)) := by
    refine integral_limit_majorant
      (fun n => axial_integrable (u n).toH1State3D)
      (axial_integrable v.toH1State3D)
      (fun n => ((hH (u n).toH1State3D).sub (hH v.toH1State3D)).abs)
      ?_ hdiff
    intro n k
    change ‖kHatZSq k * H (u n).toH1State3D k -
      kHatZSq k * H v.toH1State3D k‖ ≤
        |H (u n).toH1State3D k - H v.toH1State3D k|
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (kHatZSq_nonneg k)]
    exact mul_le_of_le_one_left (abs_nonneg _) (kHatZSq_le_one k)
  refine ⟨hm, ?_⟩
  simp_rw [interaction_fourier_split]
  exact ((tendsto_const_nhds (x := P.g / 2)).mul hsq).add
    ((tendsto_const_nhds (x := P.Cdd / 2)).mul
      ((hax.sub ((tendsto_const_nhds (x := (1 : ℝ) / 3)).mul htotal)).div_const
        ((2 * Real.pi) ^ 3)))

private lemma eventually_below_liminf {f : ℕ → ℝ} {a b : ℝ}
    (hn : ∀ n, 0 ≤ f n) (ha : a < b) (hb : b ≤ liminf f atTop) :
    ∀ᶠ n in atTop, a < f n := by
  have he : ({x : ℝ | ∀ᶠ n in atTop, x ≤ f n} : Set ℝ).Nonempty :=
    ⟨0, Eventually.of_forall hn⟩
  have hlt : a < sSup {x : ℝ | ∀ᶠ n in atTop, x ≤ f n} := by
    exact ha.trans_le hb
  obtain ⟨x, hx, hax⟩ := exists_lt_of_lt_csSup he hlt
  change ∀ᶠ n in atTop, x ≤ f n at hx
  filter_upwards [hx] with n hn'
  exact hax.trans_le hn'

private lemma compact_minimum (P : PhysicalParams) (V : TrapParams)
    (hComp : CompactEmbeddingSigma V) {N L C : ℝ}
    (hN : 0 < N) (hL : 0 < L)
    (hbound : ∀ ψ : SigmaState3D, mass ψ.toH1State3D = N →
      kineticPerp P ψ.toH1State3D ≤ L → C ≤ interactionEnergy P ψ.toH1State3D)
    (trial : SigmaState3D) (hmtrial : mass trial.toH1State3D = N)
    (hktrial : kineticPerp P trial.toH1State3D ≤ L) :
    ∃ v : SigmaState3D, mass v.toH1State3D = N ∧ kineticPerp P v.toH1State3D ≤ L ∧
      ∀ ψ : SigmaState3D, mass ψ.toH1State3D = N →
        kineticPerp P ψ.toH1State3D ≤ L →
          energyMF P V v.toH1State3D ≤ energyMF P V ψ.toH1State3D := by
  let A := P.hbar ^ 2 / (2 * P.mass)
  let B := P.mass / 2
  have hh := P.hhbar
  have hm := P.hmass
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  let F := fun ψ : SigmaState3D => energyMF P V ψ.toH1State3D
  let S : Set ℝ := {e | ∃ ψ : SigmaState3D, mass ψ.toH1State3D = N ∧
    kineticPerp P ψ.toH1State3D ≤ L ∧ e = F ψ}
  have hne : S.Nonempty := ⟨F trial, trial, hmtrial, hktrial, rfl⟩
  have hlow : ∀ ψ : SigmaState3D, mass ψ.toH1State3D = N →
      kineticPerp P ψ.toH1State3D ≤ L →
      A * gradFullNormSq ψ.toH1State3D + B * trapMoment V ψ + C ≤ F ψ := by
    intro ψ hψ hk
    have hi := hbound ψ hψ hk
    unfold F
    rw [energy_decomposition]
    unfold A B gradFullNormSq gradPerpNormSq
    linarith
  have hbb : BddBelow S := by
    refine ⟨C, ?_⟩
    rintro e ⟨ψ, hψ, hk, rfl⟩
    have hg := mul_nonneg hA.le (gradFullNormSq_nonneg ψ.toH1State3D)
    have ht := mul_nonneg hB.le (trapMoment_nonneg V ψ)
    linarith [hlow ψ hψ hk]
  let E := sInf S
  have hex : ∀ n : ℕ, ∃ ψ : SigmaState3D, mass ψ.toH1State3D = N ∧
      kineticPerp P ψ.toH1State3D ≤ L ∧ F ψ < E + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : sInf S < E + 1 / ((n : ℝ) + 1) :=
      lt_add_of_pos_right _ (by positivity)
    obtain ⟨e, ⟨ψ, hm', hk, he⟩, he'⟩ := exists_lt_of_csInf_lt hne hlt
    exact ⟨ψ, hm', hk, he ▸ he'⟩
  choose u hu hk huE using hex
  have hmin : ∀ n, E ≤ F (u n) := fun n =>
    csInf_le hbb (show F (u n) ∈ S from ⟨u n, hu n, hk n, rfl⟩)
  have hlim : Tendsto (fun n => F (u n)) atTop (𝓝 E) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds (x := E))
      (show Tendsto (fun n : ℕ => E + 1 / ((n : ℝ) + 1)) atTop (𝓝 E) by
        simpa using (tendsto_const_nhds (x := E)).add
          tendsto_one_div_add_atTop_nhds_zero_nat)
      hmin
    exact fun n => (huE n).le
  let M := max N (max ((E + 1 - C) / A) ((E + 1 - C) / B))
  have hbounded : ∃ K : ℝ, ∀ n : ℕ, mass (u n).toH1State3D ≤ K ∧
      gradFullNormSq (u n).toH1State3D ≤ K ∧ trapMoment V (u n) ≤ K := by
    refine ⟨M, fun n => ?_⟩
    have he : F (u n) ≤ E + 1 := by
      have hd : 1 / ((n : ℝ) + 1) ≤ 1 := by
        apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
        simp
      linarith [huE n]
    have hbase := hlow (u n) (hu n) (hk n)
    have hg := mul_nonneg hA.le (gradFullNormSq_nonneg (u n).toH1State3D)
    have ht := mul_nonneg hB.le (trapMoment_nonneg V (u n))
    refine ⟨(hu n).le.trans (le_max_left _ _), ?_, ?_⟩
    · apply le_trans _ ((le_max_left _ _).trans (le_max_right _ _))
      apply (le_div_iff₀ hA).2
      linarith
    · apply le_trans _ ((le_max_right _ _).trans (le_max_right _ _))
      apply (le_div_iff₀ hB).2
      linarith
  obtain ⟨φ, v, hφ, h2, h4, hp, hz, ht⟩ := hComp u hbounded
  let w := fun n => u (φ n)
  obtain ⟨hmass, hint⟩ := mass_interaction_convergence P w v h2 h4
  have hvm : mass v.toH1State3D = N := by
    apply tendsto_nhds_unique hmass
    simpa only [w, hu] using
      (tendsto_const_nhds (x := N) (f := (atTop : Filter ℕ)))
  have hvk : kineticPerp P v.toH1State3D ≤ L := by
    rw [perp_kinetic_formula]
    change A * gradPerpNormSq v.toH1State3D ≤ L
    by_contra hn
    have hlt : L / A < gradPerpNormSq v.toH1State3D := by
      apply (div_lt_iff₀ hA).2
      linarith
    have hev := eventually_below_liminf
      (fun n => gradPerpNormSq_nonneg (w n).toH1State3D) hlt hp
    obtain ⟨n, hn'⟩ := hev.exists
    have hk' := hk (φ n)
    rw [perp_kinetic_formula] at hk'
    have hmul := (div_lt_iff₀ hA).1 hn'
    change A * gradPerpNormSq (w n).toH1State3D ≤ L at hk'
    linarith
  have hve : F v ≤ E := by
    by_contra hn
    have hgap : 0 < F v - E := sub_pos.mpr (lt_of_not_ge hn)
    let δ := (F v - E) / (2 * A + B + 3)
    have hδ : 0 < δ := div_pos hgap (by positivity)
    have hδeq : δ * (2 * A + B + 3) = F v - E :=
      div_mul_cancel₀ _ (by positivity)
    have hp' := eventually_below_liminf
      (fun n => gradPerpNormSq_nonneg (w n).toH1State3D)
      (sub_lt_self _ hδ) hp
    have hz' := eventually_below_liminf
      (fun n => gradNormSq_nonneg (w n).toH1State3D 2)
      (sub_lt_self _ hδ) hz
    have ht' := eventually_below_liminf
      (fun n => trapMoment_nonneg V (w n)) (sub_lt_self _ hδ) ht
    have hi' := hint.eventually (lt_mem_nhds
      (sub_lt_self (interactionEnergy P v.toH1State3D) hδ))
    have he' : ∀ᶠ n in atTop, F (w n) < E + δ :=
      (hlim.comp hφ.tendsto_atTop).eventually (gt_mem_nhds (lt_add_of_pos_right E hδ))
    obtain ⟨n, hpn, hzn, htn, hin, hen⟩ :=
      (hp'.and (hz'.and (ht'.and (hi'.and he')))).exists
    change gradPerpNormSq v.toH1State3D - δ <
      gradPerpNormSq (w n).toH1State3D at hpn
    change gradNormSq v.toH1State3D 2 - δ <
      gradNormSq (w n).toH1State3D 2 at hzn
    change trapMoment V v - δ < trapMoment V (w n) at htn
    have hpa := mul_lt_mul_of_pos_left hpn hA
    have hza := mul_lt_mul_of_pos_left hzn hA
    have htb := mul_lt_mul_of_pos_left htn hB
    have hfv : F v =
        A * gradPerpNormSq v.toH1State3D + A * gradNormSq v.toH1State3D 2 +
          B * trapMoment V v + interactionEnergy P v.toH1State3D :=
      energy_decomposition P V v
    have hfw : F (w n) =
        A * gradPerpNormSq (w n).toH1State3D + A * gradNormSq (w n).toH1State3D 2 +
          B * trapMoment V (w n) + interactionEnergy P (w n).toH1State3D :=
      energy_decomposition P V (w n)
    change interactionEnergy P v.toH1State3D - δ <
      interactionEnergy P (w n).toH1State3D at hin
    linarith only [hpa, hza, htb, hin, hen, hfv, hfw, hδeq, hδ]
  refine ⟨v, hvm, hvk, ?_⟩
  intro ψ hψ hkψ
  exact hve.trans (csInf_le hbb (show F ψ ∈ S from ⟨ψ, hψ, hkψ, rfl⟩))

private lemma interior_of_trial (P : PhysicalParams) (hg : 0 ≤ P.g)
    (hsup : 3 * P.g < P.Cdd) {Q : ℝ} (hQ : 0 < Q)
    (hHLS : LiebHLS2D) (hW : Weinstein2D Q)
    (V : TrapParams) (haxi : V.IsAxisym) (hwP : 0 < V.omegaX)
    (hComp : CompactEmbeddingSigma V) {N s : ℝ} (hN : 0 < N) (hs : 1 / 2 < s)
    (trial : SigmaState3D) (hm : mass trial.toH1State3D = N)
    (hk : kineticPerp P trial.toH1State3D ≤ N * P.hbar * V.omegaX / 2)
    (he : (energyMF P V trial.toH1State3D - 1 / 2 * N * P.hbar * V.omegaZ) /
      (N * P.hbar * V.omegaX) <
      pancakeBarrierF (pancakeB0 Q (etaStar P) * (N * aDD P / V.aPerp P)) s) :
    HasInteriorConstrainedMinimizer P V N := by
  let S := N * P.hbar * V.omegaX
  let c := pancakeB0 Q (etaStar P) * (N * aDD P / V.aPerp P)
  let L := S * s
  have hh := P.hhbar
  have hmass := P.hmass
  have hS : 0 < S := by unfold S; positivity
  have hs0 : 0 < s := by linarith
  have hL : 0 < L := mul_pos hS hs0
  have hc : 0 < c := by
    have hB := pancake_constant_pos P hg hsup hQ hHLS hW
    have hd := aDD_pos P (eta_range P hg hsup).1
    have ha : 0 < V.aPerp P := by
      unfold TrapParams.aPerp
      positivity
    unfold c
    positivity
  have hktrial : kineticPerp P trial.toH1State3D ≤ L := by
    change kineticPerp P trial.toH1State3D ≤ S / 2 at hk
    unfold L
    nlinarith
  have hb : ∀ ψ : SigmaState3D, mass ψ.toH1State3D = N →
      kineticPerp P ψ.toH1State3D ≤ L →
      -S * c * s ^ ((3 : ℝ) / 2) ≤ interactionEnergy P ψ.toH1State3D := by
    intro ψ hψ hT
    have hNψ : 0 < mass ψ.toH1State3D := hψ.symm ▸ hN
    have h := interaction_scaled_lower P hg hsup hQ hHLS hW V hwP
      ψ.toH1State3D hNψ
    dsimp only at h
    rw [hψ] at h
    have ht : kineticPerp P ψ.toH1State3D / S ≤ s := by
      apply (div_le_iff₀ hS).2
      unfold L at hT
      linarith
    have hp := Real.rpow_le_rpow
      (div_nonneg (kineticPerp_nonneg P ψ.toH1State3D) hS.le) ht
      (by norm_num : (0 : ℝ) ≤ 3 / 2)
    exact (mul_le_mul_of_nonpos_left hp
      (show -S * c ≤ 0 by nlinarith)).trans h
  obtain ⟨v, hvm, hvk, hmin⟩ :=
    compact_minimum P V hComp hN hL hb trial hm hktrial
  have hvlt : kineticPerp P v.toH1State3D < L := by
    by_contra hn
    have heq := le_antisymm hvk (le_of_not_gt hn)
    have hvpos : 0 < kineticPerp P v.toH1State3D := heq.symm ▸ hL
    have hbar := pancake_barrier P hg hsup hQ hHLS hW V haxi hwP v
      (hvm.symm ▸ hN) hvpos
    dsimp only at hbar
    rw [hvm, heq] at hbar
    have hratio : L / (N * P.hbar * V.omegaX) = s := by
      change S * s / S = s
      field_simp
    rw [hratio] at hbar
    have hle := div_le_div_of_nonneg_right
      (sub_le_sub_right (hmin trial hm hktrial)
        (1 / 2 * N * P.hbar * V.omegaZ)) hS.le
    exact (not_lt_of_ge (hbar.trans hle)) he
  refine ⟨Real.sqrt L, Real.sqrt_pos.2 hL, v, hvm, ?_, ?_⟩
  · rwa [Real.sq_sqrt hL.le]
  · intro ψ hψ hkψ
    rw [Real.sq_sqrt hL.le] at hkψ
    exact hmin ψ hψ hkψ

private lemma barrier_point_of_sup {c y : ℝ} (hy : y < pancakeFMax c) :
    ∃ t : ℝ, 1 / 2 < t ∧ y < pancakeBarrierF c t := by
  have he : {z : ℝ | ∃ t : ℝ, (1 : ℝ) / 2 < t ∧ z = pancakeBarrierF c t}.Nonempty :=
    ⟨pancakeBarrierF c 1, 1, by norm_num, rfl⟩
  obtain ⟨z, ⟨t, ht, rfl⟩, hz⟩ := exists_lt_of_lt_csSup he hy
  exact ⟨t, ht, hz⟩

private lemma barrier_square {x : ℝ} (hx : 0 < x) (c : ℝ) :
    pancakeBarrierF c (x ^ 2) = x ^ 2 + 1 / (4 * x ^ 2) - c * x ^ 3 := by
  unfold pancakeBarrierF
  rw [rpow_three_halves (sq_nonneg x), Real.sqrt_sq hx.le]
  ring

private lemma cBar_pos : 0 < cBar := by
  unfold cBar
  positivity

private lemma barrier_above_one {c : ℝ} (hc : c < cBar) :
    ∃ t : ℝ, 1 / 2 < t ∧ 1 < pancakeBarrierF c t := by
  let x := Real.sqrt 10 / 2
  have hx : 0 < x := by unfold x; positivity
  have hx2 : x ^ 2 = 5 / 2 := by
    unfold x
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]
    norm_num
  have hval : pancakeBarrierF cBar (x ^ 2) = 1 := by
    rw [barrier_square hx, hx2, show x ^ 3 = x ^ 2 * x by ring, hx2]
    unfold cBar x
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)
    field_simp
    <;> nlinarith
  refine ⟨x ^ 2, by rw [hx2]; norm_num, ?_⟩
  rw [← hval, barrier_square hx, barrier_square hx]
  linarith [mul_lt_mul_of_pos_right hc (show 0 < x ^ 3 by positivity)]

private lemma gaussian_radial_trial (P : PhysicalParams) (V : TrapParams)
    (haxi : V.IsAxisym) (hwP : 0 < V.omegaX) (hwZ : 0 < V.omegaZ)
    (hc : 0 < P.Cdd) {N r : ℝ} (hN : 0 < N) (hr : 0 < r) :
    let a := V.aPerp P
    let z := V.aZ P
    let D := N * aDD P / a
    let S := N * P.hbar * V.omegaX
    ∃ ψ : SigmaState3D, mass ψ.toH1State3D = N ∧
      kineticPerp P ψ.toH1State3D = S / (2 * r) ∧
      (energyMF P V ψ.toH1State3D - 1 / 2 * N * P.hbar * V.omegaZ) / S =
        1 / (2 * r) + r / 2 +
          (1 / Real.sqrt (2 * Real.pi)) *
            (3 * P.g / P.Cdd - fDip (a * Real.sqrt r / z)) *
            D * Real.sqrt V.kappa / r := by
  obtain ⟨ha, hz, hk⟩ := lengths_pos P V hwP hwZ
  have hh := P.hhbar
  have hm := P.hmass
  have hpi := Real.pi_pos
  have hs : 0 < Real.sqrt (2 * Real.pi) := by positivity
  obtain ⟨ψ, hψ, hkp, he⟩ := gaussian_mf P V haxi hN
    (mul_pos ha (Real.sqrt_pos.2 hr)) hz
  dsimp only
  refine ⟨ψ, hψ, ?_, ?_⟩
  · rw [hkp, mul_pow, Real.sq_sqrt hr.le, length_perp_sq P V hwP]
    field_simp
    <;> ring
  · rw [he, mul_pow, Real.sq_sqrt hr.le, length_perp_sq P V hwP,
      length_z_sq P V hwZ, rpow_three_halves (by positivity : 0 ≤ 2 * Real.pi),
      ← length_ratio P V hwP hwZ]
    unfold aDD
    field_simp
    <;> ring

private lemma optimized_trial (P : PhysicalParams) (V : TrapParams)
    (haxi : V.IsAxisym) (hwP : 0 < V.omegaX) (hwZ : 0 < V.omegaZ)
    (hg : 0 ≤ P.g) (hc : 0 < P.Cdd) {N : ℝ} (hN : 0 < N) :
    let D := N * aDD P / V.aPerp P
    let S := N * P.hbar * V.omegaX
    ∃ ψ : SigmaState3D, mass ψ.toH1State3D = N ∧
      kineticPerp P ψ.toH1State3D ≤ S / 2 ∧
      (energyMF P V ψ.toH1State3D - 1 / 2 * N * P.hbar * V.omegaZ) / S ≤
        Real.sqrt (1 + 2 * pancakeBeta P D V.kappa) := by
  let D := N * aDD P / V.aPerp P
  let S := N * P.hbar * V.omegaX
  let β := pancakeBeta P D V.kappa
  let r := Real.sqrt (1 + 2 * β)
  obtain ⟨ha, hz, hk⟩ := lengths_pos P V hwP hwZ
  have hd := aDD_pos P hc
  have hh := P.hhbar
  have hD : 0 < D := by unfold D; positivity
  have hS : 0 < S := by unfold S; positivity
  have hβ : 0 ≤ β := by unfold β pancakeBeta; positivity
  have hr : 0 < r := by unfold r; positivity
  have hr2 : r ^ 2 = 1 + 2 * β := Real.sq_sqrt (by positivity)
  have hr1 : 1 ≤ r := by nlinarith
  obtain ⟨ψ, hψ, hT, he⟩ := gaussian_radial_trial P V haxi hwP hwZ hc hN hr
  refine ⟨ψ, hψ, ?_, ?_⟩
  · rw [hT]
    exact div_le_div_of_nonneg_left hS.le (by norm_num) (by linarith)
  · rw [he]
    let f := fDip (V.aPerp P * Real.sqrt r / V.aZ P)
    have hf : -2 ≤ f := shape_lower _
    have hcoeff :
        (1 / Real.sqrt (2 * Real.pi)) * (3 * P.g / P.Cdd - f) *
          D * Real.sqrt V.kappa / r ≤ β / r := by
      unfold β pancakeBeta
      apply div_le_div_of_nonneg_right _ hr.le
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      apply mul_le_mul_of_nonneg_right _ hD.le
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    have heq : 1 / (2 * r) + r / 2 + β / r = r := by
      field_simp
      <;> nlinarith
    change 1 / (2 * r) + r / 2 +
      (1 / Real.sqrt (2 * Real.pi)) * (3 * P.g / P.Cdd - f) *
        D * Real.sqrt V.kappa / r ≤ r
    linarith

private lemma ground_trial (P : PhysicalParams) (V : TrapParams)
    (haxi : V.IsAxisym) (hwP : 0 < V.omegaX) (hwZ : 0 < V.omegaZ)
    (hc : 0 < P.Cdd) {N : ℝ} (hN : 0 < N)
    (hf : 3 * P.g / P.Cdd ≤ fDip (Real.sqrt V.kappa)) :
    let S := N * P.hbar * V.omegaX
    ∃ ψ : SigmaState3D, mass ψ.toH1State3D = N ∧
      kineticPerp P ψ.toH1State3D ≤ S / 2 ∧
      (energyMF P V ψ.toH1State3D - 1 / 2 * N * P.hbar * V.omegaZ) / S ≤ 1 := by
  obtain ⟨ha, hz, hk⟩ := lengths_pos P V hwP hwZ
  have hd := aDD_pos P hc
  obtain ⟨ψ, hψ, hT, he⟩ := gaussian_radial_trial P V haxi hwP hwZ hc hN
    (show (0 : ℝ) < 1 by norm_num)
  refine ⟨ψ, hψ, ?_, ?_⟩
  · rw [hT, mul_one]
  · rw [he, Real.sqrt_one, mul_one, mul_one, length_ratio P V hwP hwZ, div_one]
    have hneg : (1 / Real.sqrt (2 * Real.pi)) *
        (3 * P.g / P.Cdd - fDip (Real.sqrt V.kappa)) *
        (N * aDD P / V.aPerp P) * Real.sqrt V.kappa ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hf))
          (by positivity)) (by positivity)
    linarith

private lemma rescaled_info (ω : ℝ) (hω : 0 < ω) {κ : ℝ} (hκ : 0 < κ) :
    let V := mkRescaledTrap ω κ hω
    V.IsAxisym ∧ 0 < V.omegaX ∧ 0 < V.omegaZ ∧ V.kappa = κ := by
  dsimp [mkRescaledTrap, TrapParams.axisym, TrapParams.IsAxisym, TrapParams.kappa]
  rw [max_eq_left hκ.le]
  refine ⟨rfl, by positivity, by positivity, ?_⟩
  have hpow : κ ^ ((2 : ℝ) / 3) = κ * κ ^ (-(1 : ℝ) / 3) := by
    rw [← Real.rpow_one κ] at *
    simp only [Real.rpow_one] at *
    calc
      _ = κ ^ ((1 : ℝ) + -(1 : ℝ) / 3) := by norm_num
      _ = _ := by rw [Real.rpow_add hκ, Real.rpow_one]
  rw [hpow]
  have hp : 0 < κ ^ (-(1 : ℝ) / 3) := by positivity
  field_simp

private lemma ground_zero_iff (P : PhysicalParams) (V : TrapParams)
    (haxi : V.IsAxisym) (hwP : 0 < V.omegaX) (hwZ : 0 < V.omegaZ)
    (hc : 0 < P.Cdd) :
    interactionEnergyFun P (hoGroundStateFun P V 1) = 0 ↔
      fDip (Real.sqrt V.kappa) = 3 * P.g / P.Cdd := by
  obtain ⟨ha, hz, hk⟩ := lengths_pos P V hwP hwZ
  unfold hoGroundStateFun
  rw [interaction_gaussian P V haxi (by norm_num : (0 : ℝ) < 1) ha hz,
    length_ratio P V hwP hwZ]
  have hp : 0 < (1 : ℝ) ^ 2 /
      ((2 * Real.pi) ^ ((3 : ℝ) / 2) * V.aPerp P ^ 2 * V.aZ P) := by positivity
  rw [mul_eq_zero, or_iff_left hp.ne', eq_div_iff hc.ne']
  constructor <;> intro h <;> linarith

private lemma shape_root (P : PhysicalParams) (hg : 0 ≤ P.g)
    (hsup : 3 * P.g < P.Cdd) :
    ∃ κ₁ : ℝ, 0 < κ₁ ∧ κ₁ ≤ 1 ∧
      fDip (Real.sqrt κ₁) = 3 * P.g / P.Cdd ∧
      (∀ κ : ℝ, 0 < κ → κ ≤ κ₁ →
        3 * P.g / P.Cdd ≤ fDip (Real.sqrt κ)) ∧
      ∀ κ : ℝ, 0 < κ → fDip (Real.sqrt κ) = 3 * P.g / P.Cdd → κ = κ₁ := by
  have hc := (eta_range P hg hsup).1
  let y := 3 * P.g / P.Cdd
  have hy : 0 ≤ y := by unfold y; positivity
  have hy1 : y < 1 := by
    unfold y
    apply (div_lt_iff₀ hc).2
    linarith
  have hmem : y ∈ Set.Icc (fDip 1) (fDip 0) := by
    rw [shape_one, shape_zero]
    exact ⟨hy, hy1.le⟩
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc'
    (by norm_num : (0 : ℝ) ≤ 1) shape_continuous.continuousOn hmem
  have ha0 : 0 < a := by
    rcases ha.1.eq_or_lt with h | h
    · subst a
      rw [shape_zero] at he
      linarith
    · exact h
  have ha1 := ha.2
  refine ⟨a ^ 2, by positivity, by nlinarith, ?_, ?_, ?_⟩
  · rw [Real.sqrt_sq ha0.le]
    exact he
  · intro κ hκ hle
    have hroot : Real.sqrt κ ≤ a := by
      have := Real.sqrt_le_sqrt hle
      rwa [Real.sqrt_sq ha0.le] at this
    rcases hroot.eq_or_lt with h | h
    · rw [h]
      exact he.ge
    · exact he.ge.trans (shape_strict (Real.sqrt_nonneg κ) h).le
  · intro κ hκ hκe
    have heq : Real.sqrt κ = a := by
      rcases lt_trichotomy (Real.sqrt κ) a with h | h | h
      · have hlt := shape_strict (Real.sqrt_nonneg κ) h
        rw [hκe, he] at hlt
        exact (lt_irrefl _ hlt).elim
      · exact h
      · have hlt := shape_strict ha0.le h
        rw [hκe, he] at hlt
        exact (lt_irrefl _ hlt).elim
    rw [← heq, Real.sq_sqrt hκ.le]

private lemma nStab_lower (P : PhysicalParams) (V : TrapParams) {N₀ : ℝ}
    (hN₀ : 0 < N₀)
    (h : ∀ N : ℝ, 0 < N → N < N₀ → HasInteriorConstrainedMinimizer P V N) :
    (N₀ : EReal) ≤ nStabPancake P V := by
  unfold nStabPancake
  exact le_sSup ⟨N₀, hN₀, rfl, h⟩

private lemma small_kappa_stability (P : PhysicalParams) (hg : 0 ≤ P.g)
    (hsup : 3 * P.g < P.Cdd) {Q : ℝ} (hQ : 0 < Q)
    (hHLS : LiebHLS2D) (hW : Weinstein2D Q)
    (V : TrapParams) (haxi : V.IsAxisym) (hwP : 0 < V.omegaX)
    (hwZ : 0 < V.omegaZ) (hComp : CompactEmbeddingSigma V)
    (hf : 3 * P.g / P.Cdd ≤ fDip (Real.sqrt V.kappa)) :
    (((cBar / pancakeB0 Q (etaStar P)) * V.kappa ^ ((1 : ℝ) / 6) *
      V.aBar P / aDD P : ℝ) : EReal) ≤ nStabPancake P V := by
  let B := pancakeB0 Q (etaStar P)
  have hB : 0 < B := pancake_constant_pos P hg hsup hQ hHLS hW
  have hc := (eta_range P hg hsup).1
  have hd := aDD_pos P hc
  obtain ⟨ha, hz, hk⟩ := lengths_pos P V hwP hwZ
  have hb := (length_bar_z P V haxi hwP hwZ).1
  have hbar := cBar_pos
  have hN₀ : 0 < cBar / B * V.kappa ^ ((1 : ℝ) / 6) * V.aBar P / aDD P :=
    by positivity
  apply nStab_lower P V hN₀
  intro N hN hN'
  have hlim : N < cBar / B * V.aPerp P / aDD P := by
    rw [length_bar_perp P V haxi hwP hwZ]
    convert hN' using 1
    ring
  have hsmall : B * (N * aDD P / V.aPerp P) < cBar := by
    field_simp at hlim ⊢
    <;> nlinarith
  obtain ⟨s, hs, hs'⟩ := barrier_above_one hsmall
  obtain ⟨ψ, hm, hT, he⟩ := ground_trial P V haxi hwP hwZ hc hN hf
  exact interior_of_trial P hg hsup hQ hHLS hW V haxi hwP hComp hN hs
    ψ hm hT (he.trans_lt hs')

private lemma barrier_explicit_point {c : ℝ} (hc : 0 < c) (hc' : 3 * c < 2) :
    ∃ s : ℝ, 1 / 2 < s ∧ 4 / (27 * c ^ 2) < pancakeBarrierF c s := by
  let x := 2 / (3 * c)
  have hx : 0 < x := by unfold x; positivity
  have hx1 : 1 < x := by
    unfold x
    apply (lt_div_iff₀ (by positivity : 0 < 3 * c)).2
    linarith
  refine ⟨x ^ 2, by nlinarith, ?_⟩
  rw [barrier_square hx]
  have he : x ^ 2 - c * x ^ 3 = 4 / (27 * c ^ 2) := by
    unfold x
    field_simp
    <;> ring
  have hp : 0 < 1 / (4 * x ^ 2) := by positivity
  linarith

private lemma large_kappa_scalar {B b d : ℝ} (hB : 0 < B) (hb : 0 < b)
    (hd : 0 < d) (hd' : d < (8 / (729 * b * B ^ 4)) ^ ((1 : ℝ) / 5)) :
    ∀ᶠ κ : ℝ in atTop, 0 < κ ∧
      ∀ D : ℝ, 0 < D → D ≤ d * κ ^ (-(1 : ℝ) / 10) →
        ∃ s : ℝ, 1 / 2 < s ∧
          Real.sqrt (1 + 2 * (b * D * Real.sqrt κ)) < pancakeBarrierF (B * D) s := by
  have hbase : 0 < 8 / (729 * b * B ^ 4) := by positivity
  have hpow : ((8 / (729 * b * B ^ 4)) ^ ((1 : ℝ) / 5)) ^ 5 =
      8 / (729 * b * B ^ 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le]
    norm_num
  have hd5 : d ^ 5 < 8 / (729 * b * B ^ 4) := by
    have h := pow_lt_pow_left₀ hd' hd.le (by decide : (5 : ℕ) ≠ 0)
    rwa [hpow] at h
  have hgap : 729 * (B * d) ^ 4 * (2 * (b * d)) < 16 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 729 * b * B ^ 4)).1 hd5
    linarith only [h]
  let X := fun κ : ℝ => κ ^ (-(1 : ℝ) / 10)
  have hX : Tendsto X atTop (𝓝 0) := by
    unfold X
    rw [show -(1 : ℝ) / 10 = -(1 / 10) by ring]
    exact tendsto_rpow_neg_atTop (by norm_num)
  have hsmall : ∀ᶠ κ : ℝ in atTop, 3 * (B * (d * X κ)) < 2 := by
    have hlim : Tendsto (fun κ => 3 * (B * (d * X κ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := (3 : ℝ))).mul
          ((tendsto_const_nhds (x := B)).mul
            ((tendsto_const_nhds (x := d)).mul hX))
    exact hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 2))
  have hlarge : ∀ᶠ κ : ℝ in atTop,
      729 * (B * d) ^ 4 * (X κ ^ 4 + 2 * (b * d)) < 16 := by
    have hlim : Tendsto
        (fun κ => 729 * (B * d) ^ 4 * (X κ ^ 4 + 2 * (b * d))) atTop
        (𝓝 (729 * (B * d) ^ 4 * (2 * (b * d)))) := by
      simpa only [zero_pow (by decide : (4 : ℕ) ≠ 0), zero_add] using
        (tendsto_const_nhds (x := 729 * (B * d) ^ 4)).mul
          ((hX.pow 4).add (tendsto_const_nhds (x := 2 * (b * d))))
    exact hlim.eventually (gt_mem_nhds hgap)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hsmall, hlarge] with κ hκ hs hl
  refine ⟨hκ, ?_⟩
  intro D hD hD'
  let x := X κ
  let D₀ := d * x
  have hx : 0 < x := by unfold x X; positivity
  have hD₀ : 0 < D₀ := mul_pos hd hx
  change D ≤ D₀ at hD'
  change 3 * (B * D₀) < 2 at hs
  change 729 * (B * d) ^ 4 * (x ^ 4 + 2 * (b * d)) < 16 at hl
  have hx5 : x ^ 5 * Real.sqrt κ = 1 := by
    unfold x X
    rw [← Real.rpow_natCast, ← Real.rpow_mul hκ.le, Real.sqrt_eq_rpow,
      ← Real.rpow_add hκ]
    norm_num
  have hprod :
      (1 + 2 * (b * D₀ * Real.sqrt κ)) * (27 * (B * D₀) ^ 2) ^ 2 =
        729 * (B * d) ^ 4 * (x ^ 4 + 2 * (b * d)) := by
    unfold D₀
    calc
      _ = 729 * (B * d) ^ 4 *
          (x ^ 4 + 2 * (b * d) * (x ^ 5 * Real.sqrt κ)) := by ring
      _ = _ := by rw [hx5, mul_one]
  have hroot :
      Real.sqrt (1 + 2 * (b * D₀ * Real.sqrt κ)) <
        4 / (27 * (B * D₀) ^ 2) := by
    have hsq : 1 + 2 * (b * D₀ * Real.sqrt κ) <
        (4 / (27 * (B * D₀) ^ 2)) ^ 2 := by
      rw [div_pow]
      apply (lt_div_iff₀ (by positivity : 0 < (27 * (B * D₀) ^ 2) ^ 2)).2
      rw [hprod, show (4 : ℝ) ^ 2 = 16 by norm_num]
      exact hl
    have hpos : 0 < 4 / (27 * (B * D₀) ^ 2) := by positivity
    have hsqrt := Real.sq_sqrt
      (show 0 ≤ 1 + 2 * (b * D₀ * Real.sqrt κ) by positivity)
    nlinarith [Real.sqrt_nonneg (1 + 2 * (b * D₀ * Real.sqrt κ))]
  obtain ⟨s, hs', hbar⟩ := barrier_explicit_point (mul_pos hB hD₀) hs
  have hs0 : 0 < s := by linarith
  have hmon :
      Real.sqrt (1 + 2 * (b * D * Real.sqrt κ)) ≤
        Real.sqrt (1 + 2 * (b * D₀ * Real.sqrt κ)) := by
    apply Real.sqrt_le_sqrt
    exact add_le_add_right
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD' hb.le)
          (Real.sqrt_nonneg _)) (by norm_num)) _
  have hbar' : pancakeBarrierF (B * D₀) s ≤ pancakeBarrierF (B * D) s := by
    unfold pancakeBarrierF
    exact sub_le_sub_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD' hB.le)
        (Real.rpow_nonneg hs0.le _)) _
  exact ⟨s, hs', (hmon.trans_lt hroot).trans (hbar.trans_le hbar')⟩

private lemma large_kappa_stability (P : PhysicalParams) (hg : 0 ≤ P.g)
    (hsup : 3 * P.g < P.Cdd) {Q : ℝ} (hQ : 0 < Q)
    (hHLS : LiebHLS2D) (hW : Weinstein2D Q)
    (hComp : ∀ V : TrapParams, V.IsAxisym → 0 < V.omegaX → 0 < V.omegaZ →
      CompactEmbeddingSigma V)
    (ω : ℝ) (hω : 0 < ω) {d : ℝ} (hd : 0 < d)
    (hd' : d < (8 / (729 *
      ((1 / Real.sqrt (2 * Real.pi)) * (2 + 3 * P.g / P.Cdd)) *
      pancakeB0 Q (etaStar P) ^ 4)) ^ ((1 : ℝ) / 5)) :
    ∀ᶠ κ : ℝ in atTop,
      (((d * κ ^ ((1 : ℝ) / 15) * (mkRescaledTrap ω κ hω).aBar P / aDD P : ℝ) :
        EReal) ≤ nStabPancake P (mkRescaledTrap ω κ hω)) := by
  let B := pancakeB0 Q (etaStar P)
  let b := (1 / Real.sqrt (2 * Real.pi)) * (2 + 3 * P.g / P.Cdd)
  have hc := (eta_range P hg hsup).1
  have hB : 0 < B := pancake_constant_pos P hg hsup hQ hHLS hW
  have hb : 0 < b := by unfold b; positivity
  have hadd := aDD_pos P hc
  filter_upwards [large_kappa_scalar hB hb hd hd'] with κ hκ'
  obtain ⟨hκ, hscalar⟩ := hκ'
  let V := mkRescaledTrap ω κ hω
  obtain ⟨haxi, hwP, hwZ, hk⟩ := rescaled_info ω hω hκ
  have hperp : V.aPerp P = V.aBar P * κ ^ ((1 : ℝ) / 6) := by
    rw [length_bar_perp P V haxi hwP hwZ, hk]
  have hbar : 0 < V.aBar P := (length_bar_z P V haxi hwP hwZ).1
  have ha : 0 < V.aPerp P := (lengths_pos P V hwP hwZ).1
  have hN₀ : 0 < d * κ ^ ((1 : ℝ) / 15) * V.aBar P / aDD P := by positivity
  apply nStab_lower P V hN₀
  intro N hN hN'
  let D := N * aDD P / V.aPerp P
  have hD : 0 < D := by unfold D; positivity
  have hD' : D ≤ d * κ ^ (-(1 : ℝ) / 10) := by
    unfold D
    apply (div_le_iff₀ ha).2
    have hn := (lt_div_iff₀ hadd).1 hN'
    rw [hperp]
    apply hn.le.trans
    apply le_of_eq
    calc
      _ = d * (κ ^ (-(1 : ℝ) / 10) * κ ^ ((1 : ℝ) / 6)) * V.aBar P := by
        rw [← Real.rpow_add hκ]
        norm_num
      _ = _ := by ring
  obtain ⟨s, hs, hs'⟩ := hscalar D hD hD'
  obtain ⟨ψ, hm, hT, he⟩ := optimized_trial P V haxi hwP hwZ hg hc hN
  have hβ : pancakeBeta P D V.kappa = b * D * Real.sqrt κ := by
    unfold pancakeBeta b
    rw [hk]
  change (energyMF P V ψ.toH1State3D - 1 / 2 * N * P.hbar * V.omegaZ) /
    (N * P.hbar * V.omegaX) ≤ Real.sqrt (1 + 2 * pancakeBeta P D V.kappa) at he
  rw [hβ] at he
  exact interior_of_trial P hg hsup hQ hHLS hW V haxi hwP
    (hComp V haxi hwP hwZ) hN hs ψ hm hT (he.trans_lt hs')

theorem theorem_2_b_pancake_barrier_and_minimizer_proof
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
            nStabPancake P (Vof κ)))) := by
  have hc := (eta_range P hg hsup).1
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro V haxi hwP hwZ ψ hN hT
    exact pancake_barrier P hg hsup hQ2D hHLS hW2D V haxi hwP ψ hN hT
  · intro V haxi hwP hwZ N hN hcbar htest
    obtain ⟨s, hs, hs'⟩ := barrier_point_of_sup htest
    obtain ⟨ψ, hm, hk, he⟩ := optimized_trial P V haxi hwP hwZ hg hc hN
    exact interior_of_trial P hg hsup hQ2D hHLS hW2D V haxi hwP
      (hComp V haxi hwP hwZ) hN hs ψ hm hk (he.trans_lt hs')
  · intro ω hω
    constructor
    · obtain ⟨κ₁, hκ₁, hκ₁', he, hbelow, huniq⟩ := shape_root P hg hsup
      refine ⟨κ₁, ⟨hκ₁, hκ₁', ?_, ?_⟩, ?_⟩
      · obtain ⟨haxi, hwP, hwZ, hk⟩ := rescaled_info ω hω hκ₁
        apply (ground_zero_iff P _ haxi hwP hwZ hc).2
        rw [hk]
        exact he
      · intro κ hκ hle
        obtain ⟨haxi, hwP, hwZ, hk⟩ := rescaled_info ω hω hκ
        have hf : 3 * P.g / P.Cdd ≤
            fDip (Real.sqrt (mkRescaledTrap ω κ hω).kappa) := by
          rw [hk]
          exact hbelow κ hκ hle
        have h := small_kappa_stability P hg hsup hQ2D hHLS hW2D
          (mkRescaledTrap ω κ hω) haxi hwP hwZ (hComp _ haxi hwP hwZ) hf
        rw [hk] at h
        exact h
      · rintro κ ⟨hκ, _, heκ, _⟩
        obtain ⟨haxi, hwP, hwZ, hk⟩ := rescaled_info ω hω hκ
        have hf := (ground_zero_iff P _ haxi hwP hwZ hc).1 heκ
        rw [hk] at hf
        exact huniq κ hκ hf
    · intro d hd hd'
      exact large_kappa_stability P hg hsup hQ2D hHLS hW2D hComp ω hω hd hd'

private lemma negative_acceleration_impossible (I : ℝ → ℝ) {c : ℝ} (hc : c < 0)
    (hpos : ∀ t : ℝ, 0 ≤ t → 0 ≤ I t) (hzero : HasDerivAt I 0 0)
    (hacc : ∀ t : ℝ, 0 ≤ t → deriv (deriv I) t ≤ c) :
    False := by
  have hdiff : ∀ t : ℝ, 0 ≤ t → DifferentiableAt ℝ (deriv I) t := by
    intro t ht
    exact differentiableAt_of_deriv_ne_zero (ne_of_lt ((hacc t ht).trans_lt hc))
  have hvel : ∀ t : ℝ, 0 < t → deriv I t ≤ c * t := by
    intro t ht
    have hcont : ContinuousOn (deriv I) (Set.Icc 0 t) := by
      intro x hx
      exact (hdiff x hx.1).continuousAt.continuousWithinAt
    have hd : DifferentiableOn ℝ (deriv I) (Set.Ioo 0 t) := by
      intro x hx
      exact (hdiff x hx.1.le).differentiableWithinAt
    obtain ⟨x, hx, he⟩ := exists_deriv_eq_slope (deriv I) ht hcont hd
    have hle := hacc x hx.1.le
    rw [he, hzero.deriv, sub_zero, sub_zero] at hle
    exact (div_le_iff₀ ht).1 hle
  let a := 1 / (-c)
  have ha : 0 < a := div_pos one_pos (neg_pos.mpr hc)
  have hca : c * a = -1 := by
    have hc0 : c ≠ 0 := hc.ne
    unfold a
    field_simp
    <;> ring
  have hdec : ∀ t : ℝ, a ≤ t → deriv I t ≤ -1 := by
    intro t ht
    exact (hvel t (ha.trans_le ht)).trans
      ((mul_le_mul_of_nonpos_left ht hc.le).trans hca.le)
  have hdI : ∀ t : ℝ, a ≤ t → DifferentiableAt ℝ I t := by
    intro t ht
    exact differentiableAt_of_deriv_ne_zero
      (ne_of_lt ((hdec t ht).trans_lt (by norm_num)))
  let b := a + I a + 1
  have hab : a < b := by
    unfold b
    linarith [hpos a ha.le]
  have hcont : ContinuousOn I (Set.Icc a b) := by
    intro x hx
    exact (hdI x hx.1).continuousAt.continuousWithinAt
  have hdiff' : DifferentiableOn ℝ I (Set.Ioo a b) := by
    intro x hx
    exact (hdI x hx.1.le).differentiableWithinAt
  obtain ⟨x, hx, he⟩ := exists_deriv_eq_slope I hab hcont hdiff'
  have hle := hdec x hx.1.le
  rw [he] at hle
  have hfinal := (div_le_iff₀ (sub_pos.mpr hab)).1 hle
  have hb := hpos b (ha.trans hab).le
  unfold b at hfinal hb
  linarith

private lemma contact_gaussian_energy (P : PhysicalParams) (V : TrapParams)
    (haxi : V.IsAxisym) (hCdd : P.Cdd = 0) (hg : P.g < 0)
    (hmf : P.gammaQF = 0) (hwP : 0 < V.omegaX) (hwZ : 0 < V.omegaZ)
    {N : ℝ} (hN : 0 < N) :
    energyFun P V (gaussTrialFun N (V.aZ P) (V.aZ P))
      (gaussTrialGrad N (V.aZ P) (V.aZ P)) =
      N * P.hbar * V.omegaZ *
        (1 + 1 / (2 * V.kappa ^ 2) -
          N * |aS P| / (Real.sqrt (2 * Real.pi) * V.aZ P)) := by
  obtain ⟨ha, hz, hk⟩ := lengths_pos P V hwP hwZ
  have hh := P.hhbar
  have hm := P.hmass
  have hpi := Real.pi_pos
  have hs : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have has : aS P < 0 := by
    unfold aS
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hg hm) (by positivity)
  obtain ⟨_, hkp, hkz, htp, htz, hr, hl, hd⟩ :=
    gaussTrial_energy_evals P V haxi hN hz hz
  unfold energyFun kineticFun trapEnergyFun interactionEnergyFun contactEnergyFun
  rw [hkp, hkz, htp, htz, hl, hd, hr, hCdd, hmf, abs_of_neg has]
  simp only [zero_div, neg_zero, zero_mul, add_zero]
  rw [rpow_three_halves (by positivity : 0 ≤ 2 * Real.pi), length_z_sq P V hwZ]
  unfold aS TrapParams.kappa
  field_simp
  <;> ring

private lemma contact_threshold_algebra {N A z b k q S : ℝ}
    (hS : 0 < S) (hz : 0 < z) (hb : 0 < b) (hk : 0 < k) (hq : 0 < q)
    (he : z = b * k) :
    S * (A - N / (q * z)) < 0 ↔ q * A * k < N / b := by
  have hmul (x : ℝ) : S * x < 0 ↔ x < 0 := by
    constructor
    · intro h
      exact lt_of_not_ge fun hx => (not_lt_of_ge (mul_nonneg hS.le hx)) h
    · exact mul_neg_of_pos_of_neg hS
  rw [hmul, sub_neg, lt_div_iff₀ (mul_pos hq hz),
    lt_div_iff₀ hb, he]
  constructor <;> intro h <;> linarith

theorem theorem_2_c_contact_collapse_proof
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
        (∀ t : ℝ, 0 ≤ t → deriv (deriv I) t ≤ (6 / P.mass) * Eaz)) := by
  dsimp only
  constructor
  · obtain ⟨_, hz, hk⟩ := lengths_pos P V hwP hwZ
    obtain ⟨hb, he⟩ := length_bar_z P V haxi hwP hwZ
    have hh := P.hhbar
    rw [contact_gaussian_energy P V haxi hCdd hg hmf hwP hwZ hN]
    exact contact_threshold_algebra (by positivity) hz hb
      (by positivity) (by positivity) he
  · intro hneg
    rintro ⟨I, _, hpos, hzero, hacc⟩
    have hm := P.hmass
    exact negative_acceleration_impossible I
      (mul_neg_of_pos_of_neg (by positivity : 0 < 6 / P.mass) hneg)
      hpos hzero hacc

end DipolarFluid
