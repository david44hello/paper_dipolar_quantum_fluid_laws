-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DipolarFluid.Proofs.FourierCore
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Lp.SmoothApprox

open scoped Classical
open Filter Topology MeasureTheory

@[expose] public section

namespace DipolarFluid

/-! ## Proofs of Theorem 3(a)--(c) -/

set_option maxHeartbeats 1200000

private lemma vol_pos3 (L : BoxParams) : 0 < L.vol :=
  mul_pos (mul_pos L.hLx L.hLy) L.hLz

private lemma kmin_pos3 (L : BoxParams) : 0 < L.kMin := by
  unfold BoxParams.kMin
  exact div_pos (mul_pos (by norm_num) Real.pi_pos)
    (lt_of_lt_of_le L.hLx (le_max_left _ _))

private lemma box_real3 (L : BoxParams) :
    (volume.restrict L.domain).real Set.univ = L.vol := by
  obtain ⟨u, hu, _, hm⟩ := torus_uniform_exists L (rhoBar := 1) (by norm_num)
  simpa [torusMass, hu, integral_const, smul_eq_mul] using hm

private lemma box_finite3 (L : BoxParams) :
    IsFiniteMeasure (volume.restrict L.domain) := by
  constructor
  apply lt_top_iff_ne_top.mpr
  intro h
  have hv := box_real3 L
  unfold Measure.real at hv
  rw [h, ENNReal.toReal_top] at hv
  exact (vol_pos3 L).ne hv

private lemma kinetic_nonneg3 {L : BoxParams} (P : PhysicalParams)
    (ψ : TorusState3D L) : 0 ≤ torusKinetic P ψ := by
  have hm := P.hmass
  unfold torusKinetic
  apply mul_nonneg (by positivity)
  exact add_nonneg
    (add_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (integral_nonneg fun _ => sq_nonneg _))
    (integral_nonneg fun _ => sq_nonneg _)

private lemma norm_two3 {L : BoxParams} (ψ : TorusState3D L) :
    Integrable (fun r => ‖ψ.psi r‖ ^ 2) (volume.restrict L.domain) := by
  have h := ψ.memLp_psi.integrable_norm_rpow (by norm_num) (by norm_num)
  have e : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num
  rw [e] at h
  simpa only [Real.rpow_natCast] using h

private lemma norm_four3 {L : BoxParams} (ψ : TorusState3D L) :
    Integrable (fun r => (‖ψ.psi r‖ ^ 2) ^ 2) (volume.restrict L.domain) := by
  have h := ψ.memLp_four.integrable_norm_rpow (by norm_num) (by norm_num)
  have e : (4 : ENNReal).toReal = ((4 : ℕ) : ℝ) := by norm_num
  rw [e] at h
  simp only [Real.rpow_natCast] at h
  simpa only [← pow_mul] using h

private lemma norm_five3 {L : BoxParams} (ψ : TorusState3D L) :
    Integrable (fun r => ‖ψ.psi r‖ ^ 5) (volume.restrict L.domain) := by
  have h := ψ.memLp_five.integrable_norm_rpow (by norm_num) (by norm_num)
  have e : (5 : ENNReal).toReal = ((5 : ℕ) : ℝ) := by norm_num
  rw [e] at h
  simpa only [Real.rpow_natCast] using h

private lemma rpow_sq_five3 {x : ℝ} (hx : 0 ≤ x) :
    (x ^ 2) ^ ((5 : ℝ) / 2) = x ^ 5 := by
  calc
    _ = (x ^ ((2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 2) := by
      rw [Real.rpow_natCast]
    _ = x ^ (((2 : ℕ) : ℝ) * ((5 : ℝ) / 2)) := by
      rw [Real.rpow_mul hx]
    _ = x ^ ((5 : ℕ) : ℝ) := by norm_num
    _ = _ := Real.rpow_natCast _ _

private lemma rpow_sq_three3 {x : ℝ} (hx : 0 ≤ x) :
    (x ^ 2) ^ ((3 : ℝ) / 2) = x ^ 3 := by
  calc
    _ = (x ^ ((2 : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) := by
      rw [Real.rpow_natCast]
    _ = x ^ (((2 : ℕ) : ℝ) * ((3 : ℝ) / 2)) := by
      rw [Real.rpow_mul hx]
    _ = x ^ ((3 : ℕ) : ℝ) := by norm_num
    _ = _ := Real.rpow_natCast _ _

private lemma rpow_five3 {b : ℝ} (hb : 0 ≤ b) :
    b ^ ((5 : ℝ) / 2) = Real.sqrt b ^ 5 := by
  have h := rpow_sq_five3 (Real.sqrt_nonneg b)
  rw [Real.sq_sqrt hb] at h
  exact h

private lemma rpow_three3 {b : ℝ} (hb : 0 ≤ b) :
    b ^ ((3 : ℝ) / 2) = Real.sqrt b ^ 3 := by
  have h := rpow_sq_three3 (Real.sqrt_nonneg b)
  rw [Real.sq_sqrt hb] at h
  exact h

private lemma shifted_square3 {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ) (a : ℝ) :
    Integrable (fun x => (f x - a) ^ 2) μ ∧
    (∫ x, (f x - a) ^ 2 ∂μ) =
      (∫ x, f x ^ 2 ∂μ) - 2 * a * (∫ x, f x ∂μ) +
        μ.real Set.univ * a ^ 2 := by
  have he : (fun x => (f x - a) ^ 2) =
      (fun x => f x ^ 2 - (2 * a) * f x + a ^ 2) := by
    funext x
    ring
  have h1 := hf.const_mul (2 * a)
  have h2 : Integrable (fun _ : X => a ^ 2) μ := integrable_const _
  rw [he]
  constructor
  · exact (hf2.sub h1).add h2
  · have hsub : Integrable (fun x => f x ^ 2 - 2 * a * f x) μ :=
      hf2.sub h1
    rw [integral_add hsub h2, integral_sub hf2 h1,
      integral_const_mul, integral_const, smul_eq_mul]

private lemma variance3 {L : BoxParams} {b : ℝ} (ψ : TorusState3D L)
    (hm : torusMass ψ = b * L.vol) :
    Integrable (fun r => (‖ψ.psi r‖ ^ 2 - b) ^ 2)
      (volume.restrict L.domain) ∧
    (∫ r in L.domain, (‖ψ.psi r‖ ^ 2 - b) ^ 2) =
      (∫ r in L.domain, (‖ψ.psi r‖ ^ 2) ^ 2) - b ^ 2 * L.vol := by
  letI := box_finite3 L
  obtain ⟨hi, he⟩ := shifted_square3 (norm_two3 ψ) (norm_four3 ψ) b
  refine ⟨hi, ?_⟩
  unfold torusMass at hm
  rw [he, hm, box_real3]
  ring

private noncomputable def axialSum3 {L : BoxParams} (ψ : TorusState3D L) : ℝ :=
  ∑' n : Fin 3 → ℤ, if n = 0 then 0 else
    kHatZSq (L.kVec n) * ‖torusRhoHat L ψ.psi n‖ ^ 2

private lemma axial_nonneg3 {L : BoxParams} (ψ : TorusState3D L) :
    0 ≤ axialSum3 ψ := by
  unfold axialSum3
  apply tsum_nonneg
  intro n
  split
  · exact le_rfl
  · exact mul_nonneg (kHatZSq_nonneg _) (sq_nonneg _)

private lemma dipolar_split3 {L : BoxParams} (P : PhysicalParams) (c0 b : ℝ)
    (ψ : TorusState3D L) (hm : torusMass ψ = b * L.vol) :
    torusDipolar P c0 ψ =
      P.Cdd / (2 * L.vol) * axialSum3 ψ -
      P.Cdd / 6 * (∫ r in L.domain, (‖ψ.psi r‖ ^ 2 - b) ^ 2) +
      c0 * (b * L.vol) ^ 2 ∧
    axialSum3 ψ ≤ L.vol * (∫ r in L.domain, (‖ψ.psi r‖ ^ 2 - b) ^ 2) := by
  have hv := vol_pos3 L
  let F : (Fin 3 → ℤ) → ℝ := fun n =>
    if n = 0 then 0 else ‖torusRhoHat L ψ.psi n‖ ^ 2
  let G : (Fin 3 → ℤ) → ℝ := fun n =>
    if n = 0 then 0 else kHatZSq (L.kVec n) * ‖torusRhoHat L ψ.psi n‖ ^ 2
  have hs := (torus_parseval_and_rigidity P ψ).2.2.1
  rw [hm, mul_div_cancel_right₀ _ hv.ne'] at hs
  have hF : HasSum F
      (L.vol * (∫ r in L.domain, (‖ψ.psi r‖ ^ 2 - b) ^ 2)) := by
    have hh := hs.mul_left L.vol
    convert hh using 1
    funext n
    dsimp [F]
    split
    · simp
    · field_simp
  have hG0 : ∀ n, 0 ≤ G n := by
    intro n
    dsimp [G]
    split
    · exact le_rfl
    · exact mul_nonneg (kHatZSq_nonneg _) (sq_nonneg _)
  have hGF : ∀ n, G n ≤ F n := by
    intro n
    dsimp [G, F]
    split
    · exact le_rfl
    · exact mul_le_of_le_one_left (sq_nonneg _) (kHatZSq_le_one _)
  have hG : Summable G := Summable.of_nonneg_of_le hG0 hGF hF.summable
  have hbound := hG.tsum_le_tsum hGF hF.summable
  rw [hF.tsum_eq] at hbound
  refine ⟨?_, hbound⟩
  have hsplit :
      (∑' n : Fin 3 → ℤ, if n = 0 then 0 else
        (kHatZSq (L.kVec n) - 1 / 3) * ‖torusRhoHat L ψ.psi n‖ ^ 2) =
      axialSum3 ψ - (1 / 3 : ℝ) *
        (L.vol * (∫ r in L.domain, (‖ψ.psi r‖ ^ 2 - b) ^ 2)) := by
    have hh := hG.hasSum.sub (hF.mul_left (1 / 3 : ℝ))
    have he :
        (fun n : Fin 3 → ℤ => if n = 0 then (0 : ℝ) else
          (kHatZSq (L.kVec n) - 1 / 3) * ‖torusRhoHat L ψ.psi n‖ ^ 2) =
        (fun n => G n - (1 / 3 : ℝ) * F n) := by
      funext n
      dsimp [G, F]
      split <;> ring
    rw [he]
    exact hh.tsum_eq
  unfold torusDipolar
  rw [hsplit, hm]
  field_simp
  <;> ring

private noncomputable def remainder3 (b x : ℝ) : ℝ :=
  x ^ 2 * (x - Real.sqrt b) ^ 2 * (2 * x + Real.sqrt b)

private noncomputable def cost3 (P : PhysicalParams) (b x : ℝ) : ℝ :=
  -(alphaEff P / 2) * (x ^ 2 - b) ^ 2 +
    (2 / 5) * P.gammaQF * (x ^ 5 - Real.sqrt b ^ 5) -
    P.gammaQF * Real.sqrt b ^ 3 * (x ^ 2 - b)

private lemma cost_factor3 (P : PhysicalParams) {b : ℝ} (hb : 0 ≤ b) (x : ℝ) :
    cost3 P b x =
      ((3 / 5) * P.gammaQF * Real.sqrt b - alphaEff P / 2) * (x ^ 2 - b) ^ 2 +
      (P.gammaQF / 5) * remainder3 b x := by
  have ha := Real.sq_sqrt hb
  unfold cost3 remainder3
  generalize Real.sqrt b = a at ha ⊢
  rw [← ha]
  ring

private lemma remainder_nonneg3 (b : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ remainder3 b x := by
  unfold remainder3
  positivity

private lemma cost_integrable3 {L : BoxParams} (P : PhysicalParams) (b : ℝ)
    (ψ : TorusState3D L) (hm : torusMass ψ = b * L.vol) :
    Integrable (fun r => cost3 P b ‖ψ.psi r‖) (volume.restrict L.domain) := by
  letI := box_finite3 L
  have hv := (variance3 ψ hm).1
  have h5 := (norm_five3 ψ).sub (integrable_const (Real.sqrt b ^ 5))
  have h2 := (norm_two3 ψ).sub (integrable_const b)
  exact ((hv.const_mul (-(alphaEff P / 2))).add
    (h5.const_mul ((2 / 5) * P.gammaQF))).sub
      (h2.const_mul (P.gammaQF * Real.sqrt b ^ 3))

private lemma cost_integral3 {L : BoxParams} (P : PhysicalParams) (b : ℝ)
    (ψ : TorusState3D L) (hm : torusMass ψ = b * L.vol) :
    (∫ r in L.domain, cost3 P b ‖ψ.psi r‖) =
      -(alphaEff P / 2) * (∫ r in L.domain, (‖ψ.psi r‖ ^ 2 - b) ^ 2) +
      (2 / 5) * P.gammaQF *
        ((∫ r in L.domain, ‖ψ.psi r‖ ^ 5) - L.vol * Real.sqrt b ^ 5) := by
  letI := box_finite3 L
  have hv := (variance3 ψ hm).1
  have hc5 : Integrable (fun _ : Vec3 => Real.sqrt b ^ 5)
      (volume.restrict L.domain) := integrable_const _
  have hc2 : Integrable (fun _ : Vec3 => b)
      (volume.restrict L.domain) := integrable_const _
  have h5 : Integrable (fun r => ‖ψ.psi r‖ ^ 5 - Real.sqrt b ^ 5)
      (volume.restrict L.domain) := (norm_five3 ψ).sub hc5
  have h2 : Integrable (fun r => ‖ψ.psi r‖ ^ 2 - b)
      (volume.restrict L.domain) := (norm_two3 ψ).sub hc2
  have hA := hv.const_mul (-(alphaEff P / 2))
  have hB := h5.const_mul ((2 / 5) * P.gammaQF)
  have hC := h2.const_mul (P.gammaQF * Real.sqrt b ^ 3)
  have hAB : Integrable (fun r =>
      -(alphaEff P / 2) * (‖ψ.psi r‖ ^ 2 - b) ^ 2 +
      (2 / 5) * P.gammaQF * (‖ψ.psi r‖ ^ 5 - Real.sqrt b ^ 5))
      (volume.restrict L.domain) := hA.add hB
  unfold cost3
  rw [integral_sub hAB hC, integral_add hA hB,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sub (norm_five3 ψ) hc5, integral_sub (norm_two3 ψ) hc2]
  unfold torusMass at hm
  rw [hm]
  simp only [integral_const, smul_eq_mul, box_real3]
  ring

private lemma energy_cost3 {L : BoxParams} (P : PhysicalParams) (c0 : ℝ)
    {b : ℝ} (hb : 0 ≤ b) (ψ : TorusState3D L)
    (hm : torusMass ψ = b * L.vol) :
    torusEnergy P c0 ψ - torusUniformEnergy L P c0 b =
      torusKinetic P ψ + P.Cdd / (2 * L.vol) * axialSum3 ψ +
      (∫ r in L.domain, cost3 P b ‖ψ.psi r‖) := by
  have hd := (dipolar_split3 P c0 b ψ hm).1
  have hl :
      (∫ r in L.domain, (‖ψ.psi r‖ ^ 2) ^ ((5 : ℝ) / 2)) =
      (∫ r in L.domain, ‖ψ.psi r‖ ^ 5) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun r => rpow_sq_five3 (norm_nonneg _)
  unfold torusEnergy torusUniformEnergy torusContact torusLHY
  rw [hd, hl, rpow_five3 hb, cost_integral3 P b ψ hm, (variance3 ψ hm).2]
  unfold alphaEff
  ring

private lemma energy_exact3 {L : BoxParams} (P : PhysicalParams)
    (hgamma : 0 < P.gammaQF) (c0 : ℝ) {b : ℝ} (hb : 0 ≤ b)
    (ψ : TorusState3D L) (hm : torusMass ψ = b * L.vol) :
    torusEnergy P c0 ψ - torusUniformEnergy L P c0 b =
      torusKinetic P ψ +
      ((3 / 5) * P.gammaQF * Real.sqrt b - alphaEff P / 2) *
        (∫ r in L.domain, (‖ψ.psi r‖ ^ 2 - b) ^ 2) +
      P.Cdd / (2 * L.vol) * axialSum3 ψ +
      (P.gammaQF / 5) * (∫ r in L.domain, remainder3 b ‖ψ.psi r‖) := by
  let A := (3 / 5) * P.gammaQF * Real.sqrt b - alphaEff P / 2
  have hA := (variance3 ψ hm).1.const_mul A
  have hcost := cost_integrable3 P b ψ hm
  have hR : Integrable (fun r => P.gammaQF / 5 * remainder3 b ‖ψ.psi r‖)
      (volume.restrict L.domain) := by
    have hh := hcost.sub hA
    refine hh.congr (Filter.Eventually.of_forall fun r => ?_)
    change cost3 P b ‖ψ.psi r‖ - A * (‖ψ.psi r‖ ^ 2 - b) ^ 2 =
      P.gammaQF / 5 * remainder3 b ‖ψ.psi r‖
    rw [cost_factor3 P hb]
    dsimp [A]
    ring
  have he :
      (fun r => cost3 P b ‖ψ.psi r‖) =
      (fun r => A * (‖ψ.psi r‖ ^ 2 - b) ^ 2 +
        P.gammaQF / 5 * remainder3 b ‖ψ.psi r‖) := by
    funext r
    exact cost_factor3 P hb _
  rw [energy_cost3 P c0 hb ψ hm, he, integral_add hA hR,
    integral_const_mul, integral_const_mul]
  dsimp [A]
  ring

private lemma phase_of_kinetic3 {L : BoxParams} (P : PhysicalParams)
    {b : ℝ} (hb : 0 ≤ b) (ψ : TorusState3D L)
    (hm : torusMass ψ = b * L.vol) (hk : torusKinetic P ψ = 0) :
    ∃ θ : ℝ, ∀ᵐ r ∂(volume.restrict L.domain),
      ψ.psi r = Complex.exp (Complex.I * (θ : ℂ)) * ((Real.sqrt b : ℝ) : ℂ) := by
  obtain ⟨c, hc⟩ := (torus_parseval_and_rigidity P ψ).2.2.2.1.mp hk
  have he : torusMass ψ = L.vol * ‖c‖ ^ 2 := by
    unfold torusMass
    calc
      _ = ∫ _ in L.domain, ‖c‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [hc] with r hr
        rw [hr]
      _ = _ := by rw [integral_const, smul_eq_mul, box_real3]
  have hsq : ‖c‖ ^ 2 = b := by
    apply mul_right_cancel₀ (vol_pos3 L).ne'
    rw [mul_comm, ← he, hm]
  have hn : Real.sqrt b = ‖c‖ := by
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨Complex.arg c, ?_⟩
  filter_upwards [hc] with r hr
  rw [hr, hn, mul_comm Complex.I, mul_comm (Complex.exp _)]
  exact (Complex.norm_mul_exp_arg_mul_I c).symm

private lemma energy_of_phase3 {L : BoxParams} (P : PhysicalParams) (c0 : ℝ)
    {b : ℝ} (hb : 0 ≤ b) (ψ : TorusState3D L)
    (hm : torusMass ψ = b * L.vol)
    (hp : ∃ θ : ℝ, ∀ᵐ r ∂(volume.restrict L.domain),
      ψ.psi r = Complex.exp (Complex.I * (θ : ℂ)) * ((Real.sqrt b : ℝ) : ℂ)) :
    torusEnergy P c0 ψ = torusUniformEnergy L P c0 b := by
  obtain ⟨θ, hθ⟩ := hp
  have hk : torusKinetic P ψ = 0 :=
    (torus_parseval_and_rigidity P ψ).2.2.2.1.mpr ⟨_, hθ⟩
  have hn : ∀ᵐ r ∂(volume.restrict L.domain), ‖ψ.psi r‖ = Real.sqrt b := by
    filter_upwards [hθ] with r hr
    rw [hr, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    simp
  have hv : (∫ r in L.domain, (‖ψ.psi r‖ ^ 2 - b) ^ 2) = 0 := by
    calc
      _ = ∫ _ in L.domain, (0 : ℝ) := by
        apply integral_congr_ae
        filter_upwards [hn] with r hr
        rw [hr, Real.sq_sqrt hb]
        ring
      _ = 0 := integral_zero _ _
  have hax := (dipolar_split3 P c0 b ψ hm).2
  rw [hv, mul_zero] at hax
  have ha := le_antisymm hax (axial_nonneg3 ψ)
  have hcost : (∫ r in L.domain, cost3 P b ‖ψ.psi r‖) = 0 := by
    calc
      _ = ∫ _ in L.domain, (0 : ℝ) := by
        apply integral_congr_ae
        filter_upwards [hn] with r hr
        rw [hr]
        unfold cost3
        rw [Real.sq_sqrt hb]
        ring
      _ = 0 := integral_zero _ _
  apply sub_eq_zero.mp
  rw [energy_cost3 P c0 hb ψ hm, hk, ha, hcost]
  ring

private lemma uniform_criterion3 {L : BoxParams} (P : PhysicalParams)
    (hgamma : 0 < P.gammaQF) (c0 : ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hcoef : 0 ≤ (3 / 5) * P.gammaQF * Real.sqrt b - alphaEff P / 2)
    (ψ : TorusState3D L) (hm : torusMass ψ = b * L.vol) :
    torusKinetic P ψ ≤ torusEnergy P c0 ψ - torusUniformEnergy L P c0 b ∧
    (torusEnergy P c0 ψ = torusUniformEnergy L P c0 b ↔
      ∃ θ : ℝ, ∀ᵐ r ∂(volume.restrict L.domain),
        ψ.psi r = Complex.exp (Complex.I * (θ : ℂ)) * ((Real.sqrt b : ℝ) : ℂ)) := by
  have hv := vol_pos3 L
  have hC := P.hCdd
  have h1 : 0 ≤ (∫ r in L.domain, (‖ψ.psi r‖ ^ 2 - b) ^ 2) :=
    integral_nonneg fun _ => sq_nonneg _
  have h2 : 0 ≤ (∫ r in L.domain, remainder3 b ‖ψ.psi r‖) :=
    integral_nonneg fun _ => remainder_nonneg3 _ (norm_nonneg _)
  have h3 := axial_nonneg3 ψ
  have hbound : torusKinetic P ψ ≤
      torusEnergy P c0 ψ - torusUniformEnergy L P c0 b := by
    rw [energy_exact3 P hgamma c0 hb ψ hm]
    exact le_trans (le_add_of_nonneg_right (mul_nonneg hcoef h1))
      (le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity) h3))
        (le_add_of_nonneg_right (mul_nonneg (by positivity) h2)))
  refine ⟨hbound, ?_, energy_of_phase3 P c0 hb ψ hm⟩
  intro he
  apply phase_of_kinetic3 P hb ψ hm
  rw [he, sub_self] at hbound
  exact le_antisymm hbound (kinetic_nonneg3 P ψ)

private noncomputable def wgGradient3 {Lx : ℝ} {V : ℝ → ℝ → ℝ}
    (ψ : WaveguideState3D Lx V) : ℝ :=
  (∫ r in waveguideDomain Lx, ‖ψ.grad r 0‖ ^ 2) +
  (∫ r in waveguideDomain Lx, ‖ψ.grad r 1‖ ^ 2) +
  (∫ r in waveguideDomain Lx, ‖ψ.grad r 2‖ ^ 2)

private noncomputable def wgFourth3 {Lx : ℝ} {V : ℝ → ℝ → ℝ}
    (ψ : WaveguideState3D Lx V) : ℝ :=
  ∫ r in waveguideDomain Lx, (‖ψ.psi r‖ ^ 2) ^ 2

private noncomputable def wgFifth3 {Lx : ℝ} {V : ℝ → ℝ → ℝ}
    (ψ : WaveguideState3D Lx V) : ℝ :=
  ∫ r in waveguideDomain Lx, (‖ψ.psi r‖ ^ 2) ^ ((5 : ℝ) / 2)

private noncomputable def wgPotential3 {Lx : ℝ} {V : ℝ → ℝ → ℝ}
    (ψ : WaveguideState3D Lx V) : ℝ :=
  ∫ r in waveguideDomain Lx, V (r 1) (r 2) * ‖ψ.psi r‖ ^ 2

private noncomputable def wgSpectrum3 {Lx : ℝ} {V : ℝ → ℝ → ℝ}
    (ψ : WaveguideState3D Lx V) : ℝ :=
  ∑' nx : ℤ,
    (∫ ky : ℝ, ∫ kz : ℝ,
      (kHatZSq (WithLp.toLp 2 ![2 * Real.pi * (nx : ℝ) / Lx, ky, kz]) - 1 / 3) *
        ‖waveguideRhoHat Lx ψ.psi nx ky kz‖ ^ 2) / (2 * Real.pi) ^ 2

private noncomputable def xyz3 (p : ℝ × ℝ × ℝ) : Vec3 :=
  WithLp.toLp 2 ![p.1, p.2.1, p.2.2]

open MeasureTheory.Measure in
private lemma xyz_volume3 : MeasurePreserving xyz3 volume volume := by
  let E := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  let F := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have hE : MeasurePreserving E.symm volume volume :=
    (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).symm
  have hF : MeasurePreserving F.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  let g : ℝ × ℝ × ℝ → ℝ × (Fin 2 → ℝ) :=
    fun p => (p.1, E.symm p.2)
  have hg : MeasurePreserving g volume volume := by
    have hgm : Measurable g :=
      measurable_fst.prodMk (E.symm.measurable.comp measurable_snd)
    refine ⟨hgm, ?_⟩
    change ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))).map g =
      (volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))
    refine (Measure.prod_eq fun s t hs ht => ?_).symm
    rw [Measure.map_apply hgm (hs.prod ht)]
    change ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ)))
      (s ×ˢ (E.symm ⁻¹' t)) = _
    rw [Measure.prod_prod, ← Measure.map_apply E.symm.measurable ht, hE.map_eq]
  have hvec : MeasurePreserving
      (fun p : ℝ × ℝ × ℝ => ![p.1, p.2.1, p.2.2]) volume volume := by
    have he : (fun p : ℝ × ℝ × ℝ => ![p.1, p.2.1, p.2.2]) =
        F.symm ∘ g := by
      funext p
      apply F.injective
      rw [Function.comp_apply, MeasurableEquiv.apply_symm_apply]
      apply Prod.ext
      · rfl
      · apply E.injective
        change _ = E (E.symm p.2)
        rw [MeasurableEquiv.apply_symm_apply]
        rfl
    rw [he]
    exact hF.comp hg
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin 3)).symm.comp hvec

private lemma xyz_measure3 (a : ℝ) (s t : Set ℝ)
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    MeasurePreserving xyz3
      ((volume.restrict (Set.Ioc 0 a)).prod
        ((volume.restrict s).prod (volume.restrict t)))
      (volume.restrict {r : Vec3 |
        0 ≤ r 0 ∧ r 0 < a ∧ r 1 ∈ s ∧ r 2 ∈ t}) := by
  let D := {r : Vec3 | 0 ≤ r 0 ∧ r 0 < a ∧ r 1 ∈ s ∧ r 2 ∈ t}
  have hcoord (i : Fin 3) : Measurable (fun r : Vec3 => r i) :=
    (measurable_pi_apply i).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
        (Fin 3)).measurable
  have hD : MeasurableSet D :=
    (measurableSet_le measurable_const (hcoord 0)).inter
      ((measurableSet_lt (hcoord 0) measurable_const).inter
        ((hs.preimage (hcoord 1)).inter (ht.preimage (hcoord 2))))
  have hc : (volume.restrict (Set.Ioc (0 : ℝ) a)) =
      volume.restrict (Set.Ico 0 a) :=
    Measure.restrict_congr_set Ico_ae_eq_Ioc.symm
  rw [hc]
  first
  | rw [Measure.prod_restrict, Measure.prod_restrict]
  | rw [← Measure.prod_restrict, ← Measure.prod_restrict]
  have hpre : (Set.Ico 0 a ×ˢ s ×ˢ t) = xyz3 ⁻¹' D := by
    ext p
    change (0 ≤ p.1 ∧ p.1 < a) ∧ p.2.1 ∈ s ∧ p.2.2 ∈ t ↔
      0 ≤ p.1 ∧ p.1 < a ∧ p.2.1 ∈ s ∧ p.2.2 ∈ t
    exact and_assoc
  rw [hpre]
  change MeasurePreserving xyz3
    ((volume : Measure (ℝ × ℝ × ℝ)).restrict (xyz3 ⁻¹' D))
    (volume.restrict D)
  have hp := xyz_volume3
  refine ⟨hp.measurable, ?_⟩
  ext1 U hU
  rw [Measure.map_apply hp.measurable hU,
    Measure.restrict_apply (hp.measurable hU), Measure.restrict_apply hU,
    ← Set.preimage_inter, ← Measure.map_apply hp.measurable (hU.inter hD),
    hp.map_eq]

private lemma xyz_integral3 {μ : Measure (ℝ × ℝ × ℝ)} {ν : Measure Vec3}
    (hp : MeasurePreserving xyz3 μ ν) {f : Vec3 → ℝ}
    (hf : Integrable f ν) :
    Integrable (fun p => f (xyz3 p)) μ ∧
    (∫ r, f r ∂ν) = ∫ p, f (xyz3 p) ∂μ := by
  rw [← hp.map_eq] at hf ⊢
  refine ⟨?_, integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable⟩
  exact (integrable_map_measure hf.aestronglyMeasurable
    hp.measurable.aemeasurable).mp hf

private noncomputable abbrev planeMeasure3 : Measure (ℝ × ℝ) :=
  (volume : Measure ℝ).prod (volume : Measure ℝ)

private noncomputable def wgSlice3 (a : ℝ) (f : Vec3 → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ x in Set.Ioc 0 a, f (xyz3 (x, p))

private lemma wg_fubini3 {a : ℝ} {f : Vec3 → ℝ}
    (hf : Integrable f (volume.restrict (waveguideDomain a))) :
    (∀ᵐ p ∂planeMeasure3,
      Integrable (fun x => f (xyz3 (x, p))) (volume.restrict (Set.Ioc 0 a))) ∧
    Integrable (wgSlice3 a f) planeMeasure3 ∧
    (∫ p, wgSlice3 a f p ∂planeMeasure3) =
      ∫ r in waveguideDomain a, f r := by
  have hp : MeasurePreserving xyz3
      ((volume.restrict (Set.Ioc 0 a)).prod planeMeasure3)
      (volume.restrict (waveguideDomain a)) := by
    simpa only [Set.mem_univ, and_true, Measure.restrict_univ,
      waveguideDomain, planeMeasure3] using
      xyz_measure3 a Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
  obtain ⟨hi, he⟩ := xyz_integral3 hp hf
  refine ⟨?_, ?_, ?_⟩
  · first
    | exact hi.prod_left_ae
    | exact hi.prod_right_ae
  · unfold wgSlice3
    first
    | exact hi.integral_prod_right
    | exact hi.integral_prod_left
  · unfold wgSlice3
    rw [he, integral_prod_symm _ hi]

private lemma wg_two3 {a : ℝ} {V : ℝ → ℝ → ℝ}
    (ψ : WaveguideState3D a V) :
    Integrable (fun r => ‖ψ.psi r‖ ^ 2)
      (volume.restrict (waveguideDomain a)) := by
  have h := ψ.memLp_psi.integrable_norm_rpow (by norm_num) (by norm_num)
  have e : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num
  rw [e] at h
  simpa only [Real.rpow_natCast] using h

private lemma wg_four3 {a : ℝ} {V : ℝ → ℝ → ℝ}
    (ψ : WaveguideState3D a V) :
    Integrable (fun r => (‖ψ.psi r‖ ^ 2) ^ 2)
      (volume.restrict (waveguideDomain a)) := by
  have h := ψ.memLp_four.integrable_norm_rpow (by norm_num) (by norm_num)
  have e : (4 : ENNReal).toReal = ((4 : ℕ) : ℝ) := by norm_num
  rw [e] at h
  simp only [Real.rpow_natCast] at h
  simpa only [← pow_mul] using h

private lemma wg_five3 {a : ℝ} {V : ℝ → ℝ → ℝ}
    (ψ : WaveguideState3D a V) :
    Integrable (fun r => (‖ψ.psi r‖ ^ 2) ^ ((5 : ℝ) / 2))
      (volume.restrict (waveguideDomain a)) := by
  have h := ψ.memLp_five.integrable_norm_rpow (by norm_num) (by norm_num)
  have e : (5 : ENNReal).toReal = ((5 : ℕ) : ℝ) := by norm_num
  rw [e] at h
  simp only [Real.rpow_natCast] at h
  refine h.congr (Filter.Eventually.of_forall fun r => ?_)
  exact (rpow_sq_five3 (norm_nonneg _)).symm

private lemma wg_density_eq3 {a : ℝ} {V : ℝ → ℝ → ℝ}
    (ψ u : WaveguideState3D a V)
    (hu : ∀ r : Vec3, u.psi r =
      ((Real.sqrt (waveguideRhoBar a ψ.psi (r 1) (r 2)) : ℝ) : ℂ))
    (r : Vec3) :
    ‖u.psi r‖ ^ 2 = waveguideRhoBar a ψ.psi (r 1) (r 2) := by
  have hb : 0 ≤ waveguideRhoBar a ψ.psi (r 1) (r 2) := by
    unfold waveguideRhoBar
    rw [intervalIntegral.integral_of_le ψ.hLx.le]
    exact mul_nonneg (inv_nonneg.mpr ψ.hLx.le)
      (integral_nonneg fun _ => sq_nonneg _)
  rw [hu, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hb]

private lemma wg_mean_zero3 {a : ℝ} {V : ℝ → ℝ → ℝ}
    (ψ u : WaveguideState3D a V)
    (hu : ∀ r : Vec3, u.psi r =
      ((Real.sqrt (waveguideRhoBar a ψ.psi (r 1) (r 2)) : ℝ) : ℂ)) :
    ∀ᵐ p ∂planeMeasure3,
      wgSlice3 a (fun r => ‖ψ.psi r‖ ^ 2 - ‖u.psi r‖ ^ 2) p = 0 := by
  have ha := ψ.hLx
  have hreal : (volume.restrict (Set.Ioc (0 : ℝ) a)).real Set.univ = a := by
    simp [Measure.real, Real.volume_Ioc, ha.le]
  filter_upwards [(wg_fubini3 (wg_two3 ψ)).1,
    (wg_fubini3 (wg_two3 u)).1] with p hψ hu'
  unfold wgSlice3
  rw [integral_sub hψ hu']
  have he : (fun x : ℝ => ‖u.psi (xyz3 (x, p))‖ ^ 2) =
      (fun _ : ℝ => waveguideRhoBar a ψ.psi p.1 p.2) := by
    funext x
    exact wg_density_eq3 ψ u hu _
  rw [he, integral_const, smul_eq_mul, hreal]
  unfold waveguideRhoBar
  rw [intervalIntegral.integral_of_le ha.le, mul_inv_cancel_left₀ ha.ne']
  exact sub_self _

private lemma wg_potential_eq3 {a : ℝ} {V : ℝ → ℝ → ℝ}
    (ψ u : WaveguideState3D a V)
    (hu : ∀ r : Vec3, u.psi r =
      ((Real.sqrt (waveguideRhoBar a ψ.psi (r 1) (r 2)) : ℝ) : ℂ)) :
    wgPotential3 u = wgPotential3 ψ := by
  let f := fun r : Vec3 =>
    V (r 1) (r 2) * ‖ψ.psi r‖ ^ 2 - V (r 1) (r 2) * ‖u.psi r‖ ^ 2
  have hf : Integrable f (volume.restrict (waveguideDomain a)) :=
    ψ.integrable_V.sub u.integrable_V
  have he : wgSlice3 a f =ᵐ[planeMeasure3] (fun _ => 0) := by
    filter_upwards [wg_mean_zero3 ψ u hu] with p hp
    have hfun : (fun x : ℝ => f (xyz3 (x, p))) =
        (fun x : ℝ => V p.1 p.2 *
          (‖ψ.psi (xyz3 (x, p))‖ ^ 2 - ‖u.psi (xyz3 (x, p))‖ ^ 2)) := by
      funext x
      rw [mul_sub]
      rfl
    unfold wgSlice3 at hp ⊢
    rw [hfun, integral_const_mul, hp, mul_zero]
  have hi := (wg_fubini3 hf).2.2
  rw [integral_congr_ae he, integral_zero] at hi
  unfold f at hi
  rw [integral_sub ψ.integrable_V u.integrable_V] at hi
  exact (sub_eq_zero.mp hi.symm).symm

private lemma tangent_integral3 {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ} (d : ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hm : (∫ x, g x ∂μ) = 0)
    (ht : ∀ x, 0 ≤ f x - d * g x ∧ (f x - d * g x = 0 → g x = 0)) :
    0 ≤ (∫ x, f x ∂μ) ∧
    ((∫ x, f x ∂μ) = 0 → (∫ x, |g x| ∂μ) = 0) := by
  have hi : Integrable (fun x => f x - d * g x) μ :=
    hf.sub (hg.const_mul d)
  have he : (∫ x, f x - d * g x ∂μ) = ∫ x, f x ∂μ := by
    rw [integral_sub hf (hg.const_mul d), integral_const_mul, hm,
      mul_zero, sub_zero]
  have hn : 0 ≤ᵐ[μ] (fun x => f x - d * g x) :=
    Filter.Eventually.of_forall fun x => (ht x).1
  constructor
  · rw [← he]
    exact integral_nonneg_of_ae hn
  · intro hz
    have hae := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp (he.trans hz)
    have hzero : (fun x => |g x|) =ᵐ[μ] (fun _ => 0) := by
      filter_upwards [hae] with x hx
      rw [(ht x).2 hx, abs_zero]
    rw [integral_congr_ae hzero, integral_zero]

private lemma wg_tangent3 {a : ℝ} {V : ℝ → ℝ → ℝ}
    (ψ u : WaveguideState3D a V)
    (hu : ∀ r : Vec3, u.psi r =
      ((Real.sqrt (waveguideRhoBar a ψ.psi (r 1) (r 2)) : ℝ) : ℂ))
    (F D : ℝ → ℝ)
    (hF : ∀ w : WaveguideState3D a V,
      Integrable (fun r => F (‖w.psi r‖ ^ 2))
        (volume.restrict (waveguideDomain a)))
    (ht : ∀ x b : ℝ, 0 ≤ x → 0 ≤ b →
      0 ≤ F x - F b - D b * (x - b) ∧
      (F x - F b - D b * (x - b) = 0 → x - b = 0)) :
    (∫ r in waveguideDomain a, F (‖u.psi r‖ ^ 2)) ≤
      (∫ r in waveguideDomain a, F (‖ψ.psi r‖ ^ 2)) ∧
    ((∫ r in waveguideDomain a, F (‖u.psi r‖ ^ 2)) =
      (∫ r in waveguideDomain a, F (‖ψ.psi r‖ ^ 2)) →
      ∀ᵐ r ∂(volume.restrict (waveguideDomain a)),
        ‖ψ.psi r‖ ^ 2 = waveguideRhoBar a ψ.psi (r 1) (r 2)) := by
  let f := fun r : Vec3 => F (‖ψ.psi r‖ ^ 2) - F (‖u.psi r‖ ^ 2)
  let g := fun r : Vec3 => ‖ψ.psi r‖ ^ 2 - ‖u.psi r‖ ^ 2
  have hf : Integrable f (volume.restrict (waveguideDomain a)) :=
    (hF ψ).sub (hF u)
  have hg : Integrable g (volume.restrict (waveguideDomain a)) :=
    (wg_two3 ψ).sub (wg_two3 u)
  obtain ⟨hfa, hfi, hfe⟩ := wg_fubini3 hf
  have hga := (wg_fubini3 hg).1
  have hpt : ∀ᵐ p ∂planeMeasure3,
      0 ≤ wgSlice3 a f p ∧
      (wgSlice3 a f p = 0 → wgSlice3 a (fun r => |g r|) p = 0) := by
    filter_upwards [hfa, hga, wg_mean_zero3 ψ u hu] with p hfp hgp hmp
    refine tangent_integral3 (D (waveguideRhoBar a ψ.psi p.1 p.2))
      hfp hgp hmp ?_
    intro x
    have hb : ‖u.psi (xyz3 (x, p))‖ ^ 2 =
        waveguideRhoBar a ψ.psi p.1 p.2 :=
      wg_density_eq3 ψ u hu _
    dsimp only [f, g]
    rw [← hb]
    exact ht _ _ (sq_nonneg _) (sq_nonneg _)
  have hn : 0 ≤ᵐ[planeMeasure3] wgSlice3 a f :=
    hpt.mono fun _ hp => hp.1
  have he : (∫ p, wgSlice3 a f p ∂planeMeasure3) =
      (∫ r in waveguideDomain a, F (‖ψ.psi r‖ ^ 2)) -
      (∫ r in waveguideDomain a, F (‖u.psi r‖ ^ 2)) := by
    rw [hfe]
    exact integral_sub (hF ψ) (hF u)
  constructor
  · apply sub_nonneg.mp
    rw [← he]
    exact integral_nonneg_of_ae hn
  · intro heq
    rw [heq, sub_self] at he
    have hz := (integral_eq_zero_iff_of_nonneg_ae hn hfi).mp he
    have haez : wgSlice3 a (fun r => |g r|) =ᵐ[planeMeasure3]
        (fun _ => 0) := by
      filter_upwards [hpt, hz] with p hp hpz
      exact hp.2 hpz
    have habs : Integrable (fun r => |g r|)
        (volume.restrict (waveguideDomain a)) := hg.abs
    have hi := (wg_fubini3 habs).2.2
    rw [integral_congr_ae haez, integral_zero] at hi
    have hgn : 0 ≤ᵐ[volume.restrict (waveguideDomain a)] (fun r => |g r|) :=
      Filter.Eventually.of_forall fun _ => abs_nonneg _
    have hg0 := (integral_eq_zero_iff_of_nonneg_ae hgn habs).mp hi.symm
    filter_upwards [hg0] with r hr
    have hgr : g r = 0 := abs_eq_zero.mp hr
    exact (sub_eq_zero.mp hgr).trans (wg_density_eq3 ψ u hu r)

private lemma wg_fifth_tangent3 (x b : ℝ) (hx : 0 ≤ x) (hb : 0 ≤ b) :
    0 ≤ x ^ ((5 : ℝ) / 2) - b ^ ((5 : ℝ) / 2) -
      (5 / 2 * b ^ ((3 : ℝ) / 2)) * (x - b) ∧
    (x ^ ((5 : ℝ) / 2) - b ^ ((5 : ℝ) / 2) -
      (5 / 2 * b ^ ((3 : ℝ) / 2)) * (x - b) = 0 → x - b = 0) := by
  have h := lhy_algebraic_identity hx hb
  have hr : 0 ≤ (1 / 5 : ℝ) * x * (Real.sqrt x - Real.sqrt b) ^ 2 *
      (2 * Real.sqrt x + Real.sqrt b) := by positivity
  have ht : 0 ≤ (3 / 5 : ℝ) * b ^ ((1 : ℝ) / 2) * (x - b) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hb _)) (sq_nonneg _)
  constructor
  · linarith only [h, hr, ht]
  · intro he
    rcases hb.eq_or_lt with hb0 | hb0
    · subst b
      rw [Real.zero_rpow (by norm_num : (5 : ℝ) / 2 ≠ 0),
        Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0),
        mul_zero, zero_mul, sub_zero, sub_zero] at he
      rw [sub_zero]
      by_contra hne
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne hx (Ne.symm hne))
        ((5 : ℝ) / 2)).ne' he
    · by_contra hne
      have hp := mul_pos
        (mul_pos (by norm_num : (0 : ℝ) < 3 / 5)
          (Real.rpow_pos_of_pos hb0 ((1 : ℝ) / 2)))
        (sq_pos_of_ne_zero hne)
      linarith only [h, hr, hp, he]

-- (wg_gradient_average3 and wg_average3 moved below wg_spectral3 to share 2D helpers)

private noncomputable def toVec2Equiv3 : ℝ × ℝ ≃ᵐ Vec2 :=
  (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm.trans
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private noncomputable def toVec23 (p : ℝ × ℝ) : Vec2 :=
  WithLp.toLp 2 ![p.1, p.2]

private lemma toVec2Equiv3_apply (p : ℝ × ℝ) : toVec2Equiv3 p = toVec23 p := by
  ext i; fin_cases i <;> rfl

private lemma toVec2Equiv3_symm_apply (q : Vec2) : toVec2Equiv3.symm q = (q 0, q 1) := by
  apply toVec2Equiv3.injective
  rw [toVec2Equiv3.apply_symm_apply, toVec2Equiv3_apply]
  ext i; fin_cases i <;> rfl

open MeasureTheory.Measure in
private lemma toVec2Equiv_mp3 : MeasurePreserving toVec2Equiv3 planeMeasure3 volume := by
  have hE : MeasurePreserving (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm
      planeMeasure3 volume :=
    (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).symm
  have hT : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  exact hT.comp hE

private lemma toVec2_mp3 : MeasurePreserving toVec23 planeMeasure3 volume := by
  have heq : (toVec2Equiv3 : ℝ × ℝ → Vec2) = toVec23 := funext toVec2Equiv3_apply
  simpa only [heq] using toVec2Equiv_mp3

private lemma fourier2_swap3 (f g : Vec2 → ℂ)
    (hf : Integrable f volume) (hg : Integrable g volume) :
    (∫ x : Vec2, f x * (FourierTransform.fourier g : Vec2 → ℂ) x) =
      ∫ y : Vec2, (FourierTransform.fourier f : Vec2 → ℂ) y * g y := by
  have h1 := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ Vec2) (μ := volume) (ν := volume)
    (f := g) (g := f) Real.continuous_fourierChar continuous_inner hg hf
  have hsym : ∀ x : Vec2,
      VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ Vec2).flip f x =
        (FourierTransform.fourier f : Vec2 → ℂ) x := by
    intro x
    change (∫ y : Vec2, Real.fourierChar (-(inner ℝ x y)) • f y) =
      ∫ y : Vec2, Real.fourierChar (-(inner ℝ y x)) • f y
    congr 1; funext y; rw [real_inner_comm]
  have hsym2 : ∀ ξ : Vec2,
      VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ Vec2) g ξ =
        (FourierTransform.fourier g : Vec2 → ℂ) ξ := fun _ => rfl
  have h2 : (∫ x : Vec2, (FourierTransform.fourier g : Vec2 → ℂ) x * f x) =
      ∫ y : Vec2, g y * (FourierTransform.fourier f : Vec2 → ℂ) y := by
    simpa only [smul_eq_mul, hsym, hsym2] using h1
  calc
    (∫ x : Vec2, f x * (FourierTransform.fourier g : Vec2 → ℂ) x)
      = ∫ x : Vec2, (FourierTransform.fourier g : Vec2 → ℂ) x * f x := by
        congr 1; funext x; rw [mul_comm]
    _ = ∫ y : Vec2, g y * (FourierTransform.fourier f : Vec2 → ℂ) y := h2
    _ = ∫ y : Vec2, (FourierTransform.fourier f : Vec2 → ℂ) y * g y := by
        congr 1; funext y; rw [mul_comm]

private lemma fourier2_cont3 (f : Vec2 → ℂ) (hf : Integrable f volume) :
    Continuous (FourierTransform.fourier f : Vec2 → ℂ) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf

private lemma fourier2_ae_L23 (f : Vec2 → ℂ) (h₁ : Integrable f volume)
    (hf : MemLp f 2 volume) :
    (FourierTransform.fourier f : Vec2 → ℂ) =ᵐ[volume]
      (FourierTransform.fourier (hf.toLp f) : Vec2 → ℂ) := by
  let u : Lp (α := Vec2) ℂ 2 volume := hf.toLp f
  let v : Lp (α := Vec2) ℂ 2 volume := FourierTransform.fourier u
  have hu : (u : Vec2 → ℂ) =ᵐ[volume] f := hf.coeFn_toLp
  have hv : LocallyIntegrable (v : Vec2 → ℂ) volume :=
    (Lp.memLp v).locallyIntegrable (by norm_num)
  apply ae_eq_of_integral_contDiff_smul_eq
    (fourier2_cont3 f h₁).locallyIntegrable hv
  intro φ hφ hc
  let p : Vec2 → ℂ := fun x => (φ x : ℂ)
  have hp : HasCompactSupport p := by
    simpa [p, HasCompactSupport, tsupport, Function.support] using hc
  have hd := Complex.ofRealLI.toContinuousLinearMap.contDiff.comp hφ
  let g : SchwartzMap Vec2 ℂ := hp.toSchwartzMap hd
  have hg : Integrable (g : Vec2 → ℂ) volume :=
    hd.continuous.integrable_of_hasCompactSupport hp
  have hdist := DFunLike.congr_fun (Lp.fourier_toTemperedDistribution_eq u) g
  have he :
      (∫ x : Vec2, (FourierTransform.fourier (g : Vec2 → ℂ) : Vec2 → ℂ) x • u x) =
        ∫ x : Vec2, g x • v x := by
    have htest : Lp.toTemperedDistribution u (FourierTransform.fourier g) =
        Lp.toTemperedDistribution v g := by
      first | exact hdist | exact hdist.symm
    rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply] at htest
    exact htest
  simp only [smul_eq_mul] at he
  simp only [Complex.real_smul]
  change (∫ x : Vec2, g x * (FourierTransform.fourier f : Vec2 → ℂ) x) =
    ∫ x : Vec2, g x * v x
  rw [fourier2_swap3 _ _ hg h₁, ← he]
  apply integral_congr_ae
  filter_upwards [hu] with x hx
  rw [hx]

private lemma plancherel2_wg3 (f : Vec2 → ℂ)
    (h₁ : Integrable f volume)
    (h₂ : Integrable (fun q : Vec2 => ‖f q‖ ^ 2) volume) :
    let F : Vec2 → ℂ := fun k =>
      ∫ q : Vec2, Complex.exp (-Complex.I * ((inner ℝ k q : ℝ) : ℂ)) * f q
    Integrable (fun k : Vec2 => ‖F k‖ ^ 2) volume ∧
    ((∫ k : Vec2, ‖F k‖ ^ 2) / (2 * Real.pi) ^ 2) = ∫ q : Vec2, ‖f q‖ ^ 2 := by
  intro F
  have hf : MemLp f 2 volume :=
    (memLp_two_iff_integrable_sq_norm h₁.aestronglyMeasurable).mpr h₂
  let u : Lp (α := Vec2) ℂ 2 volume := hf.toLp f
  let v : Lp (α := Vec2) ℂ 2 volume := FourierTransform.fourier u
  have hu : (u : Vec2 → ℂ) =ᵐ[volume] f := hf.coeFn_toLp
  have hF_eq (k : Vec2) :
      F ((2 * Real.pi) • k) = (FourierTransform.fourier f : Vec2 → ℂ) k := by
    change (∫ q : Vec2, Complex.exp (-Complex.I * ((inner ℝ ((2 * Real.pi) • k) q : ℝ) : ℂ)) * f q) =
      ∫ q : Vec2, Real.fourierChar (-(inner ℝ q k)) • f q
    congr 1; funext q
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, real_inner_smul_left,
      real_inner_comm q k]
    congr 1; congr 1
    push_cast; ring
  have hv_ae : (fun k : Vec2 => F ((2 * Real.pi) • k)) =ᵐ[volume] (v : Vec2 → ℂ) := by
    simpa only [hF_eq] using fourier2_ae_L23 f h₁ hf
  have hL2_inner (g : Lp (α := Vec2) ℂ 2 volume) :
      inner ℂ g g = ((∫ x : Vec2, ‖g x‖ ^ 2 : ℝ) : ℂ) := by
    change (∫ x : Vec2, inner ℂ (g x) (g x)) = _
    have hcast :
        (∫ x : Vec2, ((‖g x‖ ^ 2 : ℝ) : ℂ)) =
          ((∫ x : Vec2, ‖g x‖ ^ 2 : ℝ) : ℂ) :=
      Complex.ofRealLI.integral_comp_comm (fun x : Vec2 => ‖g x‖ ^ 2)
    rw [← hcast]
    apply integral_congr_ae
    filter_upwards with x
    rw [inner_self_eq_norm_sq_to_K]
    exact (Complex.ofReal_pow ‖g x‖ 2).symm
  have hi : inner ℂ v v = inner ℂ u u := Lp.inner_fourier_eq u u
  rw [hL2_inner v, hL2_inner u] at hi
  have hv_sq : Integrable (fun k : Vec2 => ‖v k‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp v).aestronglyMeasurable).mp (Lp.memLp v)
  have hnorm_ae : (fun k : Vec2 => ‖F ((2 * Real.pi) • k)‖ ^ 2) =ᵐ[volume]
      (fun k : Vec2 => ‖v k‖ ^ 2) :=
    hv_ae.mono fun _ hk => congrArg (fun z : ℂ => ‖z‖ ^ 2) hk
  have hF_dil_int : Integrable (fun k : Vec2 => ‖F ((2 * Real.pi) • k)‖ ^ 2) volume :=
    hv_sq.congr hnorm_ae.symm
  have hF_dil_eq : (∫ k : Vec2, ‖F ((2 * Real.pi) • k)‖ ^ 2) = ∫ q : Vec2, ‖f q‖ ^ 2 := by
    rw [integral_congr_ae hnorm_ae]
    have hre := Complex.ofReal_injective hi
    rw [hre]
    apply integral_congr_ae
    filter_upwards [hu] with q hq
    rw [hq]
  have hp : (2 * Real.pi) ≠ 0 := by positivity
  have hF_int : Integrable (fun k : Vec2 => ‖F k‖ ^ 2) volume := by
    have hcomp : Integrable (fun k : Vec2 => ‖F ((2 * Real.pi) • ((2 * Real.pi)⁻¹ • k))‖ ^ 2) volume :=
      hF_dil_int.comp_smul (inv_ne_zero hp)
    refine hcomp.congr (Filter.Eventually.of_forall fun k => ?_)
    dsimp only
    rw [smul_smul, mul_inv_cancel₀ hp, one_smul]
  refine ⟨hF_int, ?_⟩
  have hd := Measure.integral_comp_smul (μ := (volume : Measure Vec2))
    (f := fun k : Vec2 => ‖F k‖ ^ 2) (2 * Real.pi)
  have hfin : Module.finrank ℝ Vec2 = 2 := by
    simp [Vec2, finrank_euclideanSpace_fin]
  rw [hfin] at hd
  simp only [smul_eq_mul, abs_inv, abs_pow, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hd
  rw [← hF_dil_eq, hd]
  ring

private lemma int_comp_mp3 {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] {μ : Measure X} {ν : Measure Y} {g : X → Y}
    (hg : MeasurePreserving g μ ν) {f : Y → E} (hf : Integrable f ν) :
    Integrable (f ∘ g) μ := by
  rw [← hg.map_eq] at hf
  exact (integrable_map_measure hf.aestronglyMeasurable hg.measurable.aemeasurable).mp hf

private lemma interval_norm_sq_le3 {a : ℝ} (ha : 0 < a) {g : ℝ → ℂ}
    (hg1 : Integrable g (volume.restrict (Set.Ioc 0 a)))
    (hg2 : Integrable (fun x => ‖g x‖ ^ 2) (volume.restrict (Set.Ioc 0 a))) :
    ‖∫ x in Set.Ioc 0 a, g x‖ ^ 2 ≤ a * (∫ x in Set.Ioc 0 a, ‖g x‖ ^ 2) := by
  have hreal : (volume.restrict (Set.Ioc (0 : ℝ) a)).real Set.univ = a := by
    simp [Measure.real, Real.volume_Ioc, ha.le]
  let t : ℝ := (∫ x in Set.Ioc 0 a, ‖g x‖) / a
  have hnonneg : 0 ≤ ∫ x in Set.Ioc 0 a, (‖g x‖ - t) ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) a)) := by
    constructor; simp [Real.volume_Ioc]
  have hsh := (shifted_square3 hg1.norm hg2 t).2
  rw [hreal] at hsh
  have h1 : (∫ x in Set.Ioc 0 a, ‖g x‖) ^ 2 ≤ a * (∫ x in Set.Ioc 0 a, ‖g x‖ ^ 2) := by
    have ht : t * a = ∫ x in Set.Ioc 0 a, ‖g x‖ := div_mul_cancel₀ _ ha.ne'
    have hge : 0 ≤ (∫ x in Set.Ioc 0 a, ‖g x‖ ^ 2) - 2 * t * (∫ x in Set.Ioc 0 a, ‖g x‖) +
        a * t ^ 2 := by linarith [hnonneg, hsh]
    have hmul := mul_nonneg ha.le hge
    nlinarith [ht, hmul]
  have hnorm : ‖∫ x in Set.Ioc 0 a, g x‖ ≤ ∫ x in Set.Ioc 0 a, ‖g x‖ :=
    norm_integral_le_integral_norm _
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans h1

private lemma wg_spectral3 {Lx : ℝ} {V : ℝ → ℝ → ℝ}
    (ψ u : WaveguideState3D Lx V)
    (hu : ∀ r : Vec3, u.psi r =
      ((Real.sqrt (waveguideRhoBar Lx ψ.psi (r 1) (r 2)) : ℝ) : ℂ)) :
    -(Lx / 3) * (wgFourth3 ψ - wgFourth3 u) ≤
      wgSpectrum3 ψ - wgSpectrum3 u := by
  have hL : 0 < Lx := ψ.hLx
  let slice (w : WaveguideState3D Lx V) (nx : ℤ) (q : Vec2) : ℂ :=
    ∫ x in Set.Ioc 0 Lx,
      Complex.exp (-Complex.I * ((2 * Real.pi * (nx : ℝ) / Lx * x : ℝ) : ℂ)) *
        ((‖w.psi (xyz3 (x, q 0, q 1))‖ ^ 2 : ℝ) : ℂ)
  have hslice_eq (w : WaveguideState3D Lx V) (nx : ℤ) (ky kz : ℝ) :
      waveguideRhoHat Lx w.psi nx ky kz =
        ∫ q : Vec2, Complex.exp (-Complex.I * ((inner ℝ (toVec23 (ky, kz)) q : ℝ) : ℂ)) *
          slice w nx q := by
    let k : Vec3 := WithLp.toLp 2 ![2 * Real.pi * (nx : ℝ) / Lx, ky, kz]
    let f : Vec3 → ℂ := fun r =>
      Complex.exp (-Complex.I * ((inner ℝ k r : ℝ) : ℂ)) * ((‖w.psi r‖ ^ 2 : ℝ) : ℂ)
    have hfi : Integrable f (volume.restrict (waveguideDomain Lx)) := by
      have h2 := wg_two3 w
      refine Integrable.mono' h2 ?_ (Filter.Eventually.of_forall fun r => ?_)
      · have hmeas : AEStronglyMeasurable (fun r : Vec3 => ((‖w.psi r‖ ^ 2 : ℝ) : ℂ))
            (volume.restrict (waveguideDomain Lx)) :=
          Complex.continuous_ofReal.comp_aestronglyMeasurable h2.aestronglyMeasurable
        have hexp : Continuous (fun r : Vec3 =>
            Complex.exp (-Complex.I * ((inner ℝ k r : ℝ) : ℂ))) := by
          have : Continuous (fun r : Vec3 => inner ℝ k r) := (innerSL ℝ k).continuous
          exact Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp this))
        exact hexp.aestronglyMeasurable.mul hmeas
      · simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg ‖w.psi r‖)]
        have hn : ‖Complex.exp (-Complex.I * ((inner ℝ k r : ℝ) : ℂ))‖ = 1 := by
          have : -Complex.I * ((inner ℝ k r : ℝ) : ℂ) = ((-(inner ℝ k r) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [hn, one_mul]
    have hp : MeasurePreserving xyz3
        ((volume.restrict (Set.Ioc 0 Lx)).prod planeMeasure3)
        (volume.restrict (waveguideDomain Lx)) := by
      simpa only [Set.mem_univ, and_true, Measure.restrict_univ,
        waveguideDomain, planeMeasure3] using
        xyz_measure3 Lx Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
    have hcomp : Integrable (fun p => f (xyz3 p))
        ((volume.restrict (Set.Ioc 0 Lx)).prod planeMeasure3) := by
      rw [← hp.map_eq] at hfi
      exact (integrable_map_measure hfi.aestronglyMeasurable hp.measurable.aemeasurable).mp hfi
    have hint : waveguideRhoHat Lx w.psi nx ky kz =
        ∫ p : ℝ × ℝ, (∫ x in Set.Ioc 0 Lx, f (xyz3 (x, p))) ∂planeMeasure3 := by
      change (∫ r in waveguideDomain Lx, f r) = _
      rw [← hp.map_eq, integral_map hp.measurable.aemeasurable
        (by rw [hp.map_eq]; exact hfi.aestronglyMeasurable), integral_prod_symm _ hcomp]
    rw [hint, ← toVec2_mp3.map_eq]
    have hsub (p : ℝ × ℝ) :
        (∫ x in Set.Ioc 0 Lx, f (xyz3 (x, p))) =
          Complex.exp (-Complex.I * ((inner ℝ (toVec23 (ky, kz)) (toVec23 p) : ℝ) : ℂ)) *
            slice w nx (toVec23 p) := by
      rw [← integral_const_mul]
      congr 1; funext x
      have hinner : inner ℝ k (xyz3 (x, p)) =
          2 * Real.pi * (nx : ℝ) / Lx * x + inner ℝ (toVec23 (ky, kz)) (toVec23 p) := by
        simp [k, xyz3, toVec23, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three,
          Fin.sum_univ_two, dotProduct]
        ring
      dsimp only [f]
      rw [hinner]
      have hexp : Complex.exp (-Complex.I *
          (((2 * Real.pi * (nx : ℝ) / Lx * x + inner ℝ (toVec23 (ky, kz)) (toVec23 p) : ℝ) : ℂ))) =
          Complex.exp (-Complex.I * ((inner ℝ (toVec23 (ky, kz)) (toVec23 p) : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((2 * Real.pi * (nx : ℝ) / Lx * x : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp, mul_assoc]
      rfl
    have hmp_int : Integrable (fun p : ℝ × ℝ => ∫ x in Set.Ioc 0 Lx, f (xyz3 (x, p))) planeMeasure3 :=
      hcomp.integral_prod_right
    have hq_meas : AEStronglyMeasurable
        (fun q : Vec2 => Complex.exp (-Complex.I * ((inner ℝ (toVec23 (ky, kz)) q : ℝ) : ℂ)) *
          slice w nx q) (planeMeasure3.map toVec23) := by
      rw [toVec2_mp3.map_eq]
      have hinv : MeasurePreserving toVec2Equiv3.symm volume planeMeasure3 :=
        toVec2Equiv_mp3.symm
      have hcomp2 : (fun q : Vec2 =>
          Complex.exp (-Complex.I * ((inner ℝ (toVec23 (ky, kz)) q : ℝ) : ℂ)) * slice w nx q) =
          (fun p : ℝ × ℝ => ∫ x in Set.Ioc 0 Lx, f (xyz3 (x, p))) ∘ toVec2Equiv3.symm := by
        funext q
        have h0 := hsub (toVec2Equiv3.symm q)
        have heq0 : toVec23 (toVec2Equiv3.symm q) = q := by
          rw [← toVec2Equiv3_apply, toVec2Equiv3.apply_symm_apply]
        rw [heq0] at h0
        exact h0.symm
      rw [hcomp2]
      exact hmp_int.aestronglyMeasurable.comp_measurePreserving hinv
    rw [integral_map toVec2_mp3.measurable.aemeasurable hq_meas]
    congr 1; funext p; exact hsub p
  have hslice_int (w : WaveguideState3D Lx V) (nx : ℤ) :
      Integrable (slice w nx) volume ∧
      Integrable (fun q : Vec2 => ‖slice w nx q‖ ^ 2) volume := by
    have hinv : MeasurePreserving toVec2Equiv3.symm volume planeMeasure3 :=
      toVec2Equiv_mp3.symm
    have h2f := wg_fubini3 (wg_two3 w)
    have h4f := wg_fubini3 (wg_four3 w)
    have hsm : AEStronglyMeasurable (slice w nx) volume := by
      have hp : MeasurePreserving xyz3
          ((volume.restrict (Set.Ioc 0 Lx)).prod planeMeasure3)
          (volume.restrict (waveguideDomain Lx)) := by
        simpa only [Set.mem_univ, and_true, Measure.restrict_univ,
          waveguideDomain, planeMeasure3] using
          xyz_measure3 Lx Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
      let g : Vec3 → ℂ := fun r =>
        Complex.exp (-Complex.I * ((2 * Real.pi * (nx : ℝ) / Lx * r 0 : ℝ) : ℂ)) *
          ((‖w.psi r‖ ^ 2 : ℝ) : ℂ)
      have hgi : Integrable g (volume.restrict (waveguideDomain Lx)) := by
        refine Integrable.mono' (wg_two3 w) ?_ (Filter.Eventually.of_forall fun r => ?_)
        · have hexp : Continuous (fun r : Vec3 =>
              Complex.exp (-Complex.I * ((2 * Real.pi * (nx : ℝ) / Lx * r 0 : ℝ) : ℂ))) :=
            Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_const.mul
                (EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).continuous)))
          exact hexp.aestronglyMeasurable.mul
            (Complex.continuous_ofReal.comp_aestronglyMeasurable (wg_two3 w).aestronglyMeasurable)
        · simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (sq_nonneg ‖w.psi r‖)]
          have hn : ‖Complex.exp (-Complex.I * ((2 * Real.pi * (nx : ℝ) / Lx * r 0 : ℝ) : ℂ))‖ = 1 := by
            have : -Complex.I * ((2 * Real.pi * (nx : ℝ) / Lx * r 0 : ℝ) : ℂ) =
                ((-(2 * Real.pi * (nx : ℝ) / Lx * r 0) : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
          rw [hn, one_mul]
      have hcomp : Integrable (fun p => g (xyz3 p))
          ((volume.restrict (Set.Ioc 0 Lx)).prod planeMeasure3) := by
        rw [← hp.map_eq] at hgi
        exact (integrable_map_measure hgi.aestronglyMeasurable hp.measurable.aemeasurable).mp hgi
      have hright := hcomp.integral_prod_right.aestronglyMeasurable.comp_measurePreserving hinv
      refine hright.congr (Filter.Eventually.of_forall fun q => ?_)
      change (∫ x in Set.Ioc 0 Lx, g (xyz3 (x, toVec2Equiv3.symm q))) = slice w nx q
      rw [toVec2Equiv3_symm_apply]; rfl
    have hnorm_le (q : Vec2) :
        ‖slice w nx q‖ ≤ wgSlice3 Lx (fun r => ‖w.psi r‖ ^ 2) (toVec2Equiv3.symm q) := by
      rw [toVec2Equiv3_symm_apply]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      congr 1; funext x
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg ‖w.psi (xyz3 (x, q 0, q 1))‖)]
      have hn : ‖Complex.exp (-Complex.I * ((2 * Real.pi * (nx : ℝ) / Lx * x : ℝ) : ℂ))‖ = 1 := by
        have : -Complex.I * ((2 * Real.pi * (nx : ℝ) / Lx * x : ℝ) : ℂ) =
            ((-(2 * Real.pi * (nx : ℝ) / Lx * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hn, one_mul]
    have h1 : Integrable (slice w nx) volume :=
      Integrable.mono' (int_comp_mp3 hinv h2f.2.1) hsm
        (Filter.Eventually.of_forall hnorm_le)
    have h2 : Integrable (fun q : Vec2 => ‖slice w nx q‖ ^ 2) volume := by
      refine Integrable.mono' ((int_comp_mp3 hinv h4f.2.1).const_mul Lx)
        (hsm.norm.pow 2) ?_
      have hae2 := hinv.quasiMeasurePreserving.ae h2f.1
      have hae4 := hinv.quasiMeasurePreserving.ae h4f.1
      filter_upwards [hae2, hae4] with q hq2 hq4
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hq2' : Integrable (fun x : ℝ =>
          Complex.exp (-Complex.I * ((2 * Real.pi * (nx : ℝ) / Lx * x : ℝ) : ℂ)) *
            ((‖w.psi (xyz3 (x, q 0, q 1))‖ ^ 2 : ℝ) : ℂ)) (volume.restrict (Set.Ioc 0 Lx)) := by
        rw [toVec2Equiv3_symm_apply] at hq2
        refine Integrable.mono' hq2 ?_ (Filter.Eventually.of_forall fun x => ?_)
        · have hexp : Continuous (fun x : ℝ =>
              Complex.exp (-Complex.I * ((2 * Real.pi * (nx : ℝ) / Lx * x : ℝ) : ℂ))) :=
            Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
          exact hexp.aestronglyMeasurable.mul
            (Complex.continuous_ofReal.comp_aestronglyMeasurable hq2.aestronglyMeasurable)
        · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (sq_nonneg ‖w.psi (xyz3 (x, q 0, q 1))‖)]
          have hn : ‖Complex.exp (-Complex.I * ((2 * Real.pi * (nx : ℝ) / Lx * x : ℝ) : ℂ))‖ = 1 := by
            have : -Complex.I * ((2 * Real.pi * (nx : ℝ) / Lx * x : ℝ) : ℂ) =
                ((-(2 * Real.pi * (nx : ℝ) / Lx * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
          rw [hn, one_mul]
      have hq4' : Integrable (fun x : ℝ =>
          ‖Complex.exp (-Complex.I * ((2 * Real.pi * (nx : ℝ) / Lx * x : ℝ) : ℂ)) *
            ((‖w.psi (xyz3 (x, q 0, q 1))‖ ^ 2 : ℝ) : ℂ)‖ ^ 2)
          (volume.restrict (Set.Ioc 0 Lx)) := by
        rw [toVec2Equiv3_symm_apply] at hq4
        refine hq4.congr (Filter.Eventually.of_forall fun x => ?_)
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg ‖w.psi (xyz3 (x, q 0, q 1))‖)]
        have hn : ‖Complex.exp (-Complex.I * ((2 * Real.pi * (nx : ℝ) / Lx * x : ℝ) : ℂ))‖ = 1 := by
          have : -Complex.I * ((2 * Real.pi * (nx : ℝ) / Lx * x : ℝ) : ℂ) =
              ((-(2 * Real.pi * (nx : ℝ) / Lx * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [hn, one_mul]
      have hcs := interval_norm_sq_le3 hL hq2' hq4'
      refine hcs.trans_eq ?_
      change Lx * (∫ x in Set.Ioc 0 Lx, _) = Lx * wgSlice3 Lx _ (q 0, q 1)
      unfold wgSlice3
      congr 1; congr 1; funext x
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg ‖w.psi (xyz3 (x, q 0, q 1))‖)]
      have hn : ‖Complex.exp (-Complex.I * ((2 * Real.pi * (nx : ℝ) / Lx * x : ℝ) : ℂ))‖ = 1 := by
        have : -Complex.I * ((2 * Real.pi * (nx : ℝ) / Lx * x : ℝ) : ℂ) =
            ((-(2 * Real.pi * (nx : ℝ) / Lx * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hn, one_mul]
    exact ⟨h1, h2⟩
  have hmode_planch (w : WaveguideState3D Lx V) (nx : ℤ) :
      Integrable (fun p : ℝ × ℝ => ‖waveguideRhoHat Lx w.psi nx p.1 p.2‖ ^ 2) planeMeasure3 ∧
      ((∫ ky : ℝ, ∫ kz : ℝ, ‖waveguideRhoHat Lx w.psi nx ky kz‖ ^ 2) / (2 * Real.pi) ^ 2) =
        ∫ q : Vec2, ‖slice w nx q‖ ^ 2 := by
    obtain ⟨h1, h2⟩ := hslice_int w nx
    obtain ⟨hFint, hFeq⟩ := plancherel2_wg3 (slice w nx) h1 h2
    have hcomp_eq (p : ℝ × ℝ) :
        ‖waveguideRhoHat Lx w.psi nx p.1 p.2‖ ^ 2 =
          ‖∫ q : Vec2, Complex.exp (-Complex.I * ((inner ℝ (toVec23 p) q : ℝ) : ℂ)) *
            slice w nx q‖ ^ 2 := by
      rw [hslice_eq w nx p.1 p.2]
    have hpint : Integrable (fun p : ℝ × ℝ => ‖waveguideRhoHat Lx w.psi nx p.1 p.2‖ ^ 2)
        planeMeasure3 := by
      have hc := int_comp_mp3 toVec2_mp3 hFint
      exact hc.congr (Filter.Eventually.of_forall fun p => (hcomp_eq p).symm)
    refine ⟨hpint, ?_⟩
    rw [← integral_prod _ hpint]
    have hmap : (∫ p : ℝ × ℝ, ‖waveguideRhoHat Lx w.psi nx p.1 p.2‖ ^ 2 ∂planeMeasure3) =
        ∫ k : Vec2, ‖∫ q : Vec2, Complex.exp (-Complex.I * ((inner ℝ k q : ℝ) : ℂ)) *
          slice w nx q‖ ^ 2 := by
      have hfun_eq : (fun p : ℝ × ℝ => ‖waveguideRhoHat Lx w.psi nx p.1 p.2‖ ^ 2) =
          fun p : ℝ × ℝ => ‖∫ q : Vec2, Complex.exp (-Complex.I * ((inner ℝ (toVec23 p) q : ℝ) : ℂ)) *
            slice w nx q‖ ^ 2 := funext hcomp_eq
      rw [hfun_eq]
      exact (integral_map toVec2_mp3.measurable.aemeasurable
        (by rw [toVec2_mp3.map_eq]; exact hFint.aestronglyMeasurable)).symm.trans
        (by rw [toVec2_mp3.map_eq])
    rw [hmap, hFeq]
  -- Total L^2 sum over nx via 1D Parseval + Tonelli
  have hparseval_sum (w : WaveguideState3D Lx V) :
      Summable (fun nx : ℤ => ∫ q : Vec2, ‖slice w nx q‖ ^ 2) ∧
      (∑' nx : ℤ, ∫ q : Vec2, ‖slice w nx q‖ ^ 2) = Lx * wgFourth3 w := by
    have hinv : MeasurePreserving toVec2Equiv3.symm volume planeMeasure3 :=
      toVec2Equiv_mp3.symm
    have h2f := wg_fubini3 (wg_two3 w)
    have h4f := wg_fubini3 (wg_four3 w)
    have hpt : ∀ᵐ q : Vec2 ∂volume,
        HasSum (fun nx : ℤ => ‖slice w nx q‖ ^ 2)
          (Lx * wgSlice3 Lx (fun r => (‖w.psi r‖ ^ 2) ^ 2) (toVec2Equiv3.symm q)) := by
      have hae2 := hinv.quasiMeasurePreserving.ae h2f.1
      have hae4 := hinv.quasiMeasurePreserving.ae h4f.1
      filter_upwards [hae2, hae4] with q hq2 hq4
      rw [toVec2Equiv3_symm_apply] at hq2 hq4 ⊢
      let fq : ℝ → ℂ := fun x => ((‖w.psi (xyz3 (x, q 0, q 1))‖ ^ 2 : ℝ) : ℂ)
      have hfq : MemLp fq 2 (volume.restrict (Set.Ioc 0 Lx)) := by
        apply (memLp_two_iff_integrable_sq_norm
          (Complex.continuous_ofReal.comp_aestronglyMeasurable hq2.aestronglyMeasurable)).mpr
        refine hq4.congr (Filter.Eventually.of_forall fun x => ?_)
        simp only [fq, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg ‖w.psi (xyz3 (x, q 0, q 1))‖)]
      have hhs := AddCircle.hasSum_sq_fourierCoeffOn hL hfq
      have hhs' := hhs.mul_left (Lx ^ 2)
      have hterm (nx : ℤ) : Lx ^ 2 * ‖AddCircle.fourierCoeffOn hL fq nx‖ ^ 2 =
          ‖slice w nx q‖ ^ 2 := by
        have hcoeff : AddCircle.fourierCoeffOn hL fq nx = Lx⁻¹ • slice w nx q := by
          rw [AddCircle.fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le hL.le]
          have h0 : Lx - 0 = Lx := sub_zero Lx
          simp only [one_div, smul_eq_mul, h0]
          congr 1
          refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
          haveI : Fact (0 < Lx - 0) := ⟨by linarith⟩
          rw [AddCircle.fourier_coe_apply, h0]
          congr 1; congr 1; push_cast; ring
        rw [hcoeff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), mul_pow, inv_pow,
          ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hL.ne'), one_mul]
      simp only [hterm] at hhs'
      refine hhs'.congr_fun (fun _ => rfl) |> fun h => ?_
      convert h using 1
      rw [intervalIntegral.integral_of_le hL.le]
      simp only [sub_zero, one_div, smul_eq_mul, fq, Complex.norm_real, Real.norm_eq_abs]
      have habs : (fun x : ℝ => |‖w.psi (xyz3 (x, q 0, q 1))‖ ^ 2| ^ 2) =
          fun x : ℝ => (‖w.psi (xyz3 (x, q 0, q 1))‖ ^ 2) ^ 2 := by
        funext x; rw [abs_of_nonneg (sq_nonneg _)]
      rw [habs]
      unfold wgSlice3
      field_simp
    have hlint : (∑' nx : ℤ, ∫⁻ q : Vec2, ENNReal.ofReal (‖slice w nx q‖ ^ 2)) =
        ENNReal.ofReal (Lx * wgFourth3 w) := by
      rw [← lintegral_tsum (fun nx => ((hslice_int w nx).2.aestronglyMeasurable.aemeasurable.ennreal_ofReal))]
      have hcongr : (fun q : Vec2 => ∑' nx : ℤ, ENNReal.ofReal (‖slice w nx q‖ ^ 2)) =ᵐ[volume]
          fun q : Vec2 => ENNReal.ofReal (Lx * wgSlice3 Lx (fun r => (‖w.psi r‖ ^ 2) ^ 2) (toVec2Equiv3.symm q)) := by
        filter_upwards [hpt] with q hq
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hq.summable, hq.tsum_eq]
      have hof := ofReal_integral_eq_lintegral_ofReal ((int_comp_mp3 hinv h4f.2.1).const_mul Lx)
        (Filter.Eventually.of_forall fun q => mul_nonneg hL.le
          (integral_nonneg fun _ => sq_nonneg _))
      rw [lintegral_congr_ae hcongr]
      change (∫⁻ q : Vec2, ENNReal.ofReal
          (Lx * ((wgSlice3 Lx (fun r => (‖w.psi r‖ ^ 2) ^ 2)) ∘ toVec2Equiv3.symm) q)) = _
      rw [← hof]
      congr 1
      change (∫ q : Vec2, Lx * wgSlice3 Lx (fun r => (‖w.psi r‖ ^ 2) ^ 2) (toVec2Equiv3.symm q)) = _
      rw [integral_const_mul]
      have hmap4 : (∫ q : Vec2, wgSlice3 Lx (fun r => (‖w.psi r‖ ^ 2) ^ 2) (toVec2Equiv3.symm q)) =
          ∫ p : ℝ × ℝ, wgSlice3 Lx (fun r => (‖w.psi r‖ ^ 2) ^ 2) p ∂planeMeasure3 := by
        rw [← hinv.map_eq, integral_map hinv.measurable.aemeasurable
          (by rw [hinv.map_eq]; exact h4f.2.1.aestronglyMeasurable)]
      rw [hmap4, h4f.2.2]
      rfl
    have heach (nx : ℤ) :
        ∫⁻ q : Vec2, ENNReal.ofReal (‖slice w nx q‖ ^ 2) =
          ENNReal.ofReal (∫ q : Vec2, ‖slice w nx q‖ ^ 2) :=
      (ofReal_integral_eq_lintegral_ofReal (hslice_int w nx).2
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)).symm
    simp only [heach] at hlint
    have hsumm : Summable (fun nx : ℤ => ∫ q : Vec2, ‖slice w nx q‖ ^ 2) := by
      refine summable_of_sum_le (fun _ => integral_nonneg fun _ => sq_nonneg _) (c := Lx * wgFourth3 w) ?_
      intro s
      have hle : ENNReal.ofReal (∑ nx ∈ s, ∫ q : Vec2, ‖slice w nx q‖ ^ 2) ≤
          ENNReal.ofReal (Lx * wgFourth3 w) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => integral_nonneg fun _ => sq_nonneg _), ← hlint]
        exact ENNReal.sum_le_tsum s
      exact (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg hL.le (integral_nonneg fun _ => sq_nonneg _))).mp hle
    refine ⟨hsumm, ?_⟩
    have heq := ENNReal.ofReal_tsum_of_nonneg
      (fun _ => integral_nonneg fun _ => sq_nonneg _) hsumm
    rw [← heq] at hlint
    exact (ENNReal.ofReal_eq_ofReal_iff
      (tsum_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
      (mul_nonneg hL.le (integral_nonneg fun _ => sq_nonneg _))).mp hlint
  -- For u: slice u nx = 0 for nx ≠ 0, and slice u 0 = slice ψ 0 a.e.
  have hu_slice_zero (nx : ℤ) (hnx : nx ≠ 0) (q : Vec2) : slice u nx q = 0 := by
    have he : (fun x : ℝ =>
        Complex.exp (-Complex.I * ((2 * Real.pi * (nx : ℝ) / Lx * x : ℝ) : ℂ)) *
          ((‖u.psi (xyz3 (x, q 0, q 1))‖ ^ 2 : ℝ) : ℂ)) =
        fun x : ℝ => ((waveguideRhoBar Lx ψ.psi (q 0) (q 1) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((2 * Real.pi * (nx : ℝ) / Lx * x : ℝ) : ℂ)) := by
      funext x
      rw [wg_density_eq3 ψ u hu (xyz3 (x, q 0, q 1)), mul_comm]; rfl
    change (∫ x in Set.Ioc 0 Lx, _) = 0
    rw [he, integral_const_mul, ← intervalIntegral.integral_of_le hL.le]
    have hc : (-Complex.I * ((2 * Real.pi * (nx : ℝ) / Lx : ℝ) : ℂ)) ≠ 0 := by
      refine mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr ?_)
      exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        (Int.cast_ne_zero.mpr hnx)) hL.ne'
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => (-Complex.I * ((2 * Real.pi * (nx : ℝ) / Lx : ℝ) : ℂ))⁻¹ *
        Complex.exp (-Complex.I * ((2 * Real.pi * (nx : ℝ) / Lx * x : ℝ) : ℂ)))
      (f' := fun x : ℝ => Complex.exp (-Complex.I * ((2 * Real.pi * (nx : ℝ) / Lx * x : ℝ) : ℂ)))
      (a := 0) (b := Lx)
      (fun x _ => by
        have hlin : HasDerivAt (fun t : ℝ =>
            -Complex.I * ((2 * Real.pi * (nx : ℝ) / Lx * t : ℝ) : ℂ))
            (-Complex.I * ((2 * Real.pi * (nx : ℝ) / Lx : ℝ) : ℂ)) x := by
          have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
          have h2 := h1.const_mul (-Complex.I * ((2 * Real.pi * (nx : ℝ) / Lx : ℝ) : ℂ))
          convert h2 using 1
          · funext t; push_cast; ring
          · ring
        have h3 := (hlin.cexp).const_mul (-Complex.I * ((2 * Real.pi * (nx : ℝ) / Lx : ℝ) : ℂ))⁻¹
        convert h3 using 1
        rw [mul_comm (Complex.exp _), ← mul_assoc, inv_mul_cancel₀ hc, one_mul])
      (Continuous.intervalIntegrable (by
        exact Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))) 0 Lx)
    have hexpL : Complex.exp (-Complex.I * ((2 * Real.pi * (nx : ℝ) / Lx * Lx : ℝ) : ℂ)) = 1 := by
      have harg : -Complex.I * ((2 * Real.pi * (nx : ℝ) / Lx * Lx : ℝ) : ℂ) =
          ((-nx : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [div_mul_cancel₀ _ hL.ne']; push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hftc, hexpL]
    simp
  have hu_hat_zero (nx : ℤ) (hnx : nx ≠ 0) (ky kz : ℝ) :
      waveguideRhoHat Lx u.psi nx ky kz = 0 := by
    rw [hslice_eq u nx ky kz]
    simp [hu_slice_zero nx hnx]
  have hu_hat_eq0 (ky kz : ℝ) :
      waveguideRhoHat Lx u.psi 0 ky kz = waveguideRhoHat Lx ψ.psi 0 ky kz := by
    rw [hslice_eq u 0 ky kz, hslice_eq ψ 0 ky kz]
    have hinv : MeasurePreserving toVec2Equiv3.symm volume planeMeasure3 :=
      toVec2Equiv_mp3.symm
    apply integral_congr_ae
    have hmz := hinv.quasiMeasurePreserving.ae (wg_mean_zero3 ψ u hu)
    have h2ψ := hinv.quasiMeasurePreserving.ae (wg_fubini3 (wg_two3 ψ)).1
    have h2u := hinv.quasiMeasurePreserving.ae (wg_fubini3 (wg_two3 u)).1
    filter_upwards [hmz, h2ψ, h2u] with q hq hψq huq
    rw [toVec2Equiv3_symm_apply] at hq hψq huq
    congr 1
    have hsub : slice ψ 0 q - slice u 0 q = 0 := by
      simp only [slice, Int.cast_zero, mul_zero, zero_div, zero_mul, Complex.ofReal_zero,
        Complex.exp_zero, one_mul]
      rw [← integral_sub hψq.ofReal huq.ofReal]
      have hsub_eq : (fun x : ℝ => ((‖ψ.psi (xyz3 (x, q 0, q 1))‖ ^ 2 : ℝ) : ℂ) -
          ((‖u.psi (xyz3 (x, q 0, q 1))‖ ^ 2 : ℝ) : ℂ)) =
          fun x : ℝ => (((‖ψ.psi (xyz3 (x, q 0, q 1))‖ ^ 2 -
            ‖u.psi (xyz3 (x, q 0, q 1))‖ ^ 2 : ℝ) : ℂ)) := by
        funext x; exact (Complex.ofReal_sub _ _).symm
      rw [hsub_eq, integral_complex_ofReal]
      exact Complex.ofReal_eq_zero.mpr hq
    exact (sub_eq_zero.mp hsub).symm
  -- Now compare term-by-term in wgSpectrum3
  let term (w : WaveguideState3D Lx V) (nx : ℤ) : ℝ :=
    (∫ ky : ℝ, ∫ kz : ℝ,
      (kHatZSq (WithLp.toLp 2 ![2 * Real.pi * (nx : ℝ) / Lx, ky, kz]) - 1 / 3) *
        ‖waveguideRhoHat Lx w.psi nx ky kz‖ ^ 2) / (2 * Real.pi) ^ 2
  have hterm_bound (w : WaveguideState3D Lx V) (nx : ℤ) :
      |term w nx| ≤ ∫ q : Vec2, ‖slice w nx q‖ ^ 2 ∧
      -(1 / 3 : ℝ) * (∫ q : Vec2, ‖slice w nx q‖ ^ 2) ≤ term w nx := by
    obtain ⟨hpint, hpeq⟩ := hmode_planch w nx
    let K : ℝ × ℝ → ℝ := fun p =>
      kHatZSq (WithLp.toLp 2 ![2 * Real.pi * (nx : ℝ) / Lx, p.1, p.2]) - 1 / 3
    have hK_meas : Measurable K := by
      have hk : Measurable (fun p : ℝ × ℝ =>
          (WithLp.toLp 2 ![2 * Real.pi * (nx : ℝ) / Lx, p.1, p.2] : Vec3)) :=
        xyz_volume3.measurable.comp (measurable_const.prodMk measurable_id)
      have hr : Measurable (fun k : Vec3 => rSq k) := by
        unfold rSq
        exact (((EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).continuous.measurable.pow_const 2).add
          ((EuclideanSpace.proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ).continuous.measurable.pow_const 2)).add
          ((EuclideanSpace.proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).continuous.measurable.pow_const 2)
      have hkz : Measurable kHatZSq := by
        unfold kHatZSq
        refine Measurable.ite (measurableSet_eq_fun hr measurable_const) measurable_const ?_
        exact ((EuclideanSpace.proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).continuous.measurable.pow_const 2).div hr
      exact (hkz.comp hk).sub measurable_const
    have hK_bounds (p : ℝ × ℝ) : -(1 / 3 : ℝ) ≤ K p ∧ K p ≤ 2 / 3 := by
      have h0 : 0 ≤ kHatZSq (WithLp.toLp 2 ![2 * Real.pi * (nx : ℝ) / Lx, p.1, p.2]) :=
        kHatZSq_nonneg _
      have h1 : kHatZSq (WithLp.toLp 2 ![2 * Real.pi * (nx : ℝ) / Lx, p.1, p.2]) ≤ 1 :=
        kHatZSq_le_one _
      dsimp only [K]; constructor <;> linarith
    have hK_int : Integrable (fun p : ℝ × ℝ => K p * ‖waveguideRhoHat Lx w.psi nx p.1 p.2‖ ^ 2)
        planeMeasure3 := by
      refine Integrable.mono' hpint (hK_meas.aestronglyMeasurable.mul hpint.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (sq_nonneg ‖waveguideRhoHat Lx w.psi nx p.1 p.2‖)]
      have habs : |K p| ≤ 1 := abs_le.mpr ⟨by linarith [(hK_bounds p).1], by linarith [(hK_bounds p).2]⟩
      nlinarith [sq_nonneg ‖waveguideRhoHat Lx w.psi nx p.1 p.2‖]
    have hprod_eq : (∫ ky : ℝ, ∫ kz : ℝ, K (ky, kz) * ‖waveguideRhoHat Lx w.psi nx ky kz‖ ^ 2) =
        ∫ p : ℝ × ℝ, K p * ‖waveguideRhoHat Lx w.psi nx p.1 p.2‖ ^ 2 ∂planeMeasure3 :=
      (integral_prod _ hK_int).symm
    have hprod_sq : (∫ ky : ℝ, ∫ kz : ℝ, ‖waveguideRhoHat Lx w.psi nx ky kz‖ ^ 2) =
        ∫ p : ℝ × ℝ, ‖waveguideRhoHat Lx w.psi nx p.1 p.2‖ ^ 2 ∂planeMeasure3 :=
      (integral_prod _ hpint).symm
    have hpi2 : 0 < (2 * Real.pi) ^ 2 := by positivity
    constructor
    · dsimp only [term]
      rw [hprod_eq, abs_div, abs_of_pos hpi2, ← hpeq, hprod_sq]
      refine div_le_div_of_nonneg_right ?_ hpi2.le
      refine (abs_integral_le_integral_abs).trans (integral_mono hK_int.abs hpint fun p => ?_)
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖waveguideRhoHat Lx w.psi nx p.1 p.2‖)]
      have habs : |K p| ≤ 1 := abs_le.mpr ⟨by linarith [(hK_bounds p).1], by linarith [(hK_bounds p).2]⟩
      nlinarith [sq_nonneg ‖waveguideRhoHat Lx w.psi nx p.1 p.2‖]
    · dsimp only [term]
      rw [hprod_eq, ← hpeq, hprod_sq]
      rw [mul_div_assoc', ← integral_const_mul]
      refine div_le_div_of_nonneg_right ?_ hpi2.le
      exact integral_mono (hpint.const_mul (-(1 / 3 : ℝ))) hK_int fun p =>
        mul_le_mul_of_nonneg_right (hK_bounds p).1 (sq_nonneg _)
  obtain ⟨hsψ, hsumψ⟩ := hparseval_sum ψ
  obtain ⟨hsu, hsumu⟩ := hparseval_sum u
  have hs_term_ψ : Summable (term ψ) :=
    Summable.of_norm_bounded hsψ (fun nx => (hterm_bound ψ nx).1)
  have hs_term_u : Summable (term u) :=
    Summable.of_norm_bounded hsu (fun nx => (hterm_bound u nx).1)
  have hu_term_zero (nx : ℤ) (hnx : nx ≠ 0) : term u nx = 0 := by
    simp [term, hu_hat_zero nx hnx]
  have hu_term_eq0 : term u 0 = term ψ 0 := by
    simp [term, hu_hat_eq0]
  have hdiff_eq : wgSpectrum3 ψ - wgSpectrum3 u =
      ∑' nx : ℤ, if nx = 0 then 0 else term ψ nx := by
    change (∑' nx : ℤ, term ψ nx) - (∑' nx : ℤ, term u nx) = _
    rw [← hs_term_ψ.tsum_sub hs_term_u]
    congr 1; funext nx
    by_cases h0 : nx = 0
    · subst h0; simp [hu_term_eq0]
    · simp [h0, hu_term_zero nx h0]
  have hnz_summ : Summable (fun nx : ℤ => if nx = 0 then (0 : ℝ) else ∫ q : Vec2, ‖slice ψ nx q‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun nx => by split_ifs <;> [exact le_rfl; exact integral_nonneg fun _ => sq_nonneg _])
      (fun nx => by split_ifs <;> [exact integral_nonneg fun _ => sq_nonneg _; exact le_rfl]) hsψ
  have hnz_term_summ : Summable (fun nx : ℤ => if nx = 0 then (0 : ℝ) else term ψ nx) := by
    refine Summable.of_norm_bounded hsψ fun nx => ?_
    by_cases h0 : nx = 0
    · simp [h0]; exact integral_nonneg fun _ => sq_nonneg _
    · simp [h0]; exact (hterm_bound ψ nx).1
  have hge : (-(1 / 3 : ℝ)) * (∑' nx : ℤ, if nx = 0 then (0 : ℝ) else ∫ q : Vec2, ‖slice ψ nx q‖ ^ 2) ≤
      ∑' nx : ℤ, if nx = 0 then (0 : ℝ) else term ψ nx := by
    rw [← tsum_mul_left]
    refine (hnz_summ.mul_left (-(1 / 3 : ℝ))).tsum_le_tsum (fun nx => ?_) hnz_term_summ
    by_cases h0 : nx = 0
    · simp [h0]
    · simp only [h0, ite_false]; exact (hterm_bound ψ nx).2
  have hsum_nz : (∑' nx : ℤ, if nx = 0 then (0 : ℝ) else ∫ q : Vec2, ‖slice ψ nx q‖ ^ 2) =
      Lx * (wgFourth3 ψ - wgFourth3 u) := by
    have hsplit : (∑' nx : ℤ, ∫ q : Vec2, ‖slice ψ nx q‖ ^ 2) =
        (∫ q : Vec2, ‖slice ψ 0 q‖ ^ 2) +
        (∑' nx : ℤ, if nx = 0 then (0 : ℝ) else ∫ q : Vec2, ‖slice ψ nx q‖ ^ 2) := by
      have h0 : HasSum (fun nx : ℤ => if nx = 0 then ∫ q : Vec2, ‖slice ψ 0 q‖ ^ 2 else 0)
          (∫ q : Vec2, ‖slice ψ 0 q‖ ^ 2) := by
        simpa only [eq_comm] using hasSum_ite_eq (0 : ℤ) (∫ q : Vec2, ‖slice ψ 0 q‖ ^ 2)
      have hadd := h0.add hnz_summ.hasSum
      rw [← hadd.tsum_eq]
      congr 1; funext nx
      by_cases h : nx = 0 <;> simp [h]
    have hu0 : (∫ q : Vec2, ‖slice ψ 0 q‖ ^ 2) = Lx * wgFourth3 u := by
      have hu_sum0 : (∑' nx : ℤ, ∫ q : Vec2, ‖slice u nx q‖ ^ 2) =
          ∫ q : Vec2, ‖slice u 0 q‖ ^ 2 := by
        rw [tsum_eq_single (0 : ℤ)]
        intro nx hnx
        simp [hu_slice_zero nx hnx]
      have heq0 : (∫ q : Vec2, ‖slice ψ 0 q‖ ^ 2) = ∫ q : Vec2, ‖slice u 0 q‖ ^ 2 := by
        rw [← (hmode_planch ψ 0).2, ← (hmode_planch u 0).2]
        simp only [hu_hat_eq0]
      rw [heq0, ← hu_sum0, hsumu]
    linarith [hsumψ, hsplit, hu0]
  rw [hdiff_eq]
  rw [hsum_nz] at hge
  linarith [hge]

private noncomputable def wgBump3 (n : ℕ) : ContDiffBump (0 : Vec2) where
  rIn := 1 / (2 * ((n : ℝ) + 1))
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_div_iff₀ (by positivity) hn]
    linarith

private noncomputable def moll3 (n : ℕ) : Vec2 → ℝ :=
  (wgBump3 n).normed volume

private noncomputable def mollify23 (n : ℕ) (h : Vec2 → ℝ) (q : Vec2) : ℝ :=
  ∫ q' : Vec2, moll3 n (q - q') * h q'

private lemma mollify2_eq_sub3 (n : ℕ) (h : Vec2 → ℝ) (q : Vec2) :
    mollify23 n h q = ∫ z : Vec2, moll3 n z * h (q - z) := by
  unfold mollify23
  have h1 := integral_sub_left_eq_self (fun z : Vec2 => moll3 n (q - z) * h z) volume q
  simpa only [sub_sub_cancel] using h1.symm

private lemma moll3_sq_integrable (n : ℕ) : Integrable (fun z : Vec2 => moll3 n z ^ 2) volume :=
  ((wgBump3 n).continuous_normed.pow 2).integrable_of_hasCompactSupport
    (by
      have hc : HasCompactSupport ((fun x : ℝ => x ^ 2) ∘ moll3 n) :=
        (wgBump3 n).hasCompactSupport_normed.comp_left (by norm_num)
      exact hc)

private lemma mollify2_L2_bound3 (n : ℕ) {h : Vec2 → ℝ} (hh : MemLp h 2 volume) :
    Integrable (fun q : Vec2 => mollify23 n h q ^ 2) volume ∧
    (∫ q : Vec2, mollify23 n h q ^ 2) ≤ ∫ q : Vec2, h q ^ 2 := by
  have hm_nonneg : ∀ z, 0 ≤ moll3 n z := (wgBump3 n).nonneg_normed
  have hm_int : Integrable (moll3 n) volume := (wgBump3 n).integrable_normed
  have hm_one : (∫ z : Vec2, moll3 n z) = 1 := (wgBump3 n).integral_normed
  have hh2 : Integrable (fun q : Vec2 => h q ^ 2) volume := by
    have h2 := (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh
    simpa only [Real.norm_eq_abs, sq_abs] using h2
  have hprod : Integrable (fun p : Vec2 × Vec2 => moll3 n p.1 * h (p.2 - p.1) ^ 2)
      ((volume : Measure Vec2).prod volume) := by
    have h1 : Integrable (fun p : Vec2 × Vec2 => moll3 n p.1 * h p.2 ^ 2)
        ((volume : Measure Vec2).prod volume) := hm_int.mul_prod hh2
    let e : Vec2 × Vec2 ≃ᵐ Vec2 × Vec2 :=
      { toFun := fun p => (p.1, p.2 - p.1)
        invFun := fun p => (p.1, p.2 + p.1)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun ⟨a, b⟩ => by simp
        measurable_toFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst)
        measurable_invFun := measurable_fst.prodMk (measurable_snd.add measurable_fst) }
    have hmp : MeasurePreserving e ((volume : Measure Vec2).prod volume)
        ((volume : Measure Vec2).prod volume) := by
      refine ⟨e.measurable, ?_⟩
      ext1 s hs
      rw [Measure.map_apply e.measurable hs, Measure.prod_apply (e.measurable hs),
        Measure.prod_apply hs]
      congr 1; funext z
      have hset : Prod.mk z ⁻¹' (e ⁻¹' s) = (fun q => q - z) ⁻¹' (Prod.mk z ⁻¹' s) := rfl
      rw [hset]
      have hsub := measurePreserving_sub_right (volume : Measure Vec2) z
      exact hsub.measure_preimage (hs.preimage (measurable_const.prodMk measurable_id)).nullMeasurableSet
    exact int_comp_mp3 hmp h1
  have hprod_eq : (∫ q : Vec2, ∫ z : Vec2, moll3 n z * h (q - z) ^ 2) = ∫ q : Vec2, h q ^ 2 := by
    rw [← integral_prod_symm _ hprod, integral_prod _ hprod]
    have hinner (z : Vec2) : (∫ q : Vec2, moll3 n z * h (q - z) ^ 2) =
        moll3 n z * (∫ q : Vec2, h q ^ 2) := by
      rw [integral_const_mul, integral_sub_right_eq_self (fun q => h q ^ 2) z]
    simp_rw [hinner]
    rw [integral_mul_const, hm_one, one_mul]
  have hcont : Continuous (mollify23 n h) := by
    have hloc : LocallyIntegrable h volume := hh.locallyIntegrable (by norm_num)
    have hconv : mollify23 n h =
        convolution (moll3 n) h (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
      funext q
      rw [mollify2_eq_sub3]
      rfl
    rw [hconv]
    exact (wgBump3 n).hasCompactSupport_normed.continuous_convolution_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ) (wgBump3 n).continuous_normed hloc
  have hmeas : AEStronglyMeasurable (mollify23 n h) volume := hcont.aestronglyMeasurable
  have hpt (q : Vec2) (hq : Integrable (fun z : Vec2 => moll3 n z * h (q - z) ^ 2) volume) :
      mollify23 n h q ^ 2 ≤ ∫ z : Vec2, moll3 n z * h (q - z) ^ 2 := by
    rw [mollify2_eq_sub3]
    have hlin : Integrable (fun z : Vec2 => moll3 n z * h (q - z)) volume := by
      refine Integrable.mono' (hm_int.add hq) ?_ (Filter.Eventually.of_forall fun z => ?_)
      · have hmp_sub : MeasurePreserving (fun z : Vec2 => q - z) volume volume := by
          have h1 : (fun z : Vec2 => q - z) = (fun z : Vec2 => q + z) ∘ (fun z : Vec2 => -z) := by
            funext z; simp [sub_eq_add_neg]
          rw [h1]
          exact (measurePreserving_add_left volume q).comp (Measure.measurePreserving_neg volume)
        have hsm : AEStronglyMeasurable (fun z : Vec2 => h (q - z)) volume :=
          hh.aestronglyMeasurable.comp_measurePreserving hmp_sub
        exact hm_int.aestronglyMeasurable.mul hsm
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hm_nonneg z)]
        have hsq : |h (q - z)| ≤ 1 + h (q - z) ^ 2 := by
          nlinarith [sq_nonneg (|h (q - z)| - 1), sq_abs (h (q - z))]
        have hmul := mul_le_mul_of_nonneg_left hsq (hm_nonneg z)
        rw [mul_add, mul_one] at hmul
        exact hmul
    let M : ℝ := ∫ z : Vec2, moll3 n z * h (q - z)
    have hnn : 0 ≤ ∫ z : Vec2, moll3 n z * (h (q - z) - M) ^ 2 :=
      integral_nonneg fun z => mul_nonneg (hm_nonneg z) (sq_nonneg _)
    have hexp : (fun z : Vec2 => moll3 n z * (h (q - z) - M) ^ 2) =
        fun z => (moll3 n z * h (q - z) ^ 2 - (2 * M) * (moll3 n z * h (q - z))) +
          M ^ 2 * moll3 n z := by
      funext z; ring
    have hsub_int : Integrable (fun z : Vec2 => moll3 n z * h (q - z) ^ 2 -
        (2 * M) * (moll3 n z * h (q - z))) volume := hq.sub (hlin.const_mul (2 * M))
    rw [hexp, integral_add hsub_int (hm_int.const_mul (M ^ 2)),
      integral_sub hq (hlin.const_mul (2 * M)), integral_const_mul, integral_const_mul,
      hm_one, mul_one] at hnn
    change 0 ≤ (∫ z : Vec2, moll3 n z * h (q - z) ^ 2) - 2 * M * M + M ^ 2 at hnn
    linarith
  have hi : Integrable (fun q : Vec2 => mollify23 n h q ^ 2) volume := by
    refine Integrable.mono' hprod.integral_prod_right (hmeas.pow 2) ?_
    filter_upwards [hprod.prod_left_ae] with q hq
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt q hq
  refine ⟨hi, ?_⟩
  rw [← hprod_eq]
  refine integral_mono_ae hi hprod.integral_prod_right ?_
  filter_upwards [hprod.prod_left_ae] with q hq
  exact hpt q hq

private lemma mollify2_L2_tendsto3 {h : Vec2 → ℝ} (hh : MemLp h 2 volume) :
    Tendsto (fun n : ℕ => ∫ q : Vec2, (mollify23 n h q - h q) ^ 2) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hη : 0 < Real.sqrt (ε / 16) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨g, hg_supp, hg_cd, hg_err⟩ :=
    hh.exist_eLpNorm_sub_le ENNReal.ofNat_ne_top (by norm_num) hη
  have hg_mem : MemLp g 2 volume := by
    have h1 : Integrable (fun q : Vec2 => ‖g q‖ ^ 2) volume :=
      (hg_cd.continuous.norm.pow 2).integrable_of_hasCompactSupport
        (show HasCompactSupport ((fun x : ℝ => ‖x‖ ^ 2) ∘ g) from hg_supp.comp_left (by simp))
    exact (memLp_two_iff_integrable_sq_norm hg_cd.continuous.aestronglyMeasurable).mpr h1
  have hhg_sq : Integrable (fun q : Vec2 => (h q - g q) ^ 2) volume := by
    have h2 := (memLp_two_iff_integrable_sq_norm (hh.sub hg_mem).aestronglyMeasurable).mp (hh.sub hg_mem)
    simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using h2
  have hhg_le : (∫ q : Vec2, (h q - g q) ^ 2) ≤ ε / 16 := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top,
      eLpNorm'_eq_lintegral_enorm] at hg_err
    swap; · exact (hh.sub hg_mem).aestronglyMeasurable
    have hpow := ENNReal.rpow_le_rpow hg_err (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul] at hpow
    have h21 : (1 / (2 : ENNReal).toReal) * 2 = 1 := by norm_num
    rw [h21, ENNReal.rpow_one] at hpow
    have hof : (∫⁻ q : Vec2, ‖(h - g) q‖ₑ ^ (2 : ENNReal).toReal) =
        ENNReal.ofReal (∫ q : Vec2, (h q - g q) ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hhg_sq (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
      congr 1; funext q
      simp only [Pi.sub_apply, ENNReal.toReal_ofNat, ENNReal.rpow_two, Real.enorm_eq_ofReal_abs,
        ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [hof, ENNReal.rpow_two, ← ENNReal.ofReal_pow hη.le 2,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ε / 16)] at hpow
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hpow
  obtain ⟨R0, hR0⟩ := hg_supp.isCompact.isBounded.subset_closedBall (0 : Vec2)
  let R : ℝ := max R0 1
  have hR_ge : R0 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let Vb : ℝ := (volume : Measure Vec2).real (Metric.closedBall (0 : Vec2) (R + 1))
  have hVb_nn : 0 ≤ Vb := ENNReal.toReal_nonneg
  let δ : ℝ := Real.sqrt (ε / (16 * (Vb + 1)))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hg_uc : UniformContinuous g := hg_supp.uniformContinuous_of_continuous hg_cd.continuous
  obtain ⟨r, hr_pos, hr⟩ := Metric.uniformContinuous_iff.mp hg_uc δ hδ_pos
  obtain ⟨N, hN⟩ := exists_nat_gt ((min r 1)⁻¹)
  refine ⟨N, fun n hn => ?_⟩
  have hstep : 1 / ((n : ℝ) + 1) < min r 1 := by
    have h1 : (min r 1)⁻¹ < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
      linarith
    rw [div_lt_iff₀ (by positivity)]
    have hmin_pos : 0 < min r 1 := lt_min hr_pos zero_lt_one
    have h2 := (inv_lt_iff_one_lt_mul₀ hmin_pos).mp h1
    linarith
  have hm_nonneg : ∀ z, 0 ≤ moll3 n z := (wgBump3 n).nonneg_normed
  have hm_one : (∫ z : Vec2, moll3 n z) = 1 := (wgBump3 n).integral_normed
  have hm_int : Integrable (moll3 n) volume := (wgBump3 n).integrable_normed
  have hm_zero (z : Vec2) (hz : 1 / ((n : ℝ) + 1) ≤ ‖z‖) : moll3 n z = 0 := by
    by_contra hne
    have hmem : z ∈ Function.support (moll3 n) := hne
    unfold moll3 at hmem
    rw [(wgBump3 n).support_normed_eq, Metric.mem_ball, dist_zero_right] at hmem
    change ‖z‖ < 1 / ((n : ℝ) + 1) at hmem
    linarith
  have hg_zero (q : Vec2) (hq : R < ‖q‖) : g q = 0 := by
    by_contra hne
    have hmem : q ∈ tsupport g := subset_tsupport g hne
    have hball := hR0 hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    linarith
  have hMg_diff_bound (q : Vec2) :
      (mollify23 n g q - g q) ^ 2 ≤
        (Metric.closedBall (0 : Vec2) (R + 1)).indicator (fun _ => δ ^ 2) q := by
    by_cases hq : q ∈ Metric.closedBall (0 : Vec2) (R + 1)
    · rw [Set.indicator_of_mem hq]
      have hdiff : mollify23 n g q - g q = ∫ z : Vec2, moll3 n z * (g (q - z) - g q) := by
        rw [mollify2_eq_sub3]
        have h1 : Integrable (fun z : Vec2 => moll3 n z * g (q - z)) volume := by
          obtain ⟨C, hC⟩ := hg_supp.isCompact.exists_bound_of_continuousOn hg_cd.continuous.continuousOn
          refine Integrable.mono' (hm_int.const_mul (max C 0))
            (hm_int.aestronglyMeasurable.mul
              (hg_cd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun z => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hm_nonneg z)]
          have hgb : |g (q - z)| ≤ max C 0 := by
            by_cases hmem : q - z ∈ tsupport g
            · exact (hC _ hmem).trans (le_max_left _ _)
            · have : g (q - z) = 0 := by
                by_contra hne; exact hmem (subset_tsupport g hne)
              rw [this, abs_zero]; exact le_max_right _ _
          nlinarith [hm_nonneg z]
        have h2 : Integrable (fun z : Vec2 => moll3 n z * g q) volume := hm_int.mul_const _
        have hsub_eq : (fun z : Vec2 => moll3 n z * (g (q - z) - g q)) =
            fun z => moll3 n z * g (q - z) - moll3 n z * g q := by funext z; ring
        rw [hsub_eq, integral_sub h1 h2, integral_mul_const, hm_one, one_mul]
      rw [hdiff]
      have habs : |∫ z : Vec2, moll3 n z * (g (q - z) - g q)| ≤ δ := by
        refine (abs_integral_le_integral_abs).trans ?_
        have hle : (∫ z : Vec2, |moll3 n z * (g (q - z) - g q)|) ≤ ∫ z : Vec2, moll3 n z * δ := by
          refine integral_mono ?_ (hm_int.mul_const δ) fun z => ?_
          · have h1 : Integrable (fun z : Vec2 => moll3 n z * (g (q - z) - g q)) volume := by
              refine Integrable.mono' (hm_int.mul_const δ)
                (hm_int.aestronglyMeasurable.mul
                  ((hg_cd.continuous.comp (continuous_const.sub continuous_id)).sub
                    continuous_const).aestronglyMeasurable)
                (Filter.Eventually.of_forall fun z => ?_)
              by_cases hz : 1 / ((n : ℝ) + 1) ≤ ‖z‖
              · rw [hm_zero z hz, zero_mul, norm_zero]; positivity
              · push_neg at hz
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hm_nonneg z)]
                have hd : dist (q - z) q < r := by
                  rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
                  exact hz.trans (hstep.trans_le (min_le_left _ _))
                have hgd : |g (q - z) - g q| < δ := by
                  simpa only [Real.dist_eq] using hr hd
                exact mul_le_mul_of_nonneg_left hgd.le (hm_nonneg z)
            exact h1.abs
          · by_cases hz : 1 / ((n : ℝ) + 1) ≤ ‖z‖
            · rw [hm_zero z hz, zero_mul, abs_zero, zero_mul]
            · push_neg at hz
              rw [abs_mul, abs_of_nonneg (hm_nonneg z)]
              have hd : dist (q - z) q < r := by
                rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
                exact hz.trans (hstep.trans_le (min_le_left _ _))
              have hgd : |g (q - z) - g q| < δ := by
                simpa only [Real.dist_eq] using hr hd
              nlinarith [hm_nonneg z]
        rw [integral_mul_const, hm_one, one_mul] at hle
        exact hle
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      simpa only [sq_abs] using hsq
    · rw [Set.indicator_of_notMem hq]
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hq
      have hgq : g q = 0 := hg_zero q (by linarith)
      have hmgq : mollify23 n g q = 0 := by
        rw [mollify2_eq_sub3]
        have hzero : (fun z : Vec2 => moll3 n z * g (q - z)) = fun _ => 0 := by
          funext z
          by_cases hz : 1 / ((n : ℝ) + 1) ≤ ‖z‖
          · rw [hm_zero z hz, zero_mul]
          · push_neg at hz
            have hz1 : ‖z‖ < 1 := hz.trans (hstep.trans_le (min_le_right _ _))
            have hnorm : R < ‖q - z‖ := by
              have htri := norm_sub_norm_le q z
              linarith
            rw [hg_zero (q - z) hnorm, mul_zero]
        rw [hzero, integral_zero]
      rw [hgq, hmgq, sub_self, zero_pow two_ne_zero]
  have hMg_cont : Continuous (mollify23 n g) := by
    have hconv : mollify23 n g =
        convolution (moll3 n) g (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
      funext q; rw [mollify2_eq_sub3]; rfl
    rw [hconv]
    exact (wgBump3 n).hasCompactSupport_normed.continuous_convolution_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ) (wgBump3 n).continuous_normed
      (hg_mem.locallyIntegrable (by norm_num))
  have hMh_cont : Continuous (mollify23 n h) := by
    have hconv : mollify23 n h =
        convolution (moll3 n) h (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
      funext q; rw [mollify2_eq_sub3]; rfl
    rw [hconv]
    exact (wgBump3 n).hasCompactSupport_normed.continuous_convolution_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ) (wgBump3 n).continuous_normed
      (hh.locallyIntegrable (by norm_num))
  have hMg_diff_int : Integrable (fun q : Vec2 => (mollify23 n g q - g q) ^ 2) volume := by
    have h1 := (mollify2_L2_bound3 n hg_mem).1
    have h2 : Integrable (fun q : Vec2 => g q ^ 2) volume := by
      have := (memLp_two_iff_integrable_sq_norm hg_mem.aestronglyMeasurable).mp hg_mem
      simpa only [Real.norm_eq_abs, sq_abs] using this
    refine Integrable.mono' (show Integrable (fun q : Vec2 => 2 * (mollify23 n g q ^ 2 + g q ^ 2)) volume from
        (h1.add h2).const_mul 2)
      ((hMg_cont.sub hg_cd.continuous).aestronglyMeasurable.pow 2)
      (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (mollify23 n g q + g q)]
  have hMg_le : (∫ q : Vec2, (mollify23 n g q - g q) ^ 2) ≤ ε / 16 := by
    have hind_int : Integrable ((Metric.closedBall (0 : Vec2) (R + 1)).indicator (fun _ => δ ^ 2)) volume :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    refine (integral_mono hMg_diff_int hind_int hMg_diff_bound).trans ?_
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
    change Vb * δ ^ 2 ≤ ε / 16
    have hδ2 : δ ^ 2 = ε / (16 * (Vb + 1)) := Real.sq_sqrt (by positivity)
    rw [hδ2]
    have hpos : 0 < 16 * (Vb + 1) := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 16)]
    nlinarith [hε]
  have hMdiff_eq (q : Vec2) : mollify23 n (h - g) q = mollify23 n h q - mollify23 n g q := by
    have h2 : Integrable (fun q' : Vec2 => moll3 n (q - q') ^ 2) volume :=
      ((wgBump3 n).continuous_normed.comp (continuous_const.sub continuous_id) |>.pow 2).integrable_of_hasCompactSupport
        (show HasCompactSupport ((fun x : ℝ => x ^ 2) ∘ fun q' : Vec2 => moll3 n (q - q')) from
          ((wgBump3 n).hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft q)).comp_left (by norm_num))
    have hsub_int : Integrable (fun q' : Vec2 => moll3 n (q - q') * h q') volume := by
      have hh2 : Integrable (fun q' : Vec2 => h q' ^ 2) volume := by
        have := (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh
        simpa only [Real.norm_eq_abs, sq_abs] using this
      refine Integrable.mono' (h2.add hh2)
        ((((wgBump3 n).continuous_normed.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
          hh.aestronglyMeasurable) (Filter.Eventually.of_forall fun q' => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (|moll3 n (q - q')| - |h q'|), sq_abs (moll3 n (q - q')), sq_abs (h q')]
    have hg_int : Integrable (fun q' : Vec2 => moll3 n (q - q') * g q') volume := by
      have hg2 : Integrable (fun q' : Vec2 => g q' ^ 2) volume := by
        have := (memLp_two_iff_integrable_sq_norm hg_mem.aestronglyMeasurable).mp hg_mem
        simpa only [Real.norm_eq_abs, sq_abs] using this
      refine Integrable.mono' (h2.add hg2)
        ((((wgBump3 n).continuous_normed.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
          hg_mem.aestronglyMeasurable) (Filter.Eventually.of_forall fun q' => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (|moll3 n (q - q')| - |g q'|), sq_abs (moll3 n (q - q')), sq_abs (g q')]
    unfold mollify23
    have hfun : (fun q' : Vec2 => moll3 n (q - q') * (h - g) q') =
        fun q' => moll3 n (q - q') * h q' - moll3 n (q - q') * g q' := by
      funext q'; simp [mul_sub]
    rw [hfun, integral_sub hsub_int hg_int]
  have hMhg := mollify2_L2_bound3 n (hh.sub hg_mem)
  have hMh := mollify2_L2_bound3 n hh
  have htotal_int : Integrable (fun q : Vec2 => (mollify23 n h q - h q) ^ 2) volume := by
    have hh2 : Integrable (fun q : Vec2 => h q ^ 2) volume := by
      have := (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh
      simpa only [Real.norm_eq_abs, sq_abs] using this
    refine Integrable.mono' (show Integrable (fun q : Vec2 => 2 * (mollify23 n h q ^ 2 + h q ^ 2)) volume from
        (hMh.1.add hh2).const_mul 2)
      ((hMh_cont.aestronglyMeasurable.sub hh.aestronglyMeasurable).pow 2)
      (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (mollify23 n h q + h q)]
  have htri : (∫ q : Vec2, (mollify23 n h q - h q) ^ 2) ≤
      3 * ((∫ q : Vec2, mollify23 n (h - g) q ^ 2) +
        (∫ q : Vec2, (mollify23 n g q - g q) ^ 2) +
        (∫ q : Vec2, (h q - g q) ^ 2)) := by
    have h12 : Integrable (fun q : Vec2 => mollify23 n (h - g) q ^ 2 + (mollify23 n g q - g q) ^ 2) volume :=
      hMhg.1.add hMg_diff_int
    have hsum_int : Integrable (fun q : Vec2 =>
        3 * (mollify23 n (h - g) q ^ 2 + (mollify23 n g q - g q) ^ 2 + (h q - g q) ^ 2)) volume :=
      (h12.add hhg_sq).const_mul 3
    refine (integral_mono htotal_int hsum_int fun q => ?_).trans_eq ?_
    · rw [hMdiff_eq q]
      have hsplit : mollify23 n h q - h q =
          (mollify23 n h q - mollify23 n g q) + (mollify23 n g q - g q) - (h q - g q) := by ring
      rw [hsplit]
      nlinarith [sq_nonneg ((mollify23 n h q - mollify23 n g q) - (mollify23 n g q - g q)),
        sq_nonneg ((mollify23 n h q - mollify23 n g q) + (h q - g q)),
        sq_nonneg ((mollify23 n g q - g q) + (h q - g q))]
    · rw [integral_const_mul, integral_add h12 hhg_sq, integral_add hMhg.1 hMg_diff_int]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  have h1 : (∫ q : Vec2, mollify23 n (h - g) q ^ 2) ≤ ε / 16 := hMhg.2.trans hhg_le
  linarith [htri, h1, hMg_le, hhg_le, hε]

private lemma real_cauchy_schwarz3 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => f x * g x) μ ∧
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  have hf2 : Integrable (fun x => f x ^ 2) μ := by
    have := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
    simpa only [Real.norm_eq_abs, sq_abs] using this
  have hg2 : Integrable (fun x => g x ^ 2) μ := by
    have := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
    simpa only [Real.norm_eq_abs, sq_abs] using this
  have hfg : Integrable (fun x => f x * g x) μ := by
    refine Integrable.mono' (hf2.add hg2)
      (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)]
  refine ⟨hfg, ?_⟩
  let A := ∫ x, g x ^ 2 ∂μ
  let B := ∫ x, f x * g x ∂μ
  have hA0 : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  rcases hA0.eq_or_lt with hA | hA
  · have hgz : (fun x => g x ^ 2) =ᵐ[μ] (fun _ => (0 : ℝ)) :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _) hg2).mp hA.symm
    have hfg0 : (∫ x, f x * g x ∂μ) = 0 := by
      have hae : (fun x => f x * g x) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
        filter_upwards [hgz] with x hx
        have : g x = 0 := sq_eq_zero_iff.mp hx
        simp [this]
      rw [integral_congr_ae hae, integral_zero]
    rw [hfg0, zero_pow two_ne_zero]
    exact mul_nonneg (integral_nonneg fun _ => sq_nonneg _) hA0
  · have hnn : 0 ≤ ∫ x, (A * f x - B * g x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun x => (A * f x - B * g x) ^ 2) =
        fun x => (A ^ 2 * f x ^ 2 - (2 * A * B) * (f x * g x)) + B ^ 2 * g x ^ 2 := by
      funext x; ring
    have h1 : Integrable (fun x => A ^ 2 * f x ^ 2 - (2 * A * B) * (f x * g x)) μ :=
      (hf2.const_mul (A ^ 2)).sub (hfg.const_mul (2 * A * B))
    rw [hexp, integral_add h1 (hg2.const_mul (B ^ 2)),
      integral_sub (hf2.const_mul (A ^ 2)) (hfg.const_mul (2 * A * B)),
      integral_const_mul, integral_const_mul, integral_const_mul] at hnn
    change 0 ≤ A ^ 2 * (∫ x, f x ^ 2 ∂μ) - 2 * A * B * B + B ^ 2 * A at hnn
    nlinarith

private lemma ae_slice_memLp_left3 {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {F : X × Y → E} (hF : MemLp F 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => F (x, y)) 2 ν := by
  obtain ⟨F', hF'm, hF'ae⟩ := hF.aestronglyMeasurable
  have hF2 : Integrable (fun p : X × Y => ‖F p‖ ^ 2) (μ.prod ν) :=
    (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  filter_upwards [hF2.prod_right_ae, Measure.ae_ae_of_ae_prod hF'ae] with x hx2 hxae
  have hxm : AEStronglyMeasurable (fun y => F (x, y)) ν :=
    ⟨fun y => F' (x, y), hF'm.comp_measurable (measurable_const.prodMk measurable_id), hxae⟩
  exact (memLp_two_iff_integrable_sq_norm hxm).mpr hx2

private lemma ae_slice_memLp_right3 {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {F : X × Y → E} (hF : MemLp F 2 (μ.prod ν)) :
    ∀ᵐ y ∂ν, MemLp (fun x => F (x, y)) 2 μ := by
  have hswap := hF.comp_measurePreserving (Measure.measurePreserving_swap (μ := ν) (ν := μ))
  exact ae_slice_memLp_left3 hswap

private lemma wg_shift_mp3 (μa : Measure ℝ) [SFinite μa] :
    MeasurePreserving (fun p : (ℝ × Vec2) × Vec2 => ((p.1.1, p.1.2 - p.2), p.2))
      ((μa.prod (volume : Measure Vec2)).prod (volume : Measure Vec2))
      ((μa.prod (volume : Measure Vec2)).prod (volume : Measure Vec2)) := by
  let μ3 : Measure (ℝ × Vec2) := μa.prod volume
  let e : (ℝ × Vec2) × Vec2 → (ℝ × Vec2) × Vec2 := fun p => ((p.1.1, p.1.2 - p.2), p.2)
  have he : Measurable e :=
    ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).sub measurable_snd)).prodMk measurable_snd
  refine ⟨he, ?_⟩
  ext1 s hs
  rw [Measure.map_apply he hs]
  have hswap := Measure.measurePreserving_swap (μ := (volume : Measure Vec2)) (ν := μ3)
  rw [← hswap.measure_preimage (he hs).nullMeasurableSet,
    ← hswap.measure_preimage hs.nullMeasurableSet,
    Measure.prod_apply (hswap.measurable (he hs)),
    Measure.prod_apply (hswap.measurable hs)]
  congr 1; funext z
  have htr : MeasurePreserving (fun p : ℝ × Vec2 => (p.1, p.2 - z)) μ3 μ3 :=
    (MeasurePreserving.id μa).prod (measurePreserving_sub_right volume z)
  have hset : Prod.mk z ⁻¹' (Prod.swap ⁻¹' (e ⁻¹' s)) =
      (fun p : ℝ × Vec2 => (p.1, p.2 - z)) ⁻¹' (Prod.mk z ⁻¹' (Prod.swap ⁻¹' s)) := rfl
  rw [hset]
  exact htr.measure_preimage
    ((hswap.measurable hs).preimage (measurable_const.prodMk measurable_id)).nullMeasurableSet

private lemma mollify3_L2_tendsto3 {a : ℝ} (ha : 0 < a) {F : ℝ × Vec2 → ℝ}
    (hF : MemLp F 2 ((volume.restrict (Set.Ioc 0 a)).prod volume)) :
    Tendsto (fun n : ℕ =>
      ∫ x in Set.Ioc 0 a, ∫ q : Vec2, (mollify23 n (fun q' => F (x, q')) q - F (x, q)) ^ 2)
      atTop (nhds 0) := by
  have hF2 : Integrable (fun p : ℝ × Vec2 => F p ^ 2)
      ((volume.restrict (Set.Ioc 0 a)).prod volume) := by
    have := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
    simpa only [Real.norm_eq_abs, sq_abs] using this
  have hslice_mem : ∀ᵐ x ∂(volume.restrict (Set.Ioc 0 a)), MemLp (fun q => F (x, q)) 2 volume :=
    ae_slice_memLp_left3 hF
  have hbound_int : Integrable (fun x : ℝ => 4 * ∫ q : Vec2, F (x, q) ^ 2)
      (volume.restrict (Set.Ioc 0 a)) := hF2.integral_prod_left.const_mul 4
  have hmeas_n (n : ℕ) :
      AEStronglyMeasurable (fun x : ℝ =>
        ∫ q : Vec2, (mollify23 n (fun q' => F (x, q')) q - F (x, q)) ^ 2)
        (volume.restrict (Set.Ioc 0 a)) := by
    have hmp := wg_shift_mp3 (volume.restrict (Set.Ioc 0 a))
    have hprod_lin : AEStronglyMeasurable (fun p : (ℝ × Vec2) × Vec2 =>
        moll3 n p.2 * F (p.1.1, p.1.2 - p.2))
        (((volume.restrict (Set.Ioc 0 a)).prod volume).prod volume) := by
      have hF_sh : AEStronglyMeasurable (fun p : (ℝ × Vec2) × Vec2 => F (p.1.1, p.1.2 - p.2))
          (((volume.restrict (Set.Ioc 0 a)).prod volume).prod volume) :=
        (hF.aestronglyMeasurable.comp_fst).comp_measurePreserving hmp
      exact ((wgBump3 n).continuous_normed.aestronglyMeasurable.comp_snd).mul hF_sh
    have hmoll_meas : AEStronglyMeasurable (fun p : ℝ × Vec2 => mollify23 n (fun q' => F (p.1, q')) p.2)
        ((volume.restrict (Set.Ioc 0 a)).prod volume) := by
      have h1 := hprod_lin.integral_prod_right'
      refine h1.congr (Filter.Eventually.of_forall fun p => ?_)
      exact (mollify2_eq_sub3 n (fun q' => F (p.1, q')) p.2).symm
    exact ((hmoll_meas.sub hF.aestronglyMeasurable).pow 2).integral_prod_right'
  have htend := tendsto_integral_of_dominated_convergence
    (bound := fun x : ℝ => 4 * ∫ q : Vec2, F (x, q) ^ 2)
    (F := fun n x => ∫ q : Vec2, (mollify23 n (fun q' => F (x, q')) q - F (x, q)) ^ 2)
    (f := fun _ => (0 : ℝ)) hmeas_n hbound_int ?_ ?_
  · simpa only [integral_zero] using htend
  · intro n
    filter_upwards [hslice_mem] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    have hm := mollify2_L2_bound3 n hx
    have hx2 : Integrable (fun q : Vec2 => F (x, q) ^ 2) volume := by
      have := (memLp_two_iff_integrable_sq_norm hx.aestronglyMeasurable).mp hx
      simpa only [Real.norm_eq_abs, sq_abs] using this
    have hdiff_int : Integrable (fun q : Vec2 => (mollify23 n (fun q' => F (x, q')) q - F (x, q)) ^ 2)
        volume := by
      refine Integrable.mono' ((hm.1.add hx2).const_mul 2) ?_ (Filter.Eventually.of_forall fun q => ?_)
      · exact (((((wgBump3 n).hasCompactSupport_normed.continuous_convolution_left
          (L := ContinuousLinearMap.lsmul ℝ ℝ) (wgBump3 n).continuous_normed
          (hx.locallyIntegrable (by norm_num))).congr
          (fun q => (mollify2_eq_sub3 n (fun q' => F (x, q')) q).symm)).aestronglyMeasurable.sub
          hx.aestronglyMeasurable).pow 2)
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (mollify23 n (fun q' => F (x, q')) q + F (x, q))]
    calc
      (∫ q : Vec2, (mollify23 n (fun q' => F (x, q')) q - F (x, q)) ^ 2)
        ≤ ∫ q : Vec2, 2 * (mollify23 n (fun q' => F (x, q')) q ^ 2 + F (x, q) ^ 2) :=
          integral_mono hdiff_int ((hm.1.add hx2).const_mul 2) fun q => by
            nlinarith [sq_nonneg (mollify23 n (fun q' => F (x, q')) q + F (x, q))]
      _ = 2 * ((∫ q : Vec2, mollify23 n (fun q' => F (x, q')) q ^ 2) + ∫ q : Vec2, F (x, q) ^ 2) := by
          rw [integral_const_mul, integral_add hm.1 hx2]
      _ ≤ 4 * ∫ q : Vec2, F (x, q) ^ 2 := by linarith [hm.2]
  · filter_upwards [hslice_mem] with x hx
    exact mollify2_L2_tendsto3 hx

private lemma aestronglyMeasurable_integral_prod_left3 {X Y E : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {f : X × Y → E} (hf : AEStronglyMeasurable f (μ.prod ν)) :
    AEStronglyMeasurable (fun y => ∫ x, f (x, y) ∂μ) ν :=
  (hf.comp_measurePreserving (Measure.measurePreserving_swap (μ := ν) (ν := μ))).integral_prod_right'

private lemma aestronglyMeasurable_inv_real3 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun x => (f x)⁻¹) μ :=
  (measurable_inv.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable

private lemma wg_moll_deriv_eq_grad3 {a : ℝ} {V : ℝ → ℝ → ℝ}
    (v : WaveguideState3D a V) (hv_real : ∀ r : Vec3, v.psi r = ((‖v.psi r‖ : ℝ) : ℂ))
    (j : Fin 3) (hj : j = 1 ∨ j = 2) (n : ℕ) (q : Vec2) :
    let j2 : Fin 2 := if j = 1 then 0 else 1
    let e2 : Vec2 := EuclideanSpace.single j2 1
    let V0 : ℝ → Vec2 → ℝ := fun x q' => ‖v.psi (xyz3 (x, q' 0, q' 1))‖
    let G0 : ℝ → Vec2 → ℝ := fun x q' => (v.grad (xyz3 (x, q' 0, q' 1)) j).re
    ∀ᵐ x ∂(volume.restrict (Set.Ioc 0 a)),
      (∫ q' : Vec2, fderiv ℝ (moll3 n) (q - q') e2 * V0 x q') = mollify23 n (G0 x) q := by
  intro j2 e2 V0 G0
  have ha : 0 < a := v.hLx
  let μa : Measure ℝ := volume.restrict (Set.Ioc 0 a)
  let μ3 : Measure (ℝ × Vec2) := μa.prod volume
  have hmp3 : MeasurePreserving (fun p : ℝ × Vec2 => xyz3 (p.1, p.2 0, p.2 1))
      μ3 (volume.restrict (waveguideDomain a)) := by
    have h1 : MeasurePreserving xyz3 (μa.prod planeMeasure3) (volume.restrict (waveguideDomain a)) := by
      simpa only [Set.mem_univ, and_true, Measure.restrict_univ, waveguideDomain, planeMeasure3, μa] using
        xyz_measure3 a Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
    have h2 : MeasurePreserving (fun p : ℝ × Vec2 => (p.1, toVec2Equiv3.symm p.2))
        μ3 (μa.prod planeMeasure3) :=
      (MeasurePreserving.id μa).prod toVec2Equiv_mp3.symm
    have hcomp := h1.comp h2
    have hfun : (xyz3 ∘ fun p : ℝ × Vec2 => (p.1, toVec2Equiv3.symm p.2)) =
        fun p : ℝ × Vec2 => xyz3 (p.1, p.2 0, p.2 1) := by
      funext p; simp [Function.comp_apply, toVec2Equiv3_symm_apply]
    exact hfun ▸ hcomp
  have hV0_mem : MemLp (fun p : ℝ × Vec2 => V0 p.1 p.2) 2 μ3 :=
    (v.memLp_psi.norm).comp_measurePreserving hmp3
  have hG0_mem : MemLp (fun p : ℝ × Vec2 => G0 p.1 p.2) 2 μ3 :=
    (Complex.reCLM.comp_memLp' (v.memLp_grad j)).comp_measurePreserving hmp3
  have hV0_sq : Integrable (fun p : ℝ × Vec2 => V0 p.1 p.2 ^ 2) μ3 := by
    have := (memLp_two_iff_integrable_sq_norm hV0_mem.aestronglyMeasurable).mp hV0_mem
    simpa only [Real.norm_eq_abs, sq_abs] using this
  have hV0_slice_x : ∀ᵐ x ∂μa, MemLp (V0 x) 2 volume := ae_slice_memLp_left3 hV0_mem
  have hG0_slice_x : ∀ᵐ x ∂μa, MemLp (G0 x) 2 volume := ae_slice_memLp_left3 hG0_mem
  let dmoll : Vec2 → ℝ := fun z => fderiv ℝ (moll3 n) z e2
  have hdmoll_cont : Continuous dmoll :=
    (((contDiff_one_iff_fderiv.mp ((wgBump3 n).contDiff_normed (n := 1))).2).clm_apply
      continuous_const)
  have hdmoll_supp : HasCompactSupport dmoll := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((wgBump3 n).hasCompactSupport_normed (μ := volume)).isCompact ?_
    intro z hz
    by_contra hnot
    have hev : moll3 n =ᶠ[𝓝 z] 0 := by
      have hopen : IsOpen (tsupport (moll3 n))ᶜ := isClosed_tsupport (moll3 n) |>.isOpen_compl
      filter_upwards [hopen.mem_nhds hnot] with y hy
      by_contra hne; exact hy (subset_tsupport (moll3 n) hne)
    have hfd : fderiv ℝ (moll3 n) z = 0 := by
      rw [hev.fderiv_eq]; simp
    exact hz (by simp [dmoll, hfd])
  have hdmoll_mem : MemLp dmoll 2 volume := by
    have h1 : Integrable (fun z : Vec2 => ‖dmoll z‖ ^ 2) volume :=
      (hdmoll_cont.norm.pow 2).integrable_of_hasCompactSupport
        (show HasCompactSupport ((fun x : ℝ => ‖x‖ ^ 2) ∘ dmoll) from
          hdmoll_supp.comp_left (by simp))
    exact (memLp_two_iff_integrable_sq_norm hdmoll_cont.aestronglyMeasurable).mpr h1
  have hmoll_mem : MemLp (moll3 n) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm
      ((wgBump3 n).continuous_normed (μ := volume)).aestronglyMeasurable).mpr ?_
    simpa only [moll3, Real.norm_eq_abs, sq_abs] using moll3_sq_integrable n
  let Dn (x : ℝ) (q' : Vec2) : ℝ := ∫ q'' : Vec2, dmoll (q' - q'') * V0 x q''
  let Gn (x : ℝ) (q' : Vec2) : ℝ := mollify23 n (G0 x) q'
  change ∀ᵐ x ∂μa, Dn x q = Gn x q
  suffices hD_eq_G : ∀ᵐ x ∂μa, Dn x q = Gn x q from hD_eq_G
  ·   let f_diff : ℝ → ℂ := fun x =>
        ((Dn x q : ℝ) : ℂ) - ∫ q' : Vec2, ((moll3 n (q - q') : ℝ) : ℂ) * v.grad (xyz3 (x, q' 0, q' 1)) j
      have hf_diff_mem : MemLp f_diff 2 μa := by
        -- Bounded in norm by C * (‖V0 x‖_L2 + ‖grad x‖_L2)
        have hDn_mem : MemLp (fun x => ((Dn x q : ℝ) : ℂ)) 2 μa := by
          have hC : Integrable (fun z : Vec2 => dmoll z ^ 2) volume := by
            have := (memLp_two_iff_integrable_sq_norm hdmoll_mem.aestronglyMeasurable).mp hdmoll_mem
            simpa only [Real.norm_eq_abs, sq_abs] using this
          have hD_meas : AEStronglyMeasurable (fun x => Dn x q) μa := by
            have hjoint : AEStronglyMeasurable (fun p : ℝ × Vec2 => dmoll (q - p.2) * V0 p.1 p.2) μ3 :=
              ((hdmoll_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.comp_snd).mul
                hV0_mem.aestronglyMeasurable
            exact hjoint.integral_prod_right'
          apply (memLp_two_iff_integrable_sq_norm
            (Complex.continuous_ofReal.comp_aestronglyMeasurable hD_meas)).mpr
          refine Integrable.mono' (hV0_sq.integral_prod_left.const_mul (∫ z : Vec2, dmoll z ^ 2))
            ((Complex.continuous_ofReal.comp_aestronglyMeasurable hD_meas).norm.pow 2) ?_
          filter_upwards [hV0_slice_x] with x hx
          simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.norm_of_nonneg (sq_nonneg _)]
          have hsh : MemLp (fun q' : Vec2 => dmoll (q - q')) 2 volume := by
            have hmp : MeasurePreserving (fun q' : Vec2 => q - q') volume volume := by
              have h1 : (fun q' : Vec2 => q - q') = (fun z => q + z) ∘ (fun z => -z) := by
                funext z; simp [sub_eq_add_neg]
              rw [h1]
              exact (measurePreserving_add_left volume q).comp (Measure.measurePreserving_neg volume)
            exact hdmoll_mem.comp_measurePreserving hmp
          have hcs := (real_cauchy_schwarz3 hsh hx).2
          have hsh_eq : (∫ q' : Vec2, dmoll (q - q') ^ 2) = ∫ z : Vec2, dmoll z ^ 2 :=
            integral_sub_left_eq_self (fun z => dmoll z ^ 2) volume q
          rw [hsh_eq] at hcs
          exact hcs
        have hGnC_mem : MemLp (fun x =>
            ∫ q' : Vec2, ((moll3 n (q - q') : ℝ) : ℂ) * v.grad (xyz3 (x, q' 0, q' 1)) j) 2 μa := by
          have hgrad_mem : MemLp (fun p : ℝ × Vec2 => v.grad (xyz3 (p.1, p.2 0, p.2 1)) j) 2 μ3 :=
            (v.memLp_grad j).comp_measurePreserving hmp3
          have hgrad_sq : Integrable (fun p : ℝ × Vec2 => ‖v.grad (xyz3 (p.1, p.2 0, p.2 1)) j‖ ^ 2) μ3 :=
            (memLp_two_iff_integrable_sq_norm hgrad_mem.aestronglyMeasurable).mp hgrad_mem
          have hmeas : AEStronglyMeasurable (fun x =>
              ∫ q' : Vec2, ((moll3 n (q - q') : ℝ) : ℂ) * v.grad (xyz3 (x, q' 0, q' 1)) j) μa := by
            have hjoint : AEStronglyMeasurable (fun p : ℝ × Vec2 =>
                ((moll3 n (q - p.2) : ℝ) : ℂ) * v.grad (xyz3 (p.1, p.2 0, p.2 1)) j) μ3 :=
              ((Complex.continuous_ofReal.comp ((wgBump3 n).continuous_normed.comp
                (continuous_const.sub continuous_id))).aestronglyMeasurable.comp_snd).mul
                hgrad_mem.aestronglyMeasurable
            exact hjoint.integral_prod_right'
          apply (memLp_two_iff_integrable_sq_norm hmeas).mpr
          refine Integrable.mono' (hgrad_sq.integral_prod_left.const_mul (∫ z : Vec2, moll3 n z ^ 2))
            (hmeas.norm.pow 2) ?_
          filter_upwards [ae_slice_memLp_left3 hgrad_mem] with x hx
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hsh : MemLp (fun q' : Vec2 => moll3 n (q - q')) 2 volume := by
            have hmp : MeasurePreserving (fun q' : Vec2 => q - q') volume volume := by
              have h1 : (fun q' : Vec2 => q - q') = (fun z => q + z) ∘ (fun z => -z) := by
                funext z; simp [sub_eq_add_neg]
              rw [h1]
              exact (measurePreserving_add_left volume q).comp (Measure.measurePreserving_neg volume)
            exact hmoll_mem.comp_measurePreserving hmp
          have hnorm_mem : MemLp (fun q' : Vec2 => ‖v.grad (xyz3 (x, q' 0, q' 1)) j‖) 2 volume :=
            hx.norm
          have hle : ‖∫ q' : Vec2, ((moll3 n (q - q') : ℝ) : ℂ) * v.grad (xyz3 (x, q' 0, q' 1)) j‖ ≤
              ∫ q' : Vec2, moll3 n (q - q') * ‖v.grad (xyz3 (x, q' 0, q' 1)) j‖ := by
            refine (norm_integral_le_integral_norm _).trans_eq ?_
            congr 1; funext q'
            have hm_nn : 0 ≤ moll3 n (q - q') := (wgBump3 n).nonneg_normed _
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm_nn]
          have hsq := (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans
            (real_cauchy_schwarz3 hsh hnorm_mem).2
          have hsh_eq : (∫ q' : Vec2, moll3 n (q - q') ^ 2) = ∫ z : Vec2, moll3 n z ^ 2 :=
            integral_sub_left_eq_self (fun z => moll3 n z ^ 2) volume q
          rw [hsh_eq] at hsq
          exact hsq
        exact hDn_mem.sub hGnC_mem
      have hcoeff_zero (m : ℤ) : AddCircle.fourierCoeffOn ha f_diff m = 0 := by
        -- Test v.weakDeriv j with χ_m(r) = exp(-2π i m r 0 / a) * (moll3 n (q - toVec23 (r 1, r 2)))
        let proj2 : Vec3 →L[ℝ] Vec2 :=
          ((EuclideanSpace.proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ).smulRight
            (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) +
          ((EuclideanSpace.proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).smulRight
            (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
        have hproj2_apply (r : Vec3) : proj2 r = toVec23 (r 1, r 2) := by
          ext i; fin_cases i <;> simp [proj2, toVec23]
        let expX : Vec3 → ℂ := fun r =>
          Complex.exp (-Complex.I * ((2 * Real.pi * (m : ℝ) / a * r 0 : ℝ) : ℂ))
        let bumpR : Vec3 → ℂ := fun r => ((moll3 n (q - proj2 r) : ℝ) : ℂ)
        let χ : Vec3 → ℂ := fun r => expX r * bumpR r
        have hχ_cd : ContDiff ℝ 1 χ := by
          have h1 : ContDiff ℝ 1 expX :=
            (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
              (EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).contDiff))).cexp
          have h2 : ContDiff ℝ 1 bumpR :=
            Complex.ofRealCLM.contDiff.comp
              (((wgBump3 n).contDiff_normed (n := 1)).comp (contDiff_const.sub proj2.contDiff))
          exact h1.mul h2
        have hχ_supp : ∃ R0 : ℝ, ∀ r : Vec3, R0 < (r 1) ^ 2 + (r 2) ^ 2 → χ r = 0 := by
          refine ⟨(‖q‖ + 1) ^ 2, fun r hr => ?_⟩
          have hnorm : ‖q‖ + 1 < ‖proj2 r‖ := by
            have hsq : ‖proj2 r‖ ^ 2 = (r 1) ^ 2 + (r 2) ^ 2 := by
              rw [hproj2_apply, EuclideanSpace.norm_sq_eq]; simp [toVec23, Fin.sum_univ_two]
            nlinarith [norm_nonneg (proj2 r), norm_nonneg q]
          have hgt : 1 / ((n : ℝ) + 1) ≤ ‖q - proj2 r‖ := by
            have htri := norm_sub_norm_le (proj2 r) q
            rw [norm_sub_rev] at htri
            have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
            linarith
          have hz : moll3 n (q - proj2 r) = 0 := by
            by_contra hne
            have hmem : q - proj2 r ∈ Function.support (moll3 n) := hne
            unfold moll3 at hmem
            rw [(wgBump3 n).support_normed_eq, Metric.mem_ball, dist_zero_right] at hmem
            change ‖q - proj2 r‖ < 1 / ((n : ℝ) + 1) at hmem
            linarith
          simp [χ, bumpR, hz]
        have hχ_per : ∀ r : Vec3, χ (r + a • EuclideanSpace.single 0 1) = χ r := by
          intro r
          have h0 : (r + a • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = r 0 + a := by simp
          have h1 : proj2 (r + a • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = proj2 r := by
            rw [hproj2_apply, hproj2_apply]; ext i; fin_cases i <;> simp [toVec23]
          dsimp only [χ, expX, bumpR]
          rw [h0, h1]
          congr 1
          have harg : -Complex.I * ((2 * Real.pi * (m : ℝ) / a * (r 0 + a) : ℝ) : ℂ) =
              -Complex.I * ((2 * Real.pi * (m : ℝ) / a * r 0 : ℝ) : ℂ) +
                ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
            push_cast; field_simp; ring
          rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        have hχ_deriv (r : Vec3) :
            fderiv ℝ χ r (EuclideanSpace.single j 1) =
              expX r * ((-(dmoll (q - proj2 r)) : ℝ) : ℂ) := by
          have hexp_d : HasFDerivAt expX
              (expX r • ((-Complex.I * ((2 * Real.pi * (m : ℝ) / a : ℝ) : ℂ)) •
                (Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ)))) r := by
            let lin : Vec3 →L[ℝ] ℂ := (-Complex.I * ((2 * Real.pi * (m : ℝ) / a : ℝ) : ℂ)) •
              (Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ))
            have hlin_eq : expX = fun x => Complex.exp (lin x) := by
              funext x; simp [expX, lin]; congr 1; push_cast; ring
            rw [hlin_eq]
            exact lin.hasFDerivAt.cexp
          have hbump_d : HasFDerivAt bumpR
              (Complex.ofRealCLM.comp ((fderiv ℝ (moll3 n) (q - proj2 r)).comp (-proj2))) r := by
            have hsub : HasFDerivAt (fun x : Vec3 => q - proj2 x) (-proj2) r := by
              convert (hasFDerivAt_const q r).sub proj2.hasFDerivAt using 1
              simp
            have hm1 := (((wgBump3 n).contDiff_normed (μ := volume) (n := 1)).differentiable one_ne_zero
              (q - proj2 r)).hasFDerivAt.comp r hsub
            exact (Complex.ofRealCLM.hasFDerivAt (x := moll3 n (q - proj2 r))).comp r hm1
          have hd := hexp_d.mul hbump_d
          change fderiv ℝ (expX * bumpR) r (EuclideanSpace.single j 1) = _
          rw [hd.fderiv]
          have hj0 : (EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ) (EuclideanSpace.single j 1) = 0 := by
            rcases hj with rfl | rfl <;> simp
          have hproj_j : proj2 (EuclideanSpace.single j 1) = e2 := by
            rw [hproj2_apply]
            rcases hj with rfl | rfl <;> (ext i; fin_cases i <;> simp [toVec23, e2, j2])
          change expX r • Complex.ofRealCLM (fderiv ℝ (moll3 n) (q - proj2 r) (-proj2 (EuclideanSpace.single j 1))) +
            bumpR r • (expX r • ((-Complex.I * ((2 * Real.pi * (m : ℝ) / a : ℝ) : ℂ)) •
              Complex.ofRealCLM ((EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ) (EuclideanSpace.single j 1)))) = _
          rw [hj0, hproj_j, map_neg]
          simp [dmoll, smul_eq_mul]
        have hw := v.weakDeriv j χ hχ_cd hχ_supp hχ_per
        -- Rewrite both integrals via hmp3 + Fubini
        have hlhs_int : Integrable (fun p : ℝ × Vec2 =>
            ((V0 p.1 p.2 : ℝ) : ℂ) * fderiv ℝ χ (xyz3 (p.1, p.2 0, p.2 1)) (EuclideanSpace.single j 1)) μ3 := by
          have hdmoll_norm : MemLp (fun p : ℝ × Vec2 => dmoll (q - p.2)) 2 μ3 := by
            have hsh : MemLp (fun q' : Vec2 => dmoll (q - q')) 2 volume := by
              have hmp : MeasurePreserving (fun q' : Vec2 => q - q') volume volume := by
                have h1 : (fun q' : Vec2 => q - q') = (fun z => q + z) ∘ (fun z => -z) := by
                  funext z; simp [sub_eq_add_neg]
                rw [h1]
                exact (measurePreserving_add_left volume q).comp (Measure.measurePreserving_neg volume)
              exact hdmoll_mem.comp_measurePreserving hmp
            have h1 : Integrable (fun p : ℝ × Vec2 => (1 : ℝ) * (dmoll (q - p.2)) ^ 2) μ3 := by
              have hμa_fin : Integrable (fun _ : ℝ => (1 : ℝ)) μa := by
                haveI : IsFiniteMeasure μa := by constructor; simp [μa, Real.volume_Ioc]
                exact integrable_const 1
              have h2 : Integrable (fun q' : Vec2 => dmoll (q - q') ^ 2) volume := by
                have := (memLp_two_iff_integrable_sq_norm hsh.aestronglyMeasurable).mp hsh
                simpa only [Real.norm_eq_abs, sq_abs] using this
              exact hμa_fin.mul_prod h2
            refine (memLp_two_iff_integrable_sq_norm (hsh.aestronglyMeasurable.comp_snd)).mpr ?_
            simpa only [Real.norm_eq_abs, sq_abs, one_mul] using h1
          have hprod_i := (real_cauchy_schwarz3 hV0_mem hdmoll_norm).1
          refine Integrable.mono' hprod_i.abs ?_ (Filter.Eventually.of_forall fun p => ?_)
          · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hV0_mem.aestronglyMeasurable).mul
              ((((contDiff_one_iff_fderiv.mp hχ_cd).2).clm_apply continuous_const).aestronglyMeasurable.comp_measurePreserving hmp3)
          · rw [hχ_deriv]
            have hp2 : proj2 (xyz3 (p.1, p.2 0, p.2 1)) = p.2 := by
              rw [hproj2_apply]; ext i; fin_cases i <;> rfl
            rw [hp2]
            have hn_exp : ‖expX (xyz3 (p.1, p.2 0, p.2 1))‖ = 1 := by
              have : -Complex.I * ((2 * Real.pi * (m : ℝ) / a * p.1 : ℝ) : ℂ) =
                  ((-(2 * Real.pi * (m : ℝ) / a * p.1) : ℝ) : ℂ) * Complex.I := by push_cast; ring
              change ‖Complex.exp (-Complex.I * ((2 * Real.pi * (m : ℝ) / a * p.1 : ℝ) : ℂ))‖ = 1
              rw [this, Complex.norm_exp_ofReal_mul_I]
            rw [norm_mul, norm_mul, hn_exp, one_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_mul]
        have hrhs_int : Integrable (fun p : ℝ × Vec2 =>
            v.grad (xyz3 (p.1, p.2 0, p.2 1)) j * χ (xyz3 (p.1, p.2 0, p.2 1))) μ3 := by
          have hmoll_norm : MemLp (fun p : ℝ × Vec2 => moll3 n (q - p.2)) 2 μ3 := by
            have hsh : MemLp (fun q' : Vec2 => moll3 n (q - q')) 2 volume := by
              have hmp : MeasurePreserving (fun q' : Vec2 => q - q') volume volume := by
                have h1 : (fun q' : Vec2 => q - q') = (fun z => q + z) ∘ (fun z => -z) := by
                  funext z; simp [sub_eq_add_neg]
                rw [h1]
                exact (measurePreserving_add_left volume q).comp (Measure.measurePreserving_neg volume)
              exact hmoll_mem.comp_measurePreserving hmp
            have h1 : Integrable (fun p : ℝ × Vec2 => (1 : ℝ) * (moll3 n (q - p.2)) ^ 2) μ3 := by
              have hμa_fin : Integrable (fun _ : ℝ => (1 : ℝ)) μa := by
                haveI : IsFiniteMeasure μa := by constructor; simp [μa, Real.volume_Ioc]
                exact integrable_const 1
              have h2 : Integrable (fun q' : Vec2 => moll3 n (q - q') ^ 2) volume := by
                have := (memLp_two_iff_integrable_sq_norm hsh.aestronglyMeasurable).mp hsh
                simpa only [Real.norm_eq_abs, sq_abs] using this
              exact hμa_fin.mul_prod h2
            refine (memLp_two_iff_integrable_sq_norm (hsh.aestronglyMeasurable.comp_snd)).mpr ?_
            simpa only [Real.norm_eq_abs, sq_abs, one_mul] using h1
          have hgn_mem : MemLp (fun p : ℝ × Vec2 => ‖v.grad (xyz3 (p.1, p.2 0, p.2 1)) j‖) 2 μ3 :=
            ((v.memLp_grad j).norm).comp_measurePreserving hmp3
          have hprod_i := (real_cauchy_schwarz3 hgn_mem hmoll_norm).1
          refine Integrable.mono' hprod_i.abs ?_ (Filter.Eventually.of_forall fun p => ?_)
          · exact ((v.memLp_grad j).aestronglyMeasurable.comp_measurePreserving hmp3).mul
              (hχ_cd.continuous.aestronglyMeasurable.comp_measurePreserving hmp3)
          · have hp2 : proj2 (xyz3 (p.1, p.2 0, p.2 1)) = p.2 := by
              rw [hproj2_apply]; ext i; fin_cases i <;> rfl
            have hn_exp : ‖expX (xyz3 (p.1, p.2 0, p.2 1))‖ = 1 := by
              have : -Complex.I * ((2 * Real.pi * (m : ℝ) / a * p.1 : ℝ) : ℂ) =
                  ((-(2 * Real.pi * (m : ℝ) / a * p.1) : ℝ) : ℂ) * Complex.I := by push_cast; ring
              change ‖Complex.exp (-Complex.I * ((2 * Real.pi * (m : ℝ) / a * p.1 : ℝ) : ℂ))‖ = 1
              rw [this, Complex.norm_exp_ofReal_mul_I]
            dsimp only [χ, bumpR]
            rw [hp2, norm_mul, norm_mul, hn_exp, one_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_mul, abs_of_nonneg (norm_nonneg _)]
        have hlhs_eq : (∫ r in waveguideDomain a, v.psi r * fderiv ℝ χ r (EuclideanSpace.single j 1)) =
            -(∫ x in Set.Ioc 0 a, Complex.exp (-Complex.I * ((2 * Real.pi * (m : ℝ) / a * x : ℝ) : ℂ)) *
              ((Dn x q : ℝ) : ℂ)) := by
          rw [← hmp3.map_eq, integral_map hmp3.measurable.aemeasurable
            (by
              rw [hmp3.map_eq]
              exact v.memLp_psi.aestronglyMeasurable.mul
                (((contDiff_one_iff_fderiv.mp hχ_cd).2).clm_apply continuous_const).aestronglyMeasurable)]
          have hcongr : (fun p : ℝ × Vec2 =>
              v.psi (xyz3 (p.1, p.2 0, p.2 1)) * fderiv ℝ χ (xyz3 (p.1, p.2 0, p.2 1)) (EuclideanSpace.single j 1)) =
              fun p => ((V0 p.1 p.2 : ℝ) : ℂ) * fderiv ℝ χ (xyz3 (p.1, p.2 0, p.2 1)) (EuclideanSpace.single j 1) := by
            funext p; rw [hv_real]
          rw [hcongr, integral_prod _ hlhs_int, ← integral_neg]
          congr 1; funext x
          have hsub : (fun q' : Vec2 =>
              ((V0 x q' : ℝ) : ℂ) * fderiv ℝ χ (xyz3 (x, q' 0, q' 1)) (EuclideanSpace.single j 1)) =
              fun q' => (-(Complex.exp (-Complex.I * ((2 * Real.pi * (m : ℝ) / a * x : ℝ) : ℂ)))) *
                (((dmoll (q - q') * V0 x q' : ℝ) : ℂ)) := by
            funext q'
            rw [hχ_deriv]
            have hp2 : proj2 (xyz3 (x, q' 0, q' 1)) = q' := by rw [hproj2_apply]; ext i; fin_cases i <;> rfl
            have hp0 : (xyz3 (x, q' 0, q' 1)) 0 = x := rfl
            rw [hp2]; dsimp only [expX]; rw [hp0]; push_cast; ring
          rw [hsub, integral_const_mul, integral_complex_ofReal]
          change -(Complex.exp (-Complex.I * ((2 * Real.pi * (m : ℝ) / a * x : ℝ) : ℂ))) * ((Dn x q : ℝ) : ℂ) =
            -(Complex.exp (-Complex.I * ((2 * Real.pi * (m : ℝ) / a * x : ℝ) : ℂ)) * ((Dn x q : ℝ) : ℂ))
          ring
        have hrhs_eq : (∫ r in waveguideDomain a, v.grad r j * χ r) =
            ∫ x in Set.Ioc 0 a, Complex.exp (-Complex.I * ((2 * Real.pi * (m : ℝ) / a * x : ℝ) : ℂ)) *
              (∫ q' : Vec2, ((moll3 n (q - q') : ℝ) : ℂ) * v.grad (xyz3 (x, q' 0, q' 1)) j) := by
          rw [← hmp3.map_eq, integral_map hmp3.measurable.aemeasurable
            (by
              rw [hmp3.map_eq]
              exact (v.memLp_grad j).aestronglyMeasurable.mul hχ_cd.continuous.aestronglyMeasurable)]
          rw [integral_prod _ hrhs_int]
          congr 1; funext x
          have hsub : (fun q' : Vec2 =>
              v.grad (xyz3 (x, q' 0, q' 1)) j * χ (xyz3 (x, q' 0, q' 1))) =
              fun q' => Complex.exp (-Complex.I * ((2 * Real.pi * (m : ℝ) / a * x : ℝ) : ℂ)) *
                (((moll3 n (q - q') : ℝ) : ℂ) * v.grad (xyz3 (x, q' 0, q' 1)) j) := by
            funext q'
            dsimp only [χ, expX, bumpR]
            have hp2 : proj2 (xyz3 (x, q' 0, q' 1)) = q' := by rw [hproj2_apply]; ext i; fin_cases i <;> rfl
            have hp0 : (xyz3 (x, q' 0, q' 1)) 0 = x := rfl
            rw [hp2, hp0]; ring
          rw [hsub, integral_const_mul]
        rw [hlhs_eq, hrhs_eq, neg_inj] at hw
        rw [AddCircle.fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le ha.le]
        have h0 : a - 0 = a := sub_zero a
        simp only [one_div, smul_eq_mul, h0]
        have hint0 : (∫ x in Set.Ioc 0 a,
            (@AddCircle.fourier (a - 0) (-m)) (x : AddCircle (a - 0)) * f_diff x) = 0 := by
          have hfun : (fun x : ℝ => (@AddCircle.fourier (a - 0) (-m)) (x : AddCircle (a - 0)) * f_diff x) =
              fun x => Complex.exp (-Complex.I * ((2 * Real.pi * (m : ℝ) / a * x : ℝ) : ℂ)) * ((Dn x q : ℝ) : ℂ) -
                Complex.exp (-Complex.I * ((2 * Real.pi * (m : ℝ) / a * x : ℝ) : ℂ)) *
                  (∫ q' : Vec2, ((moll3 n (q - q') : ℝ) : ℂ) * v.grad (xyz3 (x, q' 0, q' 1)) j) := by
            funext x
            haveI : Fact (0 < a - 0) := ⟨by linarith⟩
            rw [AddCircle.fourier_coe_apply, h0]
            have hexp : Complex.exp (2 * Real.pi * Complex.I * (-m : ℤ) * x / a) =
                Complex.exp (-Complex.I * ((2 * Real.pi * (m : ℝ) / a * x : ℝ) : ℂ)) := by
              congr 1; push_cast; ring
            rw [hexp]; dsimp only [f_diff]; ring
          have hi1 : Integrable (fun x : ℝ =>
              Complex.exp (-Complex.I * ((2 * Real.pi * (m : ℝ) / a * x : ℝ) : ℂ)) * ((Dn x q : ℝ) : ℂ)) μa := by
            have h1 := hlhs_int.integral_prod_left.neg
            refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
            have hsub : (fun q' : Vec2 =>
                ((V0 x q' : ℝ) : ℂ) * fderiv ℝ χ (xyz3 (x, q' 0, q' 1)) (EuclideanSpace.single j 1)) =
                fun q' => (-(Complex.exp (-Complex.I * ((2 * Real.pi * (m : ℝ) / a * x : ℝ) : ℂ)))) *
                  (((dmoll (q - q') * V0 x q' : ℝ) : ℂ)) := by
              funext q'; rw [hχ_deriv]
              have hp2 : proj2 (xyz3 (x, q' 0, q' 1)) = q' := by rw [hproj2_apply]; ext i; fin_cases i <;> rfl
              have hp0 : (xyz3 (x, q' 0, q' 1)) 0 = x := rfl
              rw [hp2]; dsimp only [expX]; rw [hp0]; push_cast; ring
            change -(∫ q' : Vec2, _) = _
            rw [hsub, integral_const_mul, integral_complex_ofReal]
            dsimp only [Dn]
            ring
          have hi2 : Integrable (fun x : ℝ =>
              Complex.exp (-Complex.I * ((2 * Real.pi * (m : ℝ) / a * x : ℝ) : ℂ)) *
                (∫ q' : Vec2, ((moll3 n (q - q') : ℝ) : ℂ) * v.grad (xyz3 (x, q' 0, q' 1)) j)) μa := by
            have h2 := hrhs_int.integral_prod_left
            refine h2.congr (Filter.Eventually.of_forall fun x => ?_)
            have hsub : (fun q' : Vec2 =>
                v.grad (xyz3 (x, q' 0, q' 1)) j * χ (xyz3 (x, q' 0, q' 1))) =
                fun q' => Complex.exp (-Complex.I * ((2 * Real.pi * (m : ℝ) / a * x : ℝ) : ℂ)) *
                  (((moll3 n (q - q') : ℝ) : ℂ) * v.grad (xyz3 (x, q' 0, q' 1)) j) := by
              funext q'; dsimp only [χ, expX, bumpR]
              have hp2 : proj2 (xyz3 (x, q' 0, q' 1)) = q' := by rw [hproj2_apply]; ext i; fin_cases i <;> rfl
              have hp0 : (xyz3 (x, q' 0, q' 1)) 0 = x := rfl
              rw [hp2, hp0]; ring
            change (∫ q' : Vec2, _) = _
            rw [hsub, integral_const_mul]
          rw [hfun, integral_sub hi1 hi2, hw, sub_self]
        rw [hint0, smul_zero]
      have hhs := AddCircle.hasSum_sq_fourierCoeffOn ha hf_diff_mem
      simp only [hcoeff_zero, norm_zero, zero_pow two_ne_zero] at hhs
      have hzero_int : (∫ x in Set.Ioc 0 a, ‖f_diff x‖ ^ 2) = 0 := by
        have h1 := hhs.unique hasSum_zero
        rw [intervalIntegral.integral_of_le ha.le] at h1
        simp only [sub_zero, one_div, smul_eq_mul] at h1
        exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero ha.ne')
      have hf2_int : Integrable (fun x => ‖f_diff x‖ ^ 2) μa :=
        (memLp_two_iff_integrable_sq_norm hf_diff_mem.aestronglyMeasurable).mp hf_diff_mem
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) hf2_int).mp hzero_int
      filter_upwards [hae0, hG0_slice_x,
        ae_slice_memLp_left3 ((v.memLp_grad j).comp_measurePreserving hmp3)] with x hx _ hgm
      have hfd0 : f_diff x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
      have heqC : ((Dn x q : ℝ) : ℂ) =
          ∫ q' : Vec2, ((moll3 n (q - q') : ℝ) : ℂ) * v.grad (xyz3 (x, q' 0, q' 1)) j :=
        sub_eq_zero.mp hfd0
      have hre := congrArg Complex.re heqC
      rw [Complex.ofReal_re] at hre
      have hint_grad : Integrable (fun q' : Vec2 =>
          ((moll3 n (q - q') : ℝ) : ℂ) * v.grad (xyz3 (x, q' 0, q' 1)) j) volume := by
        have hsh : MemLp (fun q' : Vec2 => moll3 n (q - q')) 2 volume := by
          have hmp : MeasurePreserving (fun q' : Vec2 => q - q') volume volume := by
            have h1 : (fun q' : Vec2 => q - q') = (fun z => q + z) ∘ (fun z => -z) := by
              funext z; simp [sub_eq_add_neg]
            rw [h1]
            exact (measurePreserving_add_left volume q).comp (Measure.measurePreserving_neg volume)
          exact hmoll_mem.comp_measurePreserving hmp
        have hgn : MemLp (fun q' : Vec2 => ‖v.grad (xyz3 (x, q' 0, q' 1)) j‖) 2 volume := hgm.norm
        refine Integrable.mono' (real_cauchy_schwarz3 hsh hgn).1.abs
          ((Complex.continuous_ofReal.comp ((wgBump3 n).continuous_normed.comp
            (continuous_const.sub continuous_id))).aestronglyMeasurable.mul hgm.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun q' => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
      rw [hre, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_grad]
      congr 1; funext q'
      simp [Gn, mollify23, G0]

private lemma wg_ibp_moll3 {a : ℝ} {V : ℝ → ℝ → ℝ}
    (v : WaveguideState3D a V) (hv_real : ∀ r : Vec3, v.psi r = ((‖v.psi r‖ : ℝ) : ℂ))
    (j : Fin 3) (hj : j = 1 ∨ j = 2)
    (Φ : Vec2 → ℂ) (hΦ_cd : ContDiff ℝ 1 Φ) (hΦ_supp : HasCompactSupport Φ)
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    let j2 : Fin 2 := if j = 1 then 0 else 1
    let e2 : Vec2 := EuclideanSpace.single j2 1
    let V0 : ℝ → Vec2 → ℝ := fun x q => ‖v.psi (xyz3 (x, q 0, q 1))‖
    let G0 : ℝ → Vec2 → ℝ := fun x q => (v.grad (xyz3 (x, q 0, q 1)) j).re
    let Vn : ℝ → Vec2 → ℝ := fun x q => mollify23 n (V0 x) q
    let Gn : ℝ → Vec2 → ℝ := fun x q => mollify23 n (G0 x) q
    let Rne : Vec2 → ℝ := fun q => Real.sqrt (a⁻¹ * (∫ x in Set.Ioc 0 a, Vn x q ^ 2) + ε ^ 2)
    (∫ q : Vec2, ((Rne q : ℝ) : ℂ) * fderiv ℝ Φ q e2) =
      -(∫ q : Vec2, (((a * Rne q)⁻¹ * (∫ x in Set.Ioc 0 a, Vn x q * Gn x q) : ℝ) : ℂ) * Φ q) := by
  intro j2 e2 V0 G0 Vn0 Gn0 Rne0
  have ha : 0 < a := v.hLx
  let μa : Measure ℝ := volume.restrict (Set.Ioc 0 a)
  let μ3 : Measure (ℝ × Vec2) := μa.prod volume
  have hmp3 : MeasurePreserving (fun p : ℝ × Vec2 => xyz3 (p.1, p.2 0, p.2 1))
      μ3 (volume.restrict (waveguideDomain a)) := by
    have h1 : MeasurePreserving xyz3 (μa.prod planeMeasure3) (volume.restrict (waveguideDomain a)) := by
      simpa only [Set.mem_univ, and_true, Measure.restrict_univ, waveguideDomain, planeMeasure3, μa] using
        xyz_measure3 a Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
    have h2 : MeasurePreserving (fun p : ℝ × Vec2 => (p.1, toVec2Equiv3.symm p.2))
        μ3 (μa.prod planeMeasure3) :=
      (MeasurePreserving.id μa).prod toVec2Equiv_mp3.symm
    have hcomp := h1.comp h2
    have hfun : (xyz3 ∘ fun p : ℝ × Vec2 => (p.1, toVec2Equiv3.symm p.2)) =
        fun p : ℝ × Vec2 => xyz3 (p.1, p.2 0, p.2 1) := by
      funext p; simp [Function.comp_apply, toVec2Equiv3_symm_apply]
    exact hfun ▸ hcomp
  have hV0_mem : MemLp (fun p : ℝ × Vec2 => V0 p.1 p.2) 2 μ3 :=
    (v.memLp_psi.norm).comp_measurePreserving hmp3
  have hG0_mem : MemLp (fun p : ℝ × Vec2 => G0 p.1 p.2) 2 μ3 :=
    (Complex.reCLM.comp_memLp' (v.memLp_grad j)).comp_measurePreserving hmp3
  have hV0_sq : Integrable (fun p : ℝ × Vec2 => V0 p.1 p.2 ^ 2) μ3 := by
    have := (memLp_two_iff_integrable_sq_norm hV0_mem.aestronglyMeasurable).mp hV0_mem
    simpa only [Real.norm_eq_abs, sq_abs] using this
  have hG0_sq : Integrable (fun p : ℝ × Vec2 => G0 p.1 p.2 ^ 2) μ3 := by
    have := (memLp_two_iff_integrable_sq_norm hG0_mem.aestronglyMeasurable).mp hG0_mem
    simpa only [Real.norm_eq_abs, sq_abs] using this
  have hV0_slice_x : ∀ᵐ x ∂μa, MemLp (V0 x) 2 volume := ae_slice_memLp_left3 hV0_mem
  have hG0_slice_x : ∀ᵐ x ∂μa, MemLp (G0 x) 2 volume := ae_slice_memLp_left3 hG0_mem
  let Vn (k : ℕ) (x : ℝ) (q : Vec2) : ℝ := mollify23 k (V0 x) q
  let Gn (k : ℕ) (x : ℝ) (q : Vec2) : ℝ := mollify23 k (G0 x) q
  let Rne (k : ℕ) (q : Vec2) : ℝ := Real.sqrt (a⁻¹ * (∫ x in Set.Ioc 0 a, Vn k x q ^ 2) + ε ^ 2)
  change (∫ q : Vec2, ((Rne n q : ℝ) : ℂ) * fderiv ℝ Φ q e2) =
    -(∫ q : Vec2, (((a * Rne n q)⁻¹ * (∫ x in Set.Ioc 0 a, Vn n x q * Gn n x q) : ℝ) : ℂ) * Φ q)
  let dmoll : Vec2 → ℝ := fun z => fderiv ℝ (moll3 n) z e2
  have hdmoll_cont : Continuous dmoll :=
    (((contDiff_one_iff_fderiv.mp ((wgBump3 n).contDiff_normed (n := 1))).2).clm_apply
      continuous_const)
  have hdmoll_supp : HasCompactSupport dmoll := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((wgBump3 n).hasCompactSupport_normed (μ := volume)).isCompact ?_
    intro z hz
    by_contra hnot
    have hev : moll3 n =ᶠ[𝓝 z] 0 := by
      have hopen : IsOpen (tsupport (moll3 n))ᶜ := isClosed_tsupport (moll3 n) |>.isOpen_compl
      filter_upwards [hopen.mem_nhds hnot] with y hy
      by_contra hne; exact hy (subset_tsupport (moll3 n) hne)
    have hfd : fderiv ℝ (moll3 n) z = 0 := by
      rw [hev.fderiv_eq]; simp
    exact hz (by simp [dmoll, hfd])
  have hdmoll_mem : MemLp dmoll 2 volume := by
    have h1 : Integrable (fun z : Vec2 => ‖dmoll z‖ ^ 2) volume :=
      (hdmoll_cont.norm.pow 2).integrable_of_hasCompactSupport
        (show HasCompactSupport ((fun x : ℝ => ‖x‖ ^ 2) ∘ dmoll) from
          hdmoll_supp.comp_left (by simp))
    exact (memLp_two_iff_integrable_sq_norm hdmoll_cont.aestronglyMeasurable).mpr h1
  have hmoll_mem : MemLp (moll3 n) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm
      ((wgBump3 n).continuous_normed (μ := volume)).aestronglyMeasurable).mpr ?_
    simpa only [moll3, Real.norm_eq_abs, sq_abs] using moll3_sq_integrable n
  let Dn (x : ℝ) (q : Vec2) : ℝ := ∫ q' : Vec2, dmoll (q - q') * V0 x q'
  have hD_eq_G (q : Vec2) : ∀ᵐ x ∂μa, Dn x q = Gn n x q :=
    wg_moll_deriv_eq_grad3 v hv_real j hj n q
  suffices hgoal : (∫ q : Vec2, ((Rne n q : ℝ) : ℂ) * fderiv ℝ Φ q e2) =
      -(∫ q : Vec2, (((a * Rne n q)⁻¹ * (∫ x in Set.Ioc 0 a, Vn n x q * Gn n x q) : ℝ) : ℂ) * Φ q) from hgoal
  · -- (b) Differentiability of t ↦ Rne n (q + t • e2) for every q
    have hRne_deriv (q : Vec2) :
        HasDerivAt (fun t : ℝ => Rne n (q + t • e2))
          ((a * Rne n q)⁻¹ * ∫ x in Set.Ioc 0 a, Vn n x q * Gn n x q) 0 := by
      -- First: for a.e. x and all t, HasDerivAt (t ↦ Vn n x (q + t • e2)) (Dn x (q + t • e2)) t
      have hVn_deriv (x : ℝ) (hx : MemLp (V0 x) 2 volume) (t0 : ℝ) :
          HasDerivAt (fun t : ℝ => Vn n x (q + t • e2)) (Dn x (q + t0 • e2)) t0 := by
        obtain ⟨M, hM⟩ := hdmoll_supp.isCompact.exists_bound_of_continuousOn hdmoll_cont.continuousOn
        have hM0 : 0 ≤ max M 0 := le_max_right _ _
        let B : Set Vec2 := Metric.closedBall (q + t0 • e2) 2
        have hbound_int : Integrable (B.indicator (fun q' : Vec2 => max M 0 * |V0 x q'|)) volume := by
          have hloc := hx.locallyIntegrable (by norm_num)
          have hon : IntegrableOn (fun q' : Vec2 => max M 0 * |V0 x q'|) B volume :=
            ((hloc.integrableOn_isCompact (isCompact_closedBall (q + t0 • e2) 2)).norm.const_mul (max M 0)).congr
              (Filter.Eventually.of_forall fun q' => by dsimp only; rw [Real.norm_eq_abs])
          exact hon.integrable_indicator measurableSet_closedBall
        have hF_meas (t : ℝ) : AEStronglyMeasurable (fun q' : Vec2 => moll3 n (q + t • e2 - q') * V0 x q') volume :=
          (show Continuous (fun q' : Vec2 => moll3 n (q + t • e2 - q')) from
            (wgBump3 n).continuous_normed.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
            hx.aestronglyMeasurable
        have hF'_meas : AEStronglyMeasurable (fun q' : Vec2 => dmoll (q + t0 • e2 - q') * V0 x q') volume :=
          (show Continuous (fun q' : Vec2 => dmoll (q + t0 • e2 - q')) from
            hdmoll_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
            hx.aestronglyMeasurable
        change HasDerivAt (fun t : ℝ => ∫ q' : Vec2, moll3 n (q + t • e2 - q') * V0 x q')
          (∫ q' : Vec2, dmoll (q + t0 • e2 - q') * V0 x q') t0
        refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (F := fun t q' => moll3 n (q + t • e2 - q') * V0 x q')
          (F' := fun t q' => dmoll (q + t • e2 - q') * V0 x q')
          (Metric.ball_mem_nhds t0 zero_lt_one)
          (Filter.Eventually.of_forall hF_meas)
          ?_
          hF'_meas
          (Filter.Eventually.of_forall fun q' t ht => ?_)
          hbound_int
          (Filter.Eventually.of_forall fun q' t _ => ?_)).2
        · have hsh : MemLp (fun q' : Vec2 => moll3 n (q + t0 • e2 - q')) 2 volume := by
            have hmp : MeasurePreserving (fun q' : Vec2 => q + t0 • e2 - q') volume volume := by
              have h1 : (fun q' : Vec2 => q + t0 • e2 - q') = (fun z => q + t0 • e2 + z) ∘ (fun z => -z) := by
                funext z; simp [sub_eq_add_neg]
              rw [h1]
              exact (measurePreserving_add_left volume _).comp (Measure.measurePreserving_neg volume)
            exact hmoll_mem.comp_measurePreserving hmp
          exact (real_cauchy_schwarz3 hsh hx).1
        · rw [Metric.mem_ball, Real.dist_eq] at ht
          by_cases hq' : q' ∈ B
          · rw [Set.indicator_of_mem hq', Real.norm_eq_abs, abs_mul]
            have hdm : |dmoll (q + t • e2 - q')| ≤ max M 0 := by
              by_cases hsup : q + t • e2 - q' ∈ tsupport dmoll
              · exact (hM _ hsup).trans (le_max_left _ _)
              · have : dmoll (q + t • e2 - q') = 0 := by
                  by_contra hne; exact hsup (subset_tsupport dmoll hne)
                rw [this, abs_zero]; exact hM0
            exact mul_le_mul_of_nonneg_right hdm (abs_nonneg _)
          · rw [Set.indicator_of_notMem hq']
            have hnorm_gt : 1 < ‖q + t • e2 - q'‖ := by
              rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hq'
              have he2 : ‖e2‖ = 1 := by simp [e2]
              have hdiff : (q + t0 • e2 - q') - (-(t - t0)) • e2 = q + t • e2 - q' := by
                ext i; simp; ring
              have htri := norm_sub_norm_le (q + t0 • e2 - q') ((-(t - t0)) • e2)
              have hsm : ‖(-(t - t0)) • e2‖ < 1 := by
                rw [norm_smul, Real.norm_eq_abs, abs_neg, he2, mul_one]; exact ht
              rw [hdiff] at htri
              have h1 : 2 < ‖q + t0 • e2 - q'‖ := by rwa [norm_sub_rev] at hq'
              linarith
            have hzero : dmoll (q + t • e2 - q') = 0 := by
              have hnot : q + t • e2 - q' ∉ tsupport (moll3 n) := by
                unfold moll3
                rw [(wgBump3 n).tsupport_normed_eq, Metric.mem_closedBall, dist_zero_right, not_le]
                have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
                change 1 / ((n : ℝ) + 1) < ‖q + t • e2 - q'‖
                linarith
              have hopen : IsOpen (tsupport (moll3 n))ᶜ := (isClosed_tsupport (moll3 n)).isOpen_compl
              have hev : moll3 n =ᶠ[𝓝 (q + t • e2 - q')] 0 := by
                filter_upwards [hopen.mem_nhds hnot] with y hy
                by_contra hne; exact hy (subset_tsupport (moll3 n) hne)
              simp [dmoll, hev.fderiv_eq]
            rw [hzero, zero_mul, norm_zero]
        · have hline : HasDerivAt (fun s : ℝ => q + s • e2 - q') e2 t := by
            have h1 : HasDerivAt (fun s : ℝ => s • e2) e2 t := by
              simpa only [one_smul] using (hasDerivAt_id' t).smul_const e2
            exact (h1.const_add q).sub_const q'
          have hm1 := (((wgBump3 n).contDiff_normed (μ := volume) (n := 1)).differentiable one_ne_zero
            (q + t • e2 - q')).hasFDerivAt.comp_hasDerivAt t hline
          exact hm1.mul_const (V0 x q')
      -- Differentiate ∫ x in Ioc 0 a, Vn n x (q + t • e2) ^ 2 at t = 0
      let C1 := Real.sqrt (∫ z : Vec2, moll3 n z ^ 2)
      let C2 := Real.sqrt (∫ z : Vec2, dmoll z ^ 2)
      have hVn_bound (x : ℝ) (hx : MemLp (V0 x) 2 volume) (p : Vec2) :
          |Vn n x p| ≤ C1 * Real.sqrt (∫ q' : Vec2, V0 x q' ^ 2) := by
        have hsh : MemLp (fun q' : Vec2 => moll3 n (p - q')) 2 volume := by
          have hmp : MeasurePreserving (fun q' : Vec2 => p - q') volume volume := by
            have h1 : (fun q' : Vec2 => p - q') = (fun z => p + z) ∘ (fun z => -z) := by
              funext z; simp [sub_eq_add_neg]
            rw [h1]
            exact (measurePreserving_add_left volume p).comp (Measure.measurePreserving_neg volume)
          exact hmoll_mem.comp_measurePreserving hmp
        have hcs := (real_cauchy_schwarz3 hsh hx).2
        rw [integral_sub_left_eq_self (fun z => moll3 n z ^ 2) volume p] at hcs
        have hsq := Real.sqrt_le_sqrt hcs
        rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)] at hsq
        exact hsq
      have hDn_bound (x : ℝ) (hx : MemLp (V0 x) 2 volume) (p : Vec2) :
          |Dn x p| ≤ C2 * Real.sqrt (∫ q' : Vec2, V0 x q' ^ 2) := by
        have hsh : MemLp (fun q' : Vec2 => dmoll (p - q')) 2 volume := by
          have hmp : MeasurePreserving (fun q' : Vec2 => p - q') volume volume := by
            have h1 : (fun q' : Vec2 => p - q') = (fun z => p + z) ∘ (fun z => -z) := by
              funext z; simp [sub_eq_add_neg]
            rw [h1]
            exact (measurePreserving_add_left volume p).comp (Measure.measurePreserving_neg volume)
          exact hdmoll_mem.comp_measurePreserving hmp
        have hcs := (real_cauchy_schwarz3 hsh hx).2
        rw [integral_sub_left_eq_self (fun z => dmoll z ^ 2) volume p] at hcs
        have hsq := Real.sqrt_le_sqrt hcs
        rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)] at hsq
        exact hsq
      have hV_meas (p : Vec2) : AEStronglyMeasurable (fun x => Vn n x p) μa := by
        have hjoint : AEStronglyMeasurable (fun r : ℝ × Vec2 => moll3 n (p - r.2) * V0 r.1 r.2) μ3 :=
          (((wgBump3 n).continuous_normed.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.comp_snd).mul
            hV0_mem.aestronglyMeasurable
        exact hjoint.integral_prod_right'
      have hD_meas (p : Vec2) : AEStronglyMeasurable (fun x => Dn x p) μa := by
        have hjoint : AEStronglyMeasurable (fun r : ℝ × Vec2 => dmoll (p - r.2) * V0 r.1 r.2) μ3 :=
          ((hdmoll_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.comp_snd).mul
            hV0_mem.aestronglyMeasurable
        exact hjoint.integral_prod_right'
      have hsq_deriv : HasDerivAt (fun t : ℝ => ∫ x in Set.Ioc 0 a, Vn n x (q + t • e2) ^ 2)
          (∫ x in Set.Ioc 0 a, 2 * Vn n x q * Dn x q) 0 := by
        have h0_eq : (fun x : ℝ => 2 * Vn n x (q + (0 : ℝ) • e2) * Dn x (q + (0 : ℝ) • e2)) =
            fun x => 2 * Vn n x q * Dn x q := by funext x; simp
        refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (F := fun t x => Vn n x (q + t • e2) ^ 2)
          (F' := fun t x => 2 * Vn n x (q + t • e2) * Dn x (q + t • e2))
          (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
          (Filter.Eventually.of_forall fun t => (hV_meas (q + t • e2)).pow 2)
          ?_
          (by rw [h0_eq]; exact ((hV_meas q).const_mul 2).mul (hD_meas q))
          ?_
          (hV0_sq.integral_prod_left.const_mul (2 * C1 * C2))
          ?_).2 |> fun h => by rwa [h0_eq] at h
        · refine Integrable.mono' (hV0_sq.integral_prod_left.const_mul (C1 ^ 2))
            (by
              have h0 : (fun x : ℝ => Vn n x (q + (0 : ℝ) • e2) ^ 2) = fun x => Vn n x q ^ 2 := by
                funext x; simp
              rw [h0]; exact (hV_meas q).pow 2) ?_
          filter_upwards [hV0_slice_x] with x hx
          simp only [zero_smul, add_zero, Real.norm_of_nonneg (sq_nonneg _)]
          have hb := hVn_bound x hx q
          have h2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
          have hrt2 : Real.sqrt (∫ q' : Vec2, V0 x q' ^ 2) ^ 2 = ∫ q' : Vec2, V0 x q' ^ 2 :=
            Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
          rw [sq_abs, mul_pow, hrt2] at h2
          exact h2
        · filter_upwards [hV0_slice_x] with x hx
          intro t _
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          have h1 := hVn_bound x hx (q + t • e2)
          have h2 := hDn_bound x hx (q + t • e2)
          have hmul := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          have hsq : Real.sqrt (∫ q' : Vec2, V0 x q' ^ 2) * Real.sqrt (∫ q' : Vec2, V0 x q' ^ 2) =
              ∫ q' : Vec2, V0 x q' ^ 2 := Real.mul_self_sqrt (integral_nonneg fun _ => sq_nonneg _)
          have hrhs : C1 * Real.sqrt (∫ q' : Vec2, V0 x q' ^ 2) *
              (C2 * Real.sqrt (∫ q' : Vec2, V0 x q' ^ 2)) =
              C1 * C2 * ∫ q' : Vec2, V0 x q' ^ 2 := by
            calc
              C1 * Real.sqrt (∫ q' : Vec2, V0 x q' ^ 2) *
                  (C2 * Real.sqrt (∫ q' : Vec2, V0 x q' ^ 2))
                = C1 * C2 * (Real.sqrt (∫ q' : Vec2, V0 x q' ^ 2) *
                    Real.sqrt (∫ q' : Vec2, V0 x q' ^ 2)) := by ring
              _ = C1 * C2 * ∫ q' : Vec2, V0 x q' ^ 2 := by rw [hsq]
          linarith [hmul, hrhs]
        · filter_upwards [hV0_slice_x] with x hx
          intro t _
          have hd := (hVn_deriv x hx t).pow 2
          convert hd using 1
          ring
      have hpos : 0 < a⁻¹ * (∫ x in Set.Ioc 0 a, Vn n x q ^ 2) + ε ^ 2 := by
        have h1 : 0 ≤ a⁻¹ * (∫ x in Set.Ioc 0 a, Vn n x q ^ 2) :=
          mul_nonneg (inv_nonneg.mpr ha.le) (integral_nonneg fun _ => sq_nonneg _)
        nlinarith [sq_pos_of_pos hε]
      have hchain := (show HasDerivAt Real.sqrt
          (1 / (2 * Real.sqrt (a⁻¹ * (∫ x in Set.Ioc 0 a, Vn n x (q + (0 : ℝ) • e2) ^ 2) + ε ^ 2)))
          (a⁻¹ * (∫ x in Set.Ioc 0 a, Vn n x (q + (0 : ℝ) • e2) ^ 2) + ε ^ 2) by
          simpa only [zero_smul, add_zero] using Real.hasDerivAt_sqrt hpos.ne').comp 0
          ((hsq_deriv.const_mul a⁻¹).add_const (ε ^ 2))
      have hD_sub : (∫ x in Set.Ioc 0 a, 2 * Vn n x q * Dn x q) =
          2 * (∫ x in Set.Ioc 0 a, Vn n x q * Gn n x q) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [hD_eq_G q] with x hx
        rw [hx]; ring
      convert hchain using 1
      · funext t; simp [Rne]
      · rw [hD_sub]
        simp only [zero_smul, add_zero]
        have hRne_pos : 0 < Rne n q := Real.sqrt_pos.mpr hpos
        change (a * Rne n q)⁻¹ * (∫ x in Set.Ioc 0 a, Vn n x q * Gn n x q) =
          1 / (2 * Rne n q) * (a⁻¹ * (2 * ∫ x in Set.Ioc 0 a, Vn n x q * Gn n x q))
        field_simp
    -- (c) 1D FTC along e2 + Fubini on Vec2
    obtain ⟨K0, hK0⟩ := hΦ_supp.isCompact.isBounded.subset_closedBall (0 : Vec2)
    let K : ℝ := max K0 1
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let mkPt (s t : ℝ) : Vec2 := if j2 = 0 then toVec23 (t, s) else toVec23 (s, t)
    have hmk_mp : MeasurePreserving (fun p : ℝ × ℝ => mkPt p.1 p.2) planeMeasure3 volume := by
      by_cases hj2 : j2 = 0
      · have hfun : (fun p : ℝ × ℝ => mkPt p.1 p.2) = toVec23 ∘ Prod.swap := by
          funext p; simp [mkPt, hj2]; rfl
        rw [hfun]
        exact toVec2_mp3.comp (Measure.measurePreserving_swap)
      · have hfun : (fun p : ℝ × ℝ => mkPt p.1 p.2) = toVec23 := by
          funext p; simp [mkPt, hj2]
        rw [hfun]
        exact toVec2_mp3
    have hmk_add (s t h : ℝ) : mkPt s (t + h) = mkPt s t + h • e2 := by
      by_cases hj2 : j2 = 0
      · ext i; fin_cases i <;> simp [mkPt, hj2, e2, toVec23]
      · have hj2' : j2 = 1 := by omega
        ext i; fin_cases i <;> simp [mkPt, hj2, hj2', e2, toVec23]
    have hΦ_zero_far (s t : ℝ) (ht : K < |t|) : Φ (mkPt s t) = 0 := by
      by_contra hne
      have hmem : mkPt s t ∈ Metric.closedBall (0 : Vec2) K0 := hK0 (subset_tsupport Φ hne)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      have hnorm : |t| ≤ ‖mkPt s t‖ := by
        have hsq : t ^ 2 ≤ ‖mkPt s t‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          by_cases hj2 : j2 = 0
          · simp [mkPt, hj2, toVec23, Fin.sum_univ_two]; positivity
          · simp [mkPt, hj2, toVec23, Fin.sum_univ_two]; positivity
        have h1 := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] at h1
        exact h1
      have hK0K : K0 ≤ K := le_max_left _ _
      linarith
    -- For each s, 1D integral of ((Rne (mkPt s t) : ℂ) * ∂Φ + (∂Rne : ℂ) * Φ) over ℝ is 0
    have h1d (s : ℝ) :
        (∫ t : ℝ, ((Rne n (mkPt s t) : ℝ) : ℂ) * fderiv ℝ Φ (mkPt s t) e2 +
          (((a * Rne n (mkPt s t))⁻¹ * (∫ x in Set.Ioc 0 a, Vn n x (mkPt s t) * Gn n x (mkPt s t)) : ℝ) : ℂ) *
            Φ (mkPt s t)) = 0 := by
      let F1 : ℝ → ℂ := fun t => ((Rne n (mkPt s t) : ℝ) : ℂ) * Φ (mkPt s t)
      let F1' : ℝ → ℂ := fun t =>
        ((Rne n (mkPt s t) : ℝ) : ℂ) * fderiv ℝ Φ (mkPt s t) e2 +
        (((a * Rne n (mkPt s t))⁻¹ * (∫ x in Set.Ioc 0 a, Vn n x (mkPt s t) * Gn n x (mkPt s t)) : ℝ) : ℂ) *
          Φ (mkPt s t)
      have hderiv_all (t : ℝ) : HasDerivAt F1 (F1' t) t := by
        have hR : HasDerivAt (fun u : ℝ => Rne n (mkPt s u))
            ((a * Rne n (mkPt s t))⁻¹ * ∫ x in Set.Ioc 0 a, Vn n x (mkPt s t) * Gn n x (mkPt s t)) t := by
          have h0 : HasDerivAt (fun v : ℝ => Rne n (mkPt s t + v • e2))
              ((a * Rne n (mkPt s t))⁻¹ * ∫ x in Set.Ioc 0 a, Vn n x (mkPt s t) * Gn n x (mkPt s t)) (t - t) := by
            rw [sub_self]; exact hRne_deriv (mkPt s t)
          have hsh : HasDerivAt (fun u : ℝ => u - t) 1 t := (hasDerivAt_id t).sub_const t
          have hc := HasDerivAt.comp (h := fun u : ℝ => u - t) t h0 hsh
          convert hc using 1
          · funext u; dsimp only [Function.comp_apply]; rw [← hmk_add, add_sub_cancel]
          · ring
        have hΦ : HasDerivAt (fun u : ℝ => Φ (mkPt s u)) (fderiv ℝ Φ (mkPt s t) e2) t := by
          have hline : HasDerivAt (fun u : ℝ => mkPt s u) e2 t := by
            have h1 : HasDerivAt (fun u : ℝ => (u - t) • e2) e2 t := by
              simpa only [one_smul] using ((hasDerivAt_id' t).sub_const t).smul_const e2
            have h0 : HasDerivAt (fun u : ℝ => mkPt s t + (u - t) • e2) e2 t := h1.const_add (mkPt s t)
            convert h0 using 1
            funext u; rw [← hmk_add, add_sub_cancel]
          exact (hΦ_cd.differentiable one_ne_zero (mkPt s t)).hasFDerivAt.comp_hasDerivAt t hline
        have hRC : HasDerivAt (fun u : ℝ => ((Rne n (mkPt s u) : ℝ) : ℂ))
            ((((a * Rne n (mkPt s t))⁻¹ * ∫ x in Set.Ioc 0 a, Vn n x (mkPt s t) * Gn n x (mkPt s t) : ℝ) : ℂ)) t :=
          (Complex.ofRealCLM.hasFDerivAt (x := Rne n (mkPt s t))).comp_hasDerivAt t hR
        have hmul := hRC.mul hΦ
        convert hmul using 1
        dsimp only [F1']; ring
      have hF1'_zero (t : ℝ) (ht : K + 1 < |t|) : F1' t = 0 := by
        have hev : (fun u : ℝ => Φ (mkPt s u)) =ᶠ[𝓝 t] 0 := by
          have hgt : K < |t| - 1 := by linarith
          filter_upwards [Metric.ball_mem_nhds t zero_lt_one] with u hu
          rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hu
          have htu : K < |u| := by
            have := abs_sub_abs_le_abs_sub t u
            linarith
          exact hΦ_zero_far s u htu
        have hΦ0 : Φ (mkPt s t) = 0 := hev.eq_of_nhds
        have hdΦ0 : fderiv ℝ Φ (mkPt s t) e2 = 0 := by
          have hΦd : HasDerivAt (fun u : ℝ => Φ (mkPt s u)) (fderiv ℝ Φ (mkPt s t) e2) t := by
            have hline : HasDerivAt (fun u : ℝ => mkPt s u) e2 t := by
              have h1 : HasDerivAt (fun u : ℝ => (u - t) • e2) e2 t := by
                simpa only [one_smul] using ((hasDerivAt_id' t).sub_const t).smul_const e2
              have h0 : HasDerivAt (fun u : ℝ => mkPt s t + (u - t) • e2) e2 t := h1.const_add (mkPt s t)
              convert h0 using 1
              funext u; rw [← hmk_add, add_sub_cancel]
            exact (hΦ_cd.differentiable one_ne_zero (mkPt s t)).hasFDerivAt.comp_hasDerivAt t hline
          have h0 : HasDerivAt (fun u : ℝ => Φ (mkPt s u)) 0 t :=
            (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hev
          exact hΦd.unique h0
        simp [F1', hΦ0, hdΦ0]
      have hF1'_int : IntervalIntegrable F1' volume (-(K + 2)) (K + 2) := by
        -- F1' is bounded on [-(K+2), K+2] and measurable (a.e. derivative)
        have hmeas : AEStronglyMeasurable F1' (volume.restrict (Set.Ioc (-(K + 2)) (K + 2))) := by
          have hderiv_eq : F1' = deriv F1 := funext fun t => (hderiv_all t).deriv.symm
          rw [hderiv_eq]
          exact (measurable_deriv F1).aestronglyMeasurable
        -- Bound F1' on [-(K+2), K+2]
        let C1 := Real.sqrt (∫ z : Vec2, moll3 n z ^ 2)
        have hC1_nn : 0 ≤ C1 := Real.sqrt_nonneg _
        have hV_int : 0 ≤ ∫ x in Set.Ioc 0 a, ∫ q' : Vec2, V0 x q' ^ 2 :=
          integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
        have hG_int : 0 ≤ ∫ x in Set.Ioc 0 a, ∫ q' : Vec2, G0 x q' ^ 2 :=
          integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
        have hRne_ub (q : Vec2) : Rne n q ≤ Real.sqrt (a⁻¹ * C1 ^ 2 * (∫ x in Set.Ioc 0 a, ∫ q' : Vec2, V0 x q' ^ 2) + ε ^ 2) := by
          apply Real.sqrt_le_sqrt
          have hle : (∫ x in Set.Ioc 0 a, Vn n x q ^ 2) ≤
              C1 ^ 2 * (∫ x in Set.Ioc 0 a, ∫ q' : Vec2, V0 x q' ^ 2) := by
            rw [← integral_const_mul]
            refine integral_mono_ae ?_ (hV0_sq.integral_prod_left.const_mul (C1 ^ 2)) ?_
            · have hV_m : AEStronglyMeasurable (fun x => Vn n x q) μa := by
                have hjoint : AEStronglyMeasurable (fun r : ℝ × Vec2 => moll3 n (q - r.2) * V0 r.1 r.2) μ3 :=
                  (((wgBump3 n).continuous_normed.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.comp_snd).mul
                    hV0_mem.aestronglyMeasurable
                exact hjoint.integral_prod_right'
              refine Integrable.mono' (hV0_sq.integral_prod_left.const_mul (C1 ^ 2)) (hV_m.pow 2) ?_
              filter_upwards [hV0_slice_x] with x hx
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              have hsh : MemLp (fun q' : Vec2 => moll3 n (q - q')) 2 volume := by
                have hmp : MeasurePreserving (fun q' : Vec2 => q - q') volume volume := by
                  have h1 : (fun q' : Vec2 => q - q') = (fun z => q + z) ∘ (fun z => -z) := by
                    funext z; simp [sub_eq_add_neg]
                  rw [h1]
                  exact (measurePreserving_add_left volume q).comp (Measure.measurePreserving_neg volume)
                exact hmoll_mem.comp_measurePreserving hmp
              have hcs := (real_cauchy_schwarz3 hsh hx).2
              rw [integral_sub_left_eq_self (fun z => moll3 n z ^ 2) volume q] at hcs
              rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
              exact hcs
            · filter_upwards [hV0_slice_x] with x hx
              have hsh : MemLp (fun q' : Vec2 => moll3 n (q - q')) 2 volume := by
                have hmp : MeasurePreserving (fun q' : Vec2 => q - q') volume volume := by
                  have h1 : (fun q' : Vec2 => q - q') = (fun z => q + z) ∘ (fun z => -z) := by
                    funext z; simp [sub_eq_add_neg]
                  rw [h1]
                  exact (measurePreserving_add_left volume q).comp (Measure.measurePreserving_neg volume)
                exact hmoll_mem.comp_measurePreserving hmp
              have hcs := (real_cauchy_schwarz3 hsh hx).2
              rw [integral_sub_left_eq_self (fun z => moll3 n z ^ 2) volume q] at hcs
              rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
              exact hcs
          have h1 := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ha.le)
          linarith
        have hG_ub (q : Vec2) :
            |(a * Rne n q)⁻¹ * ∫ x in Set.Ioc 0 a, Vn n x q * Gn n x q| ≤
              a ^ (-(1 : ℝ) / 2) * C1 * Real.sqrt (∫ x in Set.Ioc 0 a, ∫ q' : Vec2, G0 x q' ^ 2) := by
          have hRne_pos : 0 < Rne n q := Real.sqrt_pos.mpr (by
            have : 0 ≤ a⁻¹ * ∫ x in Set.Ioc 0 a, Vn n x q ^ 2 :=
              mul_nonneg (inv_nonneg.mpr ha.le) (integral_nonneg fun _ => sq_nonneg _)
            nlinarith [sq_pos_of_pos hε])
          have hVm : MemLp (fun x => Vn n x q) 2 μa := by
            have hV_m : AEStronglyMeasurable (fun x => Vn n x q) μa := by
              have hjoint : AEStronglyMeasurable (fun r : ℝ × Vec2 => moll3 n (q - r.2) * V0 r.1 r.2) μ3 :=
                (((wgBump3 n).continuous_normed.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.comp_snd).mul
                  hV0_mem.aestronglyMeasurable
              exact hjoint.integral_prod_right'
            refine (memLp_two_iff_integrable_sq_norm hV_m).mpr ?_
            refine Integrable.mono' (hV0_sq.integral_prod_left.const_mul (C1 ^ 2)) (hV_m.norm.pow 2) ?_
            filter_upwards [hV0_slice_x] with x hx
            simp only [Real.norm_eq_abs, sq_abs, Real.norm_of_nonneg (sq_nonneg _)]
            have hsh : MemLp (fun q' : Vec2 => moll3 n (q - q')) 2 volume := by
              have hmp : MeasurePreserving (fun q' : Vec2 => q - q') volume volume := by
                have h1 : (fun q' : Vec2 => q - q') = (fun z => q + z) ∘ (fun z => -z) := by
                  funext z; simp [sub_eq_add_neg]
                rw [h1]
                exact (measurePreserving_add_left volume q).comp (Measure.measurePreserving_neg volume)
              exact hmoll_mem.comp_measurePreserving hmp
            have hcs := (real_cauchy_schwarz3 hsh hx).2
            rw [integral_sub_left_eq_self (fun z => moll3 n z ^ 2) volume q] at hcs
            rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
            exact hcs
          have hGm : MemLp (fun x => Gn n x q) 2 μa := by
            have hG_m : AEStronglyMeasurable (fun x => Gn n x q) μa := by
              have hjoint : AEStronglyMeasurable (fun r : ℝ × Vec2 => moll3 n (q - r.2) * G0 r.1 r.2) μ3 :=
                (((wgBump3 n).continuous_normed.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.comp_snd).mul
                  hG0_mem.aestronglyMeasurable
              exact hjoint.integral_prod_right'
            refine (memLp_two_iff_integrable_sq_norm hG_m).mpr ?_
            refine Integrable.mono' (hG0_sq.integral_prod_left.const_mul (C1 ^ 2)) (hG_m.norm.pow 2) ?_
            filter_upwards [hG0_slice_x] with x hx
            simp only [Real.norm_eq_abs, sq_abs, Real.norm_of_nonneg (sq_nonneg _)]
            have hsh : MemLp (fun q' : Vec2 => moll3 n (q - q')) 2 volume := by
              have hmp : MeasurePreserving (fun q' : Vec2 => q - q') volume volume := by
                have h1 : (fun q' : Vec2 => q - q') = (fun z => q + z) ∘ (fun z => -z) := by
                  funext z; simp [sub_eq_add_neg]
                rw [h1]
                exact (measurePreserving_add_left volume q).comp (Measure.measurePreserving_neg volume)
              exact hmoll_mem.comp_measurePreserving hmp
            have hcs := (real_cauchy_schwarz3 hsh hx).2
            rw [integral_sub_left_eq_self (fun z => moll3 n z ^ 2) volume q] at hcs
            rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
            exact hcs
          have hcs := (real_cauchy_schwarz3 hVm hGm).2
          have hVle : (∫ x in Set.Ioc 0 a, Vn n x q ^ 2) ≤ a * Rne n q ^ 2 := by
            have hsq := Real.sq_sqrt (show 0 ≤ a⁻¹ * (∫ x in Set.Ioc 0 a, Vn n x q ^ 2) + ε ^ 2 by
              have : 0 ≤ a⁻¹ * ∫ x in Set.Ioc 0 a, Vn n x q ^ 2 :=
                mul_nonneg (inv_nonneg.mpr ha.le) (integral_nonneg fun _ => sq_nonneg _)
              nlinarith [sq_nonneg ε])
            change Rne n q ^ 2 = a⁻¹ * (∫ x in Set.Ioc 0 a, Vn n x q ^ 2) + ε ^ 2 at hsq
            have hmul := congrArg (a * ·) hsq
            simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at hmul
            nlinarith [mul_nonneg ha.le (sq_nonneg ε)]
          have hGle : (∫ x in Set.Ioc 0 a, Gn n x q ^ 2) ≤
              C1 ^ 2 * (∫ x in Set.Ioc 0 a, ∫ q' : Vec2, G0 x q' ^ 2) := by
            rw [← integral_const_mul]
            refine integral_mono_ae
              (by simpa only [Real.norm_eq_abs, sq_abs] using
                (memLp_two_iff_integrable_sq_norm hGm.aestronglyMeasurable).mp hGm)
              (hG0_sq.integral_prod_left.const_mul (C1 ^ 2)) ?_
            filter_upwards [hG0_slice_x] with x hx
            have hsh : MemLp (fun q' : Vec2 => moll3 n (q - q')) 2 volume := by
              have hmp : MeasurePreserving (fun q' : Vec2 => q - q') volume volume := by
                have h1 : (fun q' : Vec2 => q - q') = (fun z => q + z) ∘ (fun z => -z) := by
                  funext z; simp [sub_eq_add_neg]
                rw [h1]
                exact (measurePreserving_add_left volume q).comp (Measure.measurePreserving_neg volume)
              exact hmoll_mem.comp_measurePreserving hmp
            have hcs' := (real_cauchy_schwarz3 hsh hx).2
            rw [integral_sub_left_eq_self (fun z => moll3 n z ^ 2) volume q] at hcs'
            rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
            exact hcs'
          have hprod_le : (∫ x in Set.Ioc 0 a, Vn n x q * Gn n x q) ^ 2 ≤
              (a * Rne n q ^ 2) * (C1 ^ 2 * ∫ x in Set.Ioc 0 a, ∫ q' : Vec2, G0 x q' ^ 2) :=
            hcs.trans (mul_le_mul hVle hGle (integral_nonneg fun _ => sq_nonneg _) (by positivity))
          have hrt := Real.sqrt_le_sqrt hprod_le
          rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity),
            Real.sqrt_mul ha.le, Real.sqrt_sq hRne_pos.le,
            Real.sqrt_mul (sq_nonneg C1), Real.sqrt_sq hC1_nn] at hrt
          rw [abs_mul, abs_of_pos (inv_pos.mpr (mul_pos ha hRne_pos))]
          have hstep := mul_le_mul_of_nonneg_left hrt (inv_nonneg.mpr (mul_pos ha hRne_pos).le)
          refine hstep.trans_eq ?_
          have ha_rpow : a ^ (-(1 : ℝ) / 2) = (Real.sqrt a)⁻¹ := by
            rw [neg_div, Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow]
          rw [ha_rpow]
          have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
          have hsne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
          field_simp [hRne_pos.ne', ha.ne', hsne]
          rw [hsqa]
        obtain ⟨M1, hM1⟩ := hΦ_supp.isCompact.exists_bound_of_continuousOn hΦ_cd.continuous.continuousOn
        obtain ⟨M2, hM2⟩ := hΦ_supp.isCompact.exists_bound_of_continuousOn
          (((contDiff_one_iff_fderiv.mp hΦ_cd).2).clm_apply continuous_const).continuousOn
        have hM1b (q : Vec2) : ‖Φ q‖ ≤ max M1 0 := by
          by_cases hm : q ∈ tsupport Φ
          · exact (hM1 q hm).trans (le_max_left _ _)
          · have : Φ q = 0 := by by_contra hne; exact hm (subset_tsupport Φ hne)
            rw [this, norm_zero]; exact le_max_right _ _
        have hM2b (q : Vec2) : ‖fderiv ℝ Φ q e2‖ ≤ max M2 0 := by
          by_cases hm : q ∈ tsupport Φ
          · exact (hM2 q hm).trans (le_max_left _ _)
          · have hopen : IsOpen (tsupport Φ)ᶜ := (isClosed_tsupport Φ).isOpen_compl
            have hev : Φ =ᶠ[𝓝 q] 0 := by
              filter_upwards [hopen.mem_nhds hm] with y hy
              by_contra hne; exact hy (subset_tsupport Φ hne)
            rw [hev.fderiv_eq]; simp
        let Mtot : ℝ := Real.sqrt (a⁻¹ * C1 ^ 2 * (∫ x in Set.Ioc 0 a, ∫ q' : Vec2, V0 x q' ^ 2) + ε ^ 2) * max M2 0 +
          a ^ (-(1 : ℝ) / 2) * C1 * Real.sqrt (∫ x in Set.Ioc 0 a, ∫ q' : Vec2, G0 x q' ^ 2) * max M1 0
        haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (-(K + 2)) (K + 2))) := by
          constructor; simp [Real.volume_Ioc]
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
        refine Integrable.of_bound hmeas Mtot (Filter.Eventually.of_forall fun t => ?_)
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact mul_le_mul (hRne_ub _) (hM2b _) (norm_nonneg _) (Real.sqrt_nonneg _)
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (hG_ub _) (hM1b _) (norm_nonneg _) (by positivity)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv_all t) hF1'_int
      have hbd1 : F1 (K + 2) = 0 := by
        dsimp only [F1]
        rw [hΦ_zero_far s (K + 2) (by rw [abs_of_pos (by linarith)]; linarith), mul_zero]
      have hbd2 : F1 (-(K + 2)) = 0 := by
        dsimp only [F1]
        rw [hΦ_zero_far s (-(K + 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith), mul_zero]
      rw [hbd1, hbd2, sub_self] at hftc
      have heq_real : (∫ t : ℝ, F1' t) = ∫ t in (-(K + 2))..(K + 2), F1' t := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
        apply hF1'_zero t
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [heq_real, hftc]
    -- Integrate h1d over s : ℝ and pull back to Vec2 via hmk_mp
    let C1 := Real.sqrt (∫ z : Vec2, moll3 n z ^ 2)
    have hC1_nn : 0 ≤ C1 := Real.sqrt_nonneg _
    have hV_joint : AEStronglyMeasurable (fun p : ℝ × Vec2 => Vn n p.1 p.2) μ3 := by
      have h1 : AEStronglyMeasurable (fun p : (ℝ × Vec2) × Vec2 => moll3 n p.2 * V0 p.1.1 (p.1.2 - p.2))
          (μ3.prod volume) :=
        ((wgBump3 n).continuous_normed.aestronglyMeasurable.comp_snd).mul
          ((hV0_mem.aestronglyMeasurable.comp_fst).comp_measurePreserving (wg_shift_mp3 μa))
      refine h1.integral_prod_right'.congr (Filter.Eventually.of_forall fun p => ?_)
      exact (mollify2_eq_sub3 n (V0 p.1) p.2).symm
    have hG_joint : AEStronglyMeasurable (fun p : ℝ × Vec2 => Gn n p.1 p.2) μ3 := by
      have h1 : AEStronglyMeasurable (fun p : (ℝ × Vec2) × Vec2 => moll3 n p.2 * G0 p.1.1 (p.1.2 - p.2))
          (μ3.prod volume) :=
        ((wgBump3 n).continuous_normed.aestronglyMeasurable.comp_snd).mul
          ((hG0_mem.aestronglyMeasurable.comp_fst).comp_measurePreserving (wg_shift_mp3 μa))
      refine h1.integral_prod_right'.congr (Filter.Eventually.of_forall fun p => ?_)
      exact (mollify2_eq_sub3 n (G0 p.1) p.2).symm
    have hRne_meas : AEStronglyMeasurable (Rne n) volume := by
      have hsq_m : AEStronglyMeasurable (fun q : Vec2 => ∫ x in Set.Ioc 0 a, Vn n x q ^ 2) volume :=
        aestronglyMeasurable_integral_prod_left3 (hV_joint.pow 2)
      exact Real.continuous_sqrt.comp_aestronglyMeasurable
        ((hsq_m.const_mul a⁻¹).add aestronglyMeasurable_const)
    have hVG_meas : AEStronglyMeasurable (fun q : Vec2 => ∫ x in Set.Ioc 0 a, Vn n x q * Gn n x q) volume :=
      aestronglyMeasurable_integral_prod_left3 (hV_joint.mul hG_joint)
    have hRne_ub (q : Vec2) :
        Rne n q ≤ Real.sqrt (a⁻¹ * C1 ^ 2 * (∫ x in Set.Ioc 0 a, ∫ q' : Vec2, V0 x q' ^ 2) + ε ^ 2) := by
      apply Real.sqrt_le_sqrt
      have hle : (∫ x in Set.Ioc 0 a, Vn n x q ^ 2) ≤
          C1 ^ 2 * (∫ x in Set.Ioc 0 a, ∫ q' : Vec2, V0 x q' ^ 2) := by
        rw [← integral_const_mul]
        have hV_m : AEStronglyMeasurable (fun x => Vn n x q) μa := by
          have hjoint : AEStronglyMeasurable (fun r : ℝ × Vec2 => moll3 n (q - r.2) * V0 r.1 r.2) μ3 :=
            (((wgBump3 n).continuous_normed.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.comp_snd).mul
              hV0_mem.aestronglyMeasurable
          exact hjoint.integral_prod_right'
        have hpt_le : ∀ᵐ x ∂μa, Vn n x q ^ 2 ≤ C1 ^ 2 * ∫ q' : Vec2, V0 x q' ^ 2 := by
          filter_upwards [hV0_slice_x] with x hx
          have hsh : MemLp (fun q' : Vec2 => moll3 n (q - q')) 2 volume := by
            have hmp : MeasurePreserving (fun q' : Vec2 => q - q') volume volume := by
              have h1 : (fun q' : Vec2 => q - q') = (fun z => q + z) ∘ (fun z => -z) := by
                funext z; simp [sub_eq_add_neg]
              rw [h1]
              exact (measurePreserving_add_left volume q).comp (Measure.measurePreserving_neg volume)
            exact hmoll_mem.comp_measurePreserving hmp
          have hcs := (real_cauchy_schwarz3 hsh hx).2
          rw [integral_sub_left_eq_self (fun z => moll3 n z ^ 2) volume q] at hcs
          rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
          exact hcs
        refine integral_mono_ae (Integrable.mono' (hV0_sq.integral_prod_left.const_mul (C1 ^ 2)) (hV_m.pow 2) ?_)
          (hV0_sq.integral_prod_left.const_mul (C1 ^ 2)) hpt_le
        filter_upwards [hpt_le] with x hx
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hx
      have h1 := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ha.le)
      linarith
    have hG_ub (q : Vec2) :
        |(a * Rne n q)⁻¹ * ∫ x in Set.Ioc 0 a, Vn n x q * Gn n x q| ≤
          (Real.sqrt a)⁻¹ * C1 * Real.sqrt (∫ x in Set.Ioc 0 a, ∫ q' : Vec2, G0 x q' ^ 2) := by
      have hRne_pos : 0 < Rne n q := Real.sqrt_pos.mpr (by
        have : 0 ≤ a⁻¹ * ∫ x in Set.Ioc 0 a, Vn n x q ^ 2 :=
          mul_nonneg (inv_nonneg.mpr ha.le) (integral_nonneg fun _ => sq_nonneg _)
        nlinarith [sq_pos_of_pos hε])
      have hsh : MemLp (fun q' : Vec2 => moll3 n (q - q')) 2 volume := by
        have hmp : MeasurePreserving (fun q' : Vec2 => q - q') volume volume := by
          have h1 : (fun q' : Vec2 => q - q') = (fun z => q + z) ∘ (fun z => -z) := by
            funext z; simp [sub_eq_add_neg]
          rw [h1]
          exact (measurePreserving_add_left volume q).comp (Measure.measurePreserving_neg volume)
        exact hmoll_mem.comp_measurePreserving hmp
      have hVm : MemLp (fun x => Vn n x q) 2 μa := by
        have hV_m : AEStronglyMeasurable (fun x => Vn n x q) μa := by
          have hjoint : AEStronglyMeasurable (fun r : ℝ × Vec2 => moll3 n (q - r.2) * V0 r.1 r.2) μ3 :=
            (((wgBump3 n).continuous_normed.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.comp_snd).mul
              hV0_mem.aestronglyMeasurable
          exact hjoint.integral_prod_right'
        refine (memLp_two_iff_integrable_sq_norm hV_m).mpr ?_
        refine Integrable.mono' (hV0_sq.integral_prod_left.const_mul (C1 ^ 2)) (hV_m.norm.pow 2) ?_
        filter_upwards [hV0_slice_x] with x hx
        simp only [Real.norm_eq_abs, sq_abs, Real.norm_of_nonneg (sq_nonneg _)]
        have hcs := (real_cauchy_schwarz3 hsh hx).2
        rw [integral_sub_left_eq_self (fun z => moll3 n z ^ 2) volume q] at hcs
        rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
        exact hcs
      have hGm : MemLp (fun x => Gn n x q) 2 μa := by
        have hG_m : AEStronglyMeasurable (fun x => Gn n x q) μa := by
          have hjoint : AEStronglyMeasurable (fun r : ℝ × Vec2 => moll3 n (q - r.2) * G0 r.1 r.2) μ3 :=
            (((wgBump3 n).continuous_normed.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.comp_snd).mul
              hG0_mem.aestronglyMeasurable
          exact hjoint.integral_prod_right'
        refine (memLp_two_iff_integrable_sq_norm hG_m).mpr ?_
        refine Integrable.mono' (hG0_sq.integral_prod_left.const_mul (C1 ^ 2)) (hG_m.norm.pow 2) ?_
        filter_upwards [hG0_slice_x] with x hx
        simp only [Real.norm_eq_abs, sq_abs, Real.norm_of_nonneg (sq_nonneg _)]
        have hcs := (real_cauchy_schwarz3 hsh hx).2
        rw [integral_sub_left_eq_self (fun z => moll3 n z ^ 2) volume q] at hcs
        rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
        exact hcs
      have hcs := (real_cauchy_schwarz3 hVm hGm).2
      have hVle : (∫ x in Set.Ioc 0 a, Vn n x q ^ 2) ≤ a * Rne n q ^ 2 := by
        have hsq := Real.sq_sqrt (show 0 ≤ a⁻¹ * (∫ x in Set.Ioc 0 a, Vn n x q ^ 2) + ε ^ 2 by
          have : 0 ≤ a⁻¹ * ∫ x in Set.Ioc 0 a, Vn n x q ^ 2 :=
            mul_nonneg (inv_nonneg.mpr ha.le) (integral_nonneg fun _ => sq_nonneg _)
          nlinarith [sq_nonneg ε])
        change Rne n q ^ 2 = a⁻¹ * (∫ x in Set.Ioc 0 a, Vn n x q ^ 2) + ε ^ 2 at hsq
        have hmul := congrArg (a * ·) hsq
        simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at hmul
        nlinarith [mul_nonneg ha.le (sq_nonneg ε)]
      have hGle : (∫ x in Set.Ioc 0 a, Gn n x q ^ 2) ≤
          C1 ^ 2 * (∫ x in Set.Ioc 0 a, ∫ q' : Vec2, G0 x q' ^ 2) := by
        rw [← integral_const_mul]
        refine integral_mono_ae
          (by simpa only [Real.norm_eq_abs, sq_abs] using
            (memLp_two_iff_integrable_sq_norm hGm.aestronglyMeasurable).mp hGm)
          (hG0_sq.integral_prod_left.const_mul (C1 ^ 2)) ?_
        filter_upwards [hG0_slice_x] with x hx
        have hcs' := (real_cauchy_schwarz3 hsh hx).2
        rw [integral_sub_left_eq_self (fun z => moll3 n z ^ 2) volume q] at hcs'
        rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
        exact hcs'
      have hprod_le : (∫ x in Set.Ioc 0 a, Vn n x q * Gn n x q) ^ 2 ≤
          (a * Rne n q ^ 2) * (C1 ^ 2 * ∫ x in Set.Ioc 0 a, ∫ q' : Vec2, G0 x q' ^ 2) :=
        hcs.trans (mul_le_mul hVle hGle (integral_nonneg fun _ => sq_nonneg _) (by positivity))
      have hrt := Real.sqrt_le_sqrt hprod_le
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity),
        Real.sqrt_mul ha.le, Real.sqrt_sq hRne_pos.le,
        Real.sqrt_mul (sq_nonneg C1), Real.sqrt_sq hC1_nn] at hrt
      rw [abs_mul, abs_of_pos (inv_pos.mpr (mul_pos ha hRne_pos))]
      have hstep := mul_le_mul_of_nonneg_left hrt (inv_nonneg.mpr (mul_pos ha hRne_pos).le)
      refine hstep.trans_eq ?_
      have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
      have hsne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
      field_simp [hRne_pos.ne', ha.ne', hsne]
      rw [hsqa]
    have hL_int : Integrable (fun q : Vec2 => ((Rne n q : ℝ) : ℂ) * fderiv ℝ Φ q e2) volume := by
      have hdΦ_int : Integrable (fun q : Vec2 => ‖fderiv ℝ Φ q e2‖) volume := by
        have hcd : Continuous (fun q : Vec2 => ‖fderiv ℝ Φ q e2‖) :=
          (((contDiff_one_iff_fderiv.mp hΦ_cd).2).clm_apply (continuous_const (y := e2))).norm
        refine hcd.integrable_of_hasCompactSupport ?_
        refine HasCompactSupport.of_support_subset_isCompact hΦ_supp.isCompact fun q hq => ?_
        by_contra hnot
        have hopen : IsOpen (tsupport Φ)ᶜ := (isClosed_tsupport Φ).isOpen_compl
        have hev : Φ =ᶠ[𝓝 q] 0 := by
          filter_upwards [hopen.mem_nhds hnot] with y hy
          by_contra hne; exact hy (subset_tsupport Φ hne)
        exact hq (by simp [hev.fderiv_eq])
      refine Integrable.mono'
        (hdΦ_int.const_mul (Real.sqrt (a⁻¹ * C1 ^ 2 * (∫ x in Set.Ioc 0 a, ∫ q' : Vec2, V0 x q' ^ 2) + ε ^ 2)))
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable hRne_meas).mul
          (((contDiff_one_iff_fderiv.mp hΦ_cd).2).clm_apply continuous_const).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun q => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hRne_ub q) (norm_nonneg _)
    have hR_int : Integrable (fun q : Vec2 =>
        (((a * Rne n q)⁻¹ * (∫ x in Set.Ioc 0 a, Vn n x q * Gn n x q) : ℝ) : ℂ) * Φ q) volume := by
      have hΦ_int : Integrable (fun q : Vec2 => ‖Φ q‖) volume :=
        hΦ_cd.continuous.norm.integrable_of_hasCompactSupport (hΦ_supp.norm)
      refine Integrable.mono'
        (hΦ_int.const_mul ((Real.sqrt a)⁻¹ * C1 * Real.sqrt (∫ x in Set.Ioc 0 a, ∫ q' : Vec2, G0 x q' ^ 2)))
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable
          ((aestronglyMeasurable_inv_real3 (hRne_meas.const_mul a)).mul hVG_meas)).mul hΦ_cd.continuous.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun q => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hG_ub q) (norm_nonneg _)
    have hsum_zero : (∫ q : Vec2,
        ((Rne n q : ℝ) : ℂ) * fderiv ℝ Φ q e2 +
        (((a * Rne n q)⁻¹ * (∫ x in Set.Ioc 0 a, Vn n x q * Gn n x q) : ℝ) : ℂ) * Φ q) = 0 := by
      have hsum_int : Integrable (fun q : Vec2 =>
          ((Rne n q : ℝ) : ℂ) * fderiv ℝ Φ q e2 +
          (((a * Rne n q)⁻¹ * (∫ x in Set.Ioc 0 a, Vn n x q * Gn n x q) : ℝ) : ℂ) * Φ q) volume :=
        hL_int.add hR_int
      have hcomp := int_comp_mp3 hmk_mp hsum_int
      rw [← hmk_mp.map_eq, integral_map hmk_mp.measurable.aemeasurable
        (by rw [hmk_mp.map_eq]; exact hsum_int.aestronglyMeasurable)]
      change (∫ p : ℝ × ℝ, (((fun q : Vec2 =>
          ((Rne n q : ℝ) : ℂ) * fderiv ℝ Φ q e2 +
          (((a * Rne n q)⁻¹ * (∫ x in Set.Ioc 0 a, Vn n x q * Gn n x q) : ℝ) : ℂ) * Φ q) ∘
          fun p : ℝ × ℝ => mkPt p.1 p.2) p) ∂planeMeasure3) = 0
      rw [integral_prod _ hcomp]
      simp_rw [Function.comp_apply, h1d]
      exact integral_zero _ _
    rw [integral_add hL_int hR_int] at hsum_zero
    exact eq_neg_of_add_eq_zero_left hsum_zero

private lemma wg_ibp_eps3 {a : ℝ} {V : ℝ → ℝ → ℝ}
    (v : WaveguideState3D a V) (hv_real : ∀ r : Vec3, v.psi r = ((‖v.psi r‖ : ℝ) : ℂ))
    (j : Fin 3) (hj : j = 1 ∨ j = 2)
    (Φ : Vec2 → ℂ) (hΦ_cd : ContDiff ℝ 1 Φ) (hΦ_supp : HasCompactSupport Φ)
    {ε : ℝ} (hε : 0 < ε) :
    let j2 : Fin 2 := if j = 1 then 0 else 1
    let e2 : Vec2 := EuclideanSpace.single j2 1
    let V0 : ℝ → Vec2 → ℝ := fun x q => ‖v.psi (xyz3 (x, q 0, q 1))‖
    let G0 : ℝ → Vec2 → ℝ := fun x q => (v.grad (xyz3 (x, q 0, q 1)) j).re
    let Re : Vec2 → ℝ := fun q => Real.sqrt (a⁻¹ * (∫ x in Set.Ioc 0 a, V0 x q ^ 2) + ε ^ 2)
    (∫ q : Vec2, ((Re q : ℝ) : ℂ) * fderiv ℝ Φ q e2) =
      -(∫ q : Vec2, (((a * Re q)⁻¹ * (∫ x in Set.Ioc 0 a, V0 x q * G0 x q) : ℝ) : ℂ) * Φ q) := by
  intro j2 e2 V0 G0 Re
  have ha : 0 < a := v.hLx
  let μa : Measure ℝ := volume.restrict (Set.Ioc 0 a)
  let μ3 : Measure (ℝ × Vec2) := μa.prod volume
  have hmp3 : MeasurePreserving (fun p : ℝ × Vec2 => xyz3 (p.1, p.2 0, p.2 1))
      μ3 (volume.restrict (waveguideDomain a)) := by
    have h1 : MeasurePreserving xyz3 (μa.prod planeMeasure3) (volume.restrict (waveguideDomain a)) := by
      simpa only [Set.mem_univ, and_true, Measure.restrict_univ, waveguideDomain, planeMeasure3, μa] using
        xyz_measure3 a Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
    have h2 : MeasurePreserving (fun p : ℝ × Vec2 => (p.1, toVec2Equiv3.symm p.2))
        μ3 (μa.prod planeMeasure3) :=
      (MeasurePreserving.id μa).prod toVec2Equiv_mp3.symm
    have hcomp := h1.comp h2
    have hfun : (xyz3 ∘ fun p : ℝ × Vec2 => (p.1, toVec2Equiv3.symm p.2)) =
        fun p : ℝ × Vec2 => xyz3 (p.1, p.2 0, p.2 1) := by
      funext p; simp [Function.comp_apply, toVec2Equiv3_symm_apply]
    exact hfun ▸ hcomp
  have hV0_mem : MemLp (fun p : ℝ × Vec2 => V0 p.1 p.2) 2 μ3 :=
    (v.memLp_psi.norm).comp_measurePreserving hmp3
  have hG0_mem : MemLp (fun p : ℝ × Vec2 => G0 p.1 p.2) 2 μ3 :=
    (Complex.reCLM.comp_memLp' (v.memLp_grad j)).comp_measurePreserving hmp3
  have hV0_sq : Integrable (fun p : ℝ × Vec2 => V0 p.1 p.2 ^ 2) μ3 := by
    have := (memLp_two_iff_integrable_sq_norm hV0_mem.aestronglyMeasurable).mp hV0_mem
    simpa only [Real.norm_eq_abs, sq_abs] using this
  have hG0_sq : Integrable (fun p : ℝ × Vec2 => G0 p.1 p.2 ^ 2) μ3 := by
    have := (memLp_two_iff_integrable_sq_norm hG0_mem.aestronglyMeasurable).mp hG0_mem
    simpa only [Real.norm_eq_abs, sq_abs] using this
  have hV0_slice_x : ∀ᵐ x ∂μa, MemLp (V0 x) 2 volume := ae_slice_memLp_left3 hV0_mem
  have hG0_slice_x : ∀ᵐ x ∂μa, MemLp (G0 x) 2 volume := ae_slice_memLp_left3 hG0_mem
  have hV0_slice_q : ∀ᵐ q : Vec2 ∂volume, MemLp (fun x => V0 x q) 2 μa := ae_slice_memLp_right3 hV0_mem
  have hG0_slice_q : ∀ᵐ q : Vec2 ∂volume, MemLp (fun x => G0 x q) 2 μa := ae_slice_memLp_right3 hG0_mem
  let Vn (n : ℕ) (x : ℝ) (q : Vec2) : ℝ := mollify23 n (V0 x) q
  let Gn (n : ℕ) (x : ℝ) (q : Vec2) : ℝ := mollify23 n (G0 x) q
  let Rne (n : ℕ) (q : Vec2) : ℝ := Real.sqrt (a⁻¹ * (∫ x in Set.Ioc 0 a, Vn n x q ^ 2) + ε ^ 2)
  have hibp_n (n : ℕ) :
      (∫ q : Vec2, ((Rne n q : ℝ) : ℂ) * fderiv ℝ Φ q e2) =
        -(∫ q : Vec2, (((a * Rne n q)⁻¹ * (∫ x in Set.Ioc 0 a, Vn n x q * Gn n x q) : ℝ) : ℂ) * Φ q) :=
    wg_ibp_moll3 v hv_real j hj Φ hΦ_cd hΦ_supp hε n
  -- Step 2: Pass n → ∞ at fixed ε > 0 using mollify3_L2_tendsto3
  have hV_lim : Tendsto (fun n : ℕ =>
      ∫ x in Set.Ioc 0 a, ∫ q : Vec2, (Vn n x q - V0 x q) ^ 2) atTop (nhds 0) :=
    mollify3_L2_tendsto3 ha hV0_mem
  have hG_lim : Tendsto (fun n : ℕ =>
      ∫ x in Set.Ioc 0 a, ∫ q : Vec2, (Gn n x q - G0 x q) ^ 2) atTop (nhds 0) :=
    mollify3_L2_tendsto3 ha hG0_mem
  have hRe_pos (q : Vec2) : ε ≤ Re q := by
    have h1 : ε ^ 2 ≤ a⁻¹ * (∫ x in Set.Ioc 0 a, V0 x q ^ 2) + ε ^ 2 :=
      le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr ha.le) (integral_nonneg fun _ => sq_nonneg _))
    have hrt := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq hε.le] at hrt
  have hRne_pos_ge (n : ℕ) (q : Vec2) : ε ≤ Rne n q := by
    have h1 : ε ^ 2 ≤ a⁻¹ * (∫ x in Set.Ioc 0 a, Vn n x q ^ 2) + ε ^ 2 :=
      le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr ha.le) (integral_nonneg fun _ => sq_nonneg _))
    have hrt := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq hε.le] at hrt
  have hR_diff_sq (n : ℕ) (q : Vec2)
      (hVn_m : MemLp (fun x => Vn n x q) 2 μa) (hV0_m : MemLp (fun x => V0 x q) 2 μa) :
      (Rne n q - Re q) ^ 2 ≤ a⁻¹ * ∫ x in Set.Ioc 0 a, (Vn n x q - V0 x q) ^ 2 := by
    have hcs := (real_cauchy_schwarz3 hVn_m hV0_m).2
    have h1 : 0 ≤ a⁻¹ * ∫ x in Set.Ioc 0 a, Vn n x q ^ 2 :=
      mul_nonneg (inv_nonneg.mpr ha.le) (integral_nonneg fun _ => sq_nonneg _)
    have h2 : 0 ≤ a⁻¹ * ∫ x in Set.Ioc 0 a, V0 x q ^ 2 :=
      mul_nonneg (inv_nonneg.mpr ha.le) (integral_nonneg fun _ => sq_nonneg _)
    have hprod_ge : ((a⁻¹ * ∫ x in Set.Ioc 0 a, Vn n x q * V0 x q) + ε ^ 2) ^ 2 ≤
        (a⁻¹ * (∫ x in Set.Ioc 0 a, Vn n x q ^ 2) + ε ^ 2) *
          (a⁻¹ * (∫ x in Set.Ioc 0 a, V0 x q ^ 2) + ε ^ 2) := by
      have hcs' : (a⁻¹ * ∫ x in Set.Ioc 0 a, Vn n x q * V0 x q) ^ 2 ≤
          (a⁻¹ * ∫ x in Set.Ioc 0 a, Vn n x q ^ 2) * (a⁻¹ * ∫ x in Set.Ioc 0 a, V0 x q ^ 2) := by
        rw [mul_pow]
        have := mul_le_mul_of_nonneg_left hcs (sq_nonneg a⁻¹)
        linarith
      have h2ab : 2 * (a⁻¹ * ∫ x in Set.Ioc 0 a, Vn n x q * V0 x q) * ε ^ 2 ≤
          (a⁻¹ * (∫ x in Set.Ioc 0 a, Vn n x q ^ 2) + a⁻¹ * (∫ x in Set.Ioc 0 a, V0 x q ^ 2)) * ε ^ 2 := by
        have hab : 2 * (∫ x in Set.Ioc 0 a, Vn n x q * V0 x q) ≤
            (∫ x in Set.Ioc 0 a, Vn n x q ^ 2) + (∫ x in Set.Ioc 0 a, V0 x q ^ 2) := by
          have hnn : 0 ≤ ∫ x in Set.Ioc 0 a, (Vn n x q - V0 x q) ^ 2 :=
            integral_nonneg fun _ => sq_nonneg _
          have hsub : (fun x => (Vn n x q - V0 x q) ^ 2) =
              fun x => (Vn n x q ^ 2 - 2 * (Vn n x q * V0 x q)) + V0 x q ^ 2 := by funext x; ring
          have hVni : Integrable (fun x => Vn n x q ^ 2) μa := by
            simpa only [Real.norm_eq_abs, sq_abs] using
              (memLp_two_iff_integrable_sq_norm hVn_m.aestronglyMeasurable).mp hVn_m
          have hV0i : Integrable (fun x => V0 x q ^ 2) μa := by
            simpa only [Real.norm_eq_abs, sq_abs] using
              (memLp_two_iff_integrable_sq_norm hV0_m.aestronglyMeasurable).mp hV0_m
          have hcross := (real_cauchy_schwarz3 hVn_m hV0_m).1
          have h12 : Integrable (fun x => Vn n x q ^ 2 - 2 * (Vn n x q * V0 x q)) μa :=
            hVni.sub (hcross.const_mul 2)
          rw [hsub, integral_add h12 hV0i, integral_sub hVni (hcross.const_mul 2),
            integral_const_mul] at hnn
          linarith
        have hmul := mul_le_mul_of_nonneg_left hab (inv_nonneg.mpr ha.le)
        nlinarith [sq_nonneg ε]
      nlinarith
    have hprod_rt : (a⁻¹ * ∫ x in Set.Ioc 0 a, Vn n x q * V0 x q) + ε ^ 2 ≤ Rne n q * Re q := by
      have hrt := Real.sqrt_le_sqrt hprod_ge
      rw [Real.sqrt_mul (by nlinarith [sq_nonneg ε])] at hrt
      exact (le_abs_self _).trans (by rwa [Real.sqrt_sq_eq_abs] at hrt)
    have hsq1 : Rne n q ^ 2 = a⁻¹ * (∫ x in Set.Ioc 0 a, Vn n x q ^ 2) + ε ^ 2 :=
      Real.sq_sqrt (by nlinarith [sq_nonneg ε])
    have hsq2 : Re q ^ 2 = a⁻¹ * (∫ x in Set.Ioc 0 a, V0 x q ^ 2) + ε ^ 2 :=
      Real.sq_sqrt (by nlinarith [sq_nonneg ε])
    have hVni : Integrable (fun x => Vn n x q ^ 2) μa := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        (memLp_two_iff_integrable_sq_norm hVn_m.aestronglyMeasurable).mp hVn_m
    have hV0i : Integrable (fun x => V0 x q ^ 2) μa := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        (memLp_two_iff_integrable_sq_norm hV0_m.aestronglyMeasurable).mp hV0_m
    have hcross := (real_cauchy_schwarz3 hVn_m hV0_m).1
    have h12 : Integrable (fun x => Vn n x q ^ 2 - 2 * (Vn n x q * V0 x q)) μa :=
      hVni.sub (hcross.const_mul 2)
    have hexp : (∫ x in Set.Ioc 0 a, (Vn n x q - V0 x q) ^ 2) =
        (∫ x in Set.Ioc 0 a, Vn n x q ^ 2) - 2 * (∫ x in Set.Ioc 0 a, Vn n x q * V0 x q) +
          (∫ x in Set.Ioc 0 a, V0 x q ^ 2) := by
      have hsub : (fun x => (Vn n x q - V0 x q) ^ 2) =
          fun x => (Vn n x q ^ 2 - 2 * (Vn n x q * V0 x q)) + V0 x q ^ 2 := by funext x; ring
      rw [hsub, integral_add h12 hV0i, integral_sub hVni (hcross.const_mul 2), integral_const_mul]
    rw [hexp]
    nlinarith [hsq1, hsq2, hprod_rt]
  -- Now prove both LHS_n → LHS and RHS_n → RHS
  have hLHS_tendsto : Tendsto (fun n : ℕ => ∫ q : Vec2, ((Rne n q : ℝ) : ℂ) * fderiv ℝ Φ q e2)
      atTop (nhds (∫ q : Vec2, ((Re q : ℝ) : ℂ) * fderiv ℝ Φ q e2)) := by
    have hdΦ_mem : MemLp (fun q : Vec2 => ‖fderiv ℝ Φ q e2‖) 2 volume := by
      have hcd : Continuous (fun q : Vec2 => ‖fderiv ℝ Φ q e2‖) :=
        (((contDiff_one_iff_fderiv.mp hΦ_cd).2).clm_apply (continuous_const (y := e2))).norm
      have hsupp : HasCompactSupport (fun q : Vec2 => ‖fderiv ℝ Φ q e2‖) := by
        refine HasCompactSupport.of_support_subset_isCompact hΦ_supp.isCompact fun q hq => ?_
        by_contra hnot
        have hopen : IsOpen (tsupport Φ)ᶜ := (isClosed_tsupport Φ).isOpen_compl
        have hev : Φ =ᶠ[𝓝 q] 0 := by
          filter_upwards [hopen.mem_nhds hnot] with y hy
          by_contra hne; exact hy (subset_tsupport Φ hne)
        exact hq (by simp [hev.fderiv_eq])
      have h2 : Integrable (fun q : Vec2 => ‖fderiv ℝ Φ q e2‖ ^ 2) volume :=
        (hcd.pow 2).integrable_of_hasCompactSupport
          (show HasCompactSupport ((fun x : ℝ => x ^ 2) ∘ fun q : Vec2 => ‖fderiv ℝ Φ q e2‖) from
            hsupp.comp_left (by norm_num))
      exact (memLp_two_iff_integrable_sq_norm hcd.aestronglyMeasurable).mpr
        (by simpa only [Real.norm_eq_abs, sq_abs] using h2)
    have hD_int : Integrable (fun q : Vec2 => ‖fderiv ℝ Φ q e2‖ ^ 2) volume := by
      have := (memLp_two_iff_integrable_sq_norm hdΦ_mem.aestronglyMeasurable).mp hdΦ_mem
      simpa only [Real.norm_eq_abs, sq_abs] using this
    -- Use squeeze_zero_norm on difference!
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (show Tendsto (fun n : ℕ =>
        Real.sqrt (a⁻¹ * (∫ x in Set.Ioc 0 a, ∫ q : Vec2, (Vn n x q - V0 x q) ^ 2)) *
          Real.sqrt (∫ q : Vec2, ‖fderiv ℝ Φ q e2‖ ^ 2)) atTop (nhds 0) by
        have h1 := ((hV_lim.const_mul a⁻¹).sqrt).mul_const (Real.sqrt (∫ q : Vec2, ‖fderiv ℝ Φ q e2‖ ^ 2))
        simpa using h1)
    -- Bound ‖∫ (Rne n - Re) * ∂Φ‖ ≤ √(a⁻¹ ∫∫ (Vn - V0)²) * √(∫ ‖∂Φ‖²)
    have hVn_mem3 : MemLp (fun p : ℝ × Vec2 => Vn n p.1 p.2) 2 μ3 := by
      have hVn_joint : AEStronglyMeasurable (fun p : ℝ × Vec2 => Vn n p.1 p.2) μ3 := by
        have h1 : AEStronglyMeasurable (fun p : (ℝ × Vec2) × Vec2 => moll3 n p.2 * V0 p.1.1 (p.1.2 - p.2))
            (μ3.prod volume) :=
          ((wgBump3 n).continuous_normed.aestronglyMeasurable.comp_snd).mul
            ((hV0_mem.aestronglyMeasurable.comp_fst).comp_measurePreserving (wg_shift_mp3 μa))
        refine h1.integral_prod_right'.congr (Filter.Eventually.of_forall fun p => ?_)
        exact (mollify2_eq_sub3 n (V0 p.1) p.2).symm
      apply (memLp_two_iff_integrable_sq_norm hVn_joint).mpr
      have hsq : Integrable (fun p : ℝ × Vec2 => Vn n p.1 p.2 ^ 2) μ3 := by
        rw [integrable_prod_iff (show AEStronglyMeasurable (fun p : ℝ × Vec2 => Vn n p.1 p.2 ^ 2) μ3 from hVn_joint.pow 2)]
        refine ⟨?_, ?_⟩
        · filter_upwards [hV0_slice_x] with x hx
          exact (mollify2_L2_bound3 n hx).1
        · refine Integrable.mono' hV0_sq.integral_prod_left ((hVn_joint.pow 2).norm.integral_prod_right') ?_
          filter_upwards [hV0_slice_x] with x hx
          rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
          have hb := (mollify2_L2_bound3 n hx).2
          simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hb
      simpa only [Real.norm_eq_abs, sq_abs] using hsq
    have hVdiff_mem3 : MemLp (fun p : ℝ × Vec2 => Vn n p.1 p.2 - V0 p.1 p.2) 2 μ3 :=
      hVn_mem3.sub hV0_mem
    have hVdiff_sq3 : Integrable (fun p : ℝ × Vec2 => (Vn n p.1 p.2 - V0 p.1 p.2) ^ 2) μ3 := by
      have := (memLp_two_iff_integrable_sq_norm hVdiff_mem3.aestronglyMeasurable).mp hVdiff_mem3
      simpa only [Real.norm_eq_abs, sq_abs] using this
    have hRdiff_mem : MemLp (fun q : Vec2 => Rne n q - Re q) 2 volume := by
      have hRne_m : AEStronglyMeasurable (Rne n) volume :=
        Real.continuous_sqrt.comp_aestronglyMeasurable
          ((aestronglyMeasurable_integral_prod_left3 (hVn_mem3.aestronglyMeasurable.pow 2) |>.const_mul a⁻¹).add aestronglyMeasurable_const)
      have hRe_m : AEStronglyMeasurable Re volume :=
        Real.continuous_sqrt.comp_aestronglyMeasurable
          ((aestronglyMeasurable_integral_prod_left3 (hV0_mem.aestronglyMeasurable.pow 2) |>.const_mul a⁻¹).add aestronglyMeasurable_const)
      refine (memLp_two_iff_integrable_sq_norm (hRne_m.sub hRe_m)).mpr ?_
      refine Integrable.mono' (hVdiff_sq3.integral_prod_right.const_mul a⁻¹) ((hRne_m.sub hRe_m).norm.pow 2) ?_
      filter_upwards [ae_slice_memLp_right3 hVn_mem3, hV0_slice_q] with q hq1 hq2
      simp only [Real.norm_eq_abs, sq_abs, Real.norm_of_nonneg (sq_nonneg _)]
      exact hR_diff_sq n q hq1 hq2
    have hRdiff_int_le : (∫ q : Vec2, (Rne n q - Re q) ^ 2) ≤
        a⁻¹ * ∫ x in Set.Ioc 0 a, ∫ q : Vec2, (Vn n x q - V0 x q) ^ 2 := by
      have hswap_eq : (∫ q : Vec2, ∫ x in Set.Ioc 0 a, (Vn n x q - V0 x q) ^ 2) =
          ∫ x in Set.Ioc 0 a, ∫ q : Vec2, (Vn n x q - V0 x q) ^ 2 := by
        rw [← integral_prod_symm _ hVdiff_sq3, integral_prod _ hVdiff_sq3]
      rw [← hswap_eq, ← integral_const_mul]
      refine integral_mono_ae
        (by simpa only [Real.norm_eq_abs, sq_abs] using
          (memLp_two_iff_integrable_sq_norm hRdiff_mem.aestronglyMeasurable).mp hRdiff_mem)
        (hVdiff_sq3.integral_prod_right.const_mul a⁻¹) ?_
      filter_upwards [ae_slice_memLp_right3 hVn_mem3, hV0_slice_q] with q hq1 hq2
      exact hR_diff_sq n q hq1 hq2
    have hL1 : Integrable (fun q : Vec2 => ((Rne n q : ℝ) : ℂ) * fderiv ℝ Φ q e2) volume := by
      have hRe_int : Integrable (fun q : Vec2 => ((Re q : ℝ) : ℂ) * fderiv ℝ Φ q e2) volume := by
        -- Re q ≤ √(a⁻¹ ∫ V0^2) + ε, both in L^2 on compact support of ∂Φ!
        have h1 : MemLp (fun q : Vec2 => Real.sqrt (a⁻¹ * ∫ x in Set.Ioc 0 a, V0 x q ^ 2)) 2 volume := by
          have hm : AEStronglyMeasurable (fun q : Vec2 => Real.sqrt (a⁻¹ * ∫ x in Set.Ioc 0 a, V0 x q ^ 2)) volume :=
            Real.continuous_sqrt.comp_aestronglyMeasurable
              ((aestronglyMeasurable_integral_prod_left3 hV0_sq.aestronglyMeasurable).const_mul a⁻¹)
          refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
          refine (hV0_sq.integral_prod_right.const_mul a⁻¹).congr (Filter.Eventually.of_forall fun q => ?_)
          dsimp only [μa]
          simp only [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr ha.le)
            (integral_nonneg fun _ => sq_nonneg _))]
        have h2 := (real_cauchy_schwarz3 h1 hdΦ_mem).1
        have h3 : Integrable (fun q : Vec2 => ε * ‖fderiv ℝ Φ q e2‖) volume := by
          have hcd : Continuous (fun q : Vec2 => ‖fderiv ℝ Φ q e2‖) :=
            (((contDiff_one_iff_fderiv.mp hΦ_cd).2).clm_apply (continuous_const (y := e2))).norm
          have hsupp : HasCompactSupport (fun q : Vec2 => ‖fderiv ℝ Φ q e2‖) := by
            refine HasCompactSupport.of_support_subset_isCompact hΦ_supp.isCompact fun q hq => ?_
            by_contra hnot
            have hopen : IsOpen (tsupport Φ)ᶜ := (isClosed_tsupport Φ).isOpen_compl
            have hev : Φ =ᶠ[𝓝 q] 0 := by
              filter_upwards [hopen.mem_nhds hnot] with y hy
              by_contra hne; exact hy (subset_tsupport Φ hne)
            exact hq (by simp [hev.fderiv_eq])
          exact (hcd.integrable_of_hasCompactSupport hsupp).const_mul ε
        have hRe_m : AEStronglyMeasurable Re volume :=
          Real.continuous_sqrt.comp_aestronglyMeasurable
            ((aestronglyMeasurable_integral_prod_left3 (hV0_mem.aestronglyMeasurable.pow 2) |>.const_mul a⁻¹).add aestronglyMeasurable_const)
        refine Integrable.mono' (h2.add h3)
          ((Complex.continuous_ofReal.comp_aestronglyMeasurable hRe_m).mul
            (((contDiff_one_iff_fderiv.mp hΦ_cd).2).clm_apply continuous_const).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun q => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hle : Re q ≤ Real.sqrt (a⁻¹ * ∫ x in Set.Ioc 0 a, V0 x q ^ 2) + ε := by
          have hsq : Re q ^ 2 ≤ (Real.sqrt (a⁻¹ * ∫ x in Set.Ioc 0 a, V0 x q ^ 2) + ε) ^ 2 := by
            rw [Real.sq_sqrt (by
              have : 0 ≤ a⁻¹ * ∫ x in Set.Ioc 0 a, V0 x q ^ 2 :=
                mul_nonneg (inv_nonneg.mpr ha.le) (integral_nonneg fun _ => sq_nonneg _)
              nlinarith [sq_nonneg ε])]
            have h0 := Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr ha.le)
              (integral_nonneg (μ := μa) fun x => sq_nonneg (V0 x q)))
            nlinarith [h0, Real.sqrt_nonneg (a⁻¹ * ∫ x in Set.Ioc 0 a, V0 x q ^ 2), hε]
          nlinarith [Real.sqrt_nonneg (a⁻¹ * (∫ x in Set.Ioc 0 a, V0 x q ^ 2) + ε ^ 2),
            Real.sqrt_nonneg (a⁻¹ * ∫ x in Set.Ioc 0 a, V0 x q ^ 2), hε]
        dsimp only [Pi.add_apply]
        nlinarith [norm_nonneg (fderiv ℝ Φ q e2)]
      have hdiff_int : Integrable (fun q : Vec2 => (((Rne n q - Re q : ℝ) : ℂ)) * fderiv ℝ Φ q e2) volume := by
        refine Integrable.mono' (real_cauchy_schwarz3 hRdiff_mem hdΦ_mem).1.abs
          ((Complex.continuous_ofReal.comp_aestronglyMeasurable hRdiff_mem.aestronglyMeasurable).mul
            (((contDiff_one_iff_fderiv.mp hΦ_cd).2).clm_apply continuous_const).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun q => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
      have hfun : (fun q : Vec2 => ((Rne n q : ℝ) : ℂ) * fderiv ℝ Φ q e2) =
          fun q => (((Rne n q - Re q : ℝ) : ℂ)) * fderiv ℝ Φ q e2 + ((Re q : ℝ) : ℂ) * fderiv ℝ Φ q e2 := by
        funext q; push_cast; ring
      rw [hfun]
      exact hdiff_int.add hRe_int
    have hL2 : Integrable (fun q : Vec2 => ((Re q : ℝ) : ℂ) * fderiv ℝ Φ q e2) volume := by
      have hdiff_int : Integrable (fun q : Vec2 => (((Rne n q - Re q : ℝ) : ℂ)) * fderiv ℝ Φ q e2) volume := by
        refine Integrable.mono' (real_cauchy_schwarz3 hRdiff_mem hdΦ_mem).1.abs
          ((Complex.continuous_ofReal.comp_aestronglyMeasurable hRdiff_mem.aestronglyMeasurable).mul
            (((contDiff_one_iff_fderiv.mp hΦ_cd).2).clm_apply continuous_const).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun q => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
      have hfun : (fun q : Vec2 => ((Re q : ℝ) : ℂ) * fderiv ℝ Φ q e2) =
          fun q => ((Rne n q : ℝ) : ℂ) * fderiv ℝ Φ q e2 - (((Rne n q - Re q : ℝ) : ℂ)) * fderiv ℝ Φ q e2 := by
        funext q; push_cast; ring
      rw [hfun]
      exact hL1.sub hdiff_int
    rw [← integral_sub hL1 hL2]
    have hsub_eq : (fun q : Vec2 => ((Rne n q : ℝ) : ℂ) * fderiv ℝ Φ q e2 - ((Re q : ℝ) : ℂ) * fderiv ℝ Φ q e2) =
        fun q => (((Rne n q - Re q : ℝ) : ℂ)) * fderiv ℝ Φ q e2 := by
      funext q; push_cast; ring
    rw [hsub_eq]
    have hle1 : ‖∫ q : Vec2, (((Rne n q - Re q : ℝ) : ℂ)) * fderiv ℝ Φ q e2‖ ≤
        ∫ q : Vec2, |Rne n q - Re q| * ‖fderiv ℝ Φ q e2‖ := by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      congr 1; funext q; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hcs := (real_cauchy_schwarz3 hRdiff_mem.abs hdΦ_mem).2
    simp only [Pi.abs_apply] at hcs
    have hcs_rt := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq (integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)),
      Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)] at hcs_rt
    simp only [sq_abs] at hcs_rt
    exact hle1.trans (hcs_rt.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hRdiff_int_le)
      (Real.sqrt_nonneg _)))
  have hRHS_tendsto : Tendsto (fun n : ℕ =>
        ∫ q : Vec2, (((a * Rne n q)⁻¹ * (∫ x in Set.Ioc 0 a, Vn n x q * Gn n x q) : ℝ) : ℂ) * Φ q)
      atTop (nhds (∫ q : Vec2, (((a * Re q)⁻¹ * (∫ x in Set.Ioc 0 a, V0 x q * G0 x q) : ℝ) : ℂ) * Φ q)) := by
    obtain ⟨MΦ, hMΦ⟩ := hΦ_supp.isCompact.exists_bound_of_continuousOn hΦ_cd.continuous.continuousOn
    let CΦ : ℝ := max MΦ 0
    have hCΦ_nn : 0 ≤ CΦ := le_max_right _ _
    have hΦb (q : Vec2) : ‖Φ q‖ ≤ CΦ := by
      by_cases hm : q ∈ tsupport Φ
      · exact (hMΦ q hm).trans (le_max_left _ _)
      · have : Φ q = 0 := by by_contra hne; exact hm (subset_tsupport Φ hne)
        rw [this, norm_zero]; exact hCΦ_nn
    have hΦ_mem : MemLp (fun q : Vec2 => ‖Φ q‖) 2 volume := by
      have h2 : Integrable (fun q : Vec2 => ‖Φ q‖ ^ 2) volume :=
        (hΦ_cd.continuous.norm.pow 2).integrable_of_hasCompactSupport
          (show HasCompactSupport ((fun x : ℝ => x ^ 2) ∘ fun q : Vec2 => ‖Φ q‖) from
            hΦ_supp.norm.comp_left (by norm_num))
      exact (memLp_two_iff_integrable_sq_norm hΦ_cd.continuous.norm.aestronglyMeasurable).mpr
        (by simpa only [Real.norm_eq_abs, sq_abs] using h2)
    have hG0_tot : 0 ≤ ∫ x in Set.Ioc 0 a, ∫ q : Vec2, G0 x q ^ 2 :=
      integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let B (n : ℕ) : ℝ :=
      (Real.sqrt a)⁻¹ * Real.sqrt (∫ x in Set.Ioc 0 a, ∫ q : Vec2, (Gn n x q - G0 x q) ^ 2) *
        Real.sqrt (∫ q : Vec2, ‖Φ q‖ ^ 2) +
      CΦ * (a * ε)⁻¹ * Real.sqrt (∫ x in Set.Ioc 0 a, ∫ q : Vec2, (Vn n x q - V0 x q) ^ 2) *
        Real.sqrt (∫ x in Set.Ioc 0 a, ∫ q : Vec2, G0 x q ^ 2) +
      CΦ * (ε * Real.sqrt a)⁻¹ * Real.sqrt (a⁻¹ * ∫ x in Set.Ioc 0 a, ∫ q : Vec2, (Vn n x q - V0 x q) ^ 2) *
        Real.sqrt (∫ x in Set.Ioc 0 a, ∫ q : Vec2, G0 x q ^ 2)
    have hB_lim : Tendsto B atTop (nhds 0) := by
      have h1 := ((hG_lim.sqrt.const_mul (Real.sqrt a)⁻¹).mul_const (Real.sqrt (∫ q : Vec2, ‖Φ q‖ ^ 2)))
      have h2 := ((hV_lim.sqrt.const_mul (CΦ * (a * ε)⁻¹)).mul_const
        (Real.sqrt (∫ x in Set.Ioc 0 a, ∫ q : Vec2, G0 x q ^ 2)))
      have h3 := (((hV_lim.const_mul a⁻¹).sqrt.const_mul (CΦ * (ε * Real.sqrt a)⁻¹)).mul_const
        (Real.sqrt (∫ x in Set.Ioc 0 a, ∫ q : Vec2, G0 x q ^ 2)))
      simpa only [B, mul_zero, zero_mul, add_zero, Real.sqrt_zero] using (h1.add h2).add h3
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hB_lim
    -- Bound each of the 3 split terms cleanly using Cauchy-Schwarz
    have hVn_mem3 : MemLp (fun p : ℝ × Vec2 => Vn n p.1 p.2) 2 μ3 := by
      have hVn_joint : AEStronglyMeasurable (fun p : ℝ × Vec2 => Vn n p.1 p.2) μ3 := by
        have h1 : AEStronglyMeasurable (fun p : (ℝ × Vec2) × Vec2 => moll3 n p.2 * V0 p.1.1 (p.1.2 - p.2))
            (μ3.prod volume) :=
          ((wgBump3 n).continuous_normed.aestronglyMeasurable.comp_snd).mul
            ((hV0_mem.aestronglyMeasurable.comp_fst).comp_measurePreserving (wg_shift_mp3 μa))
        refine h1.integral_prod_right'.congr (Filter.Eventually.of_forall fun p => ?_)
        exact (mollify2_eq_sub3 n (V0 p.1) p.2).symm
      apply (memLp_two_iff_integrable_sq_norm hVn_joint).mpr
      have hsq : Integrable (fun p : ℝ × Vec2 => Vn n p.1 p.2 ^ 2) μ3 := by
        rw [integrable_prod_iff (show AEStronglyMeasurable (fun p : ℝ × Vec2 => Vn n p.1 p.2 ^ 2) μ3 from hVn_joint.pow 2)]
        refine ⟨?_, ?_⟩
        · filter_upwards [hV0_slice_x] with x hx; exact (mollify2_L2_bound3 n hx).1
        · refine Integrable.mono' hV0_sq.integral_prod_left ((hVn_joint.pow 2).norm.integral_prod_right') ?_
          filter_upwards [hV0_slice_x] with x hx
          rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
          simpa only [Real.norm_of_nonneg (sq_nonneg _)] using (mollify2_L2_bound3 n hx).2
      simpa only [Real.norm_eq_abs, sq_abs] using hsq
    have hGn_mem3 : MemLp (fun p : ℝ × Vec2 => Gn n p.1 p.2) 2 μ3 := by
      have hGn_joint : AEStronglyMeasurable (fun p : ℝ × Vec2 => Gn n p.1 p.2) μ3 := by
        have h1 : AEStronglyMeasurable (fun p : (ℝ × Vec2) × Vec2 => moll3 n p.2 * G0 p.1.1 (p.1.2 - p.2))
            (μ3.prod volume) :=
          ((wgBump3 n).continuous_normed.aestronglyMeasurable.comp_snd).mul
            ((hG0_mem.aestronglyMeasurable.comp_fst).comp_measurePreserving (wg_shift_mp3 μa))
        refine h1.integral_prod_right'.congr (Filter.Eventually.of_forall fun p => ?_)
        exact (mollify2_eq_sub3 n (G0 p.1) p.2).symm
      apply (memLp_two_iff_integrable_sq_norm hGn_joint).mpr
      have hsq : Integrable (fun p : ℝ × Vec2 => Gn n p.1 p.2 ^ 2) μ3 := by
        rw [integrable_prod_iff (show AEStronglyMeasurable (fun p : ℝ × Vec2 => Gn n p.1 p.2 ^ 2) μ3 from hGn_joint.pow 2)]
        refine ⟨?_, ?_⟩
        · filter_upwards [hG0_slice_x] with x hx; exact (mollify2_L2_bound3 n hx).1
        · refine Integrable.mono' hG0_sq.integral_prod_left ((hGn_joint.pow 2).norm.integral_prod_right') ?_
          filter_upwards [hG0_slice_x] with x hx
          rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
          simpa only [Real.norm_of_nonneg (sq_nonneg _)] using (mollify2_L2_bound3 n hx).2
      simpa only [Real.norm_eq_abs, sq_abs] using hsq
    have hVdiff_mem3 : MemLp (fun p : ℝ × Vec2 => Vn n p.1 p.2 - V0 p.1 p.2) 2 μ3 :=
      hVn_mem3.sub hV0_mem
    have hGdiff_mem3 : MemLp (fun p : ℝ × Vec2 => Gn n p.1 p.2 - G0 p.1 p.2) 2 μ3 :=
      hGn_mem3.sub hG0_mem
    have hVdiff_sq3 : Integrable (fun p : ℝ × Vec2 => (Vn n p.1 p.2 - V0 p.1 p.2) ^ 2) μ3 := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        (memLp_two_iff_integrable_sq_norm hVdiff_mem3.aestronglyMeasurable).mp hVdiff_mem3
    have hGdiff_sq3 : Integrable (fun p : ℝ × Vec2 => (Gn n p.1 p.2 - G0 p.1 p.2) ^ 2) μ3 := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        (memLp_two_iff_integrable_sq_norm hGdiff_mem3.aestronglyMeasurable).mp hGdiff_mem3
    -- Define the 3 scalar L² upper envelopes in q
    let t1 (q : Vec2) : ℝ := (Real.sqrt a)⁻¹ * Real.sqrt (∫ x in Set.Ioc 0 a, (Gn n x q - G0 x q) ^ 2) * ‖Φ q‖
    let t2 (q : Vec2) : ℝ := CΦ * (a * ε)⁻¹ * Real.sqrt (∫ x in Set.Ioc 0 a, (Vn n x q - V0 x q) ^ 2) *
      Real.sqrt (∫ x in Set.Ioc 0 a, G0 x q ^ 2)
    let t3 (q : Vec2) : ℝ := CΦ * (ε * Real.sqrt a)⁻¹ * |Rne n q - Re q| *
      Real.sqrt (∫ x in Set.Ioc 0 a, G0 x q ^ 2)
    have ht1_mem : MemLp (fun q : Vec2 => Real.sqrt (∫ x in Set.Ioc 0 a, (Gn n x q - G0 x q) ^ 2)) 2 volume := by
      have hm := Real.continuous_sqrt.comp_aestronglyMeasurable
        (aestronglyMeasurable_integral_prod_left3 hGdiff_sq3.aestronglyMeasurable)
      refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
      refine hGdiff_sq3.integral_prod_right.congr (Filter.Eventually.of_forall fun q => ?_)
      simp only [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    have ht2V_mem : MemLp (fun q : Vec2 => Real.sqrt (∫ x in Set.Ioc 0 a, (Vn n x q - V0 x q) ^ 2)) 2 volume := by
      have hm := Real.continuous_sqrt.comp_aestronglyMeasurable
        (aestronglyMeasurable_integral_prod_left3 hVdiff_sq3.aestronglyMeasurable)
      refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
      refine hVdiff_sq3.integral_prod_right.congr (Filter.Eventually.of_forall fun q => ?_)
      simp only [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    have htG_mem : MemLp (fun q : Vec2 => Real.sqrt (∫ x in Set.Ioc 0 a, G0 x q ^ 2)) 2 volume := by
      have hm := Real.continuous_sqrt.comp_aestronglyMeasurable
        (aestronglyMeasurable_integral_prod_left3 hG0_sq.aestronglyMeasurable)
      refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
      refine hG0_sq.integral_prod_right.congr (Filter.Eventually.of_forall fun q => ?_)
      simp only [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    have hRdiff_mem : MemLp (fun q : Vec2 => |Rne n q - Re q|) 2 volume := by
      have hRne_m : AEStronglyMeasurable (Rne n) volume :=
        Real.continuous_sqrt.comp_aestronglyMeasurable
          ((aestronglyMeasurable_integral_prod_left3 (hVn_mem3.aestronglyMeasurable.pow 2) |>.const_mul a⁻¹).add aestronglyMeasurable_const)
      have hRe_m : AEStronglyMeasurable Re volume :=
        Real.continuous_sqrt.comp_aestronglyMeasurable
          ((aestronglyMeasurable_integral_prod_left3 (hV0_mem.aestronglyMeasurable.pow 2) |>.const_mul a⁻¹).add aestronglyMeasurable_const)
      have habs_m : AEStronglyMeasurable (fun q : Vec2 => |Rne n q - Re q|) volume :=
        continuous_abs.comp_aestronglyMeasurable (hRne_m.sub hRe_m)
      refine (memLp_two_iff_integrable_sq_norm habs_m).mpr ?_
      refine Integrable.mono' (hVdiff_sq3.integral_prod_right.const_mul a⁻¹) (habs_m.norm.pow 2) ?_
      filter_upwards [ae_slice_memLp_right3 hVn_mem3, hV0_slice_q] with q hq1 hq2
      simp only [Real.norm_eq_abs, abs_abs, sq_abs, Real.norm_of_nonneg (sq_nonneg _)]
      exact hR_diff_sq n q hq1 hq2
    have ht1_int : Integrable t1 volume := by
      have h1 := (real_cauchy_schwarz3 ht1_mem hΦ_mem).1.const_mul (Real.sqrt a)⁻¹
      exact h1.congr (Filter.Eventually.of_forall fun q => by dsimp only [t1]; ring)
    have ht2_int : Integrable t2 volume := by
      have h1 := (real_cauchy_schwarz3 ht2V_mem htG_mem).1.const_mul (CΦ * (a * ε)⁻¹)
      exact h1.congr (Filter.Eventually.of_forall fun q => by dsimp only [t2]; ring)
    have ht3_int : Integrable t3 volume := by
      have h1 := (real_cauchy_schwarz3 hRdiff_mem htG_mem).1.const_mul (CΦ * (ε * Real.sqrt a)⁻¹)
      exact h1.congr (Filter.Eventually.of_forall fun q => by dsimp only [t3]; ring)
    have hRn_int : Integrable (fun q : Vec2 =>
        (((a * Rne n q)⁻¹ * (∫ x in Set.Ioc 0 a, Vn n x q * Gn n x q) : ℝ) : ℂ) * Φ q) volume := by
      have hRne_m : AEStronglyMeasurable (Rne n) volume :=
        Real.continuous_sqrt.comp_aestronglyMeasurable
          ((aestronglyMeasurable_integral_prod_left3 (hVn_mem3.aestronglyMeasurable.pow 2) |>.const_mul a⁻¹).add aestronglyMeasurable_const)
      have hVG_m : AEStronglyMeasurable (fun q : Vec2 => ∫ x in Set.Ioc 0 a, Vn n x q * Gn n x q) volume :=
        aestronglyMeasurable_integral_prod_left3 (hVn_mem3.aestronglyMeasurable.mul hGn_mem3.aestronglyMeasurable)
      have hGn_sq_mem : MemLp (fun q : Vec2 => Real.sqrt (∫ x in Set.Ioc 0 a, Gn n x q ^ 2)) 2 volume := by
        have hsq : Integrable (fun p : ℝ × Vec2 => Gn n p.1 p.2 ^ 2) μ3 := by
          simpa only [Real.norm_eq_abs, sq_abs] using
            (memLp_two_iff_integrable_sq_norm hGn_mem3.aestronglyMeasurable).mp hGn_mem3
        have hm := Real.continuous_sqrt.comp_aestronglyMeasurable
          (aestronglyMeasurable_integral_prod_left3 hsq.aestronglyMeasurable)
        refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
        refine hsq.integral_prod_right.congr (Filter.Eventually.of_forall fun q => ?_)
        simp only [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
      refine Integrable.mono' ((real_cauchy_schwarz3 hGn_sq_mem hΦ_mem).1.const_mul (Real.sqrt a)⁻¹)
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable
          ((aestronglyMeasurable_inv_real3 (hRne_m.const_mul a)).mul hVG_m)).mul
          hΦ_cd.continuous.aestronglyMeasurable) ?_
      filter_upwards [ae_slice_memLp_right3 hVn_mem3, ae_slice_memLp_right3 hGn_mem3] with q hqV hqG
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hRp : 0 < Rne n q := lt_of_lt_of_le hε (hRne_pos_ge n q)
      have hcs := (real_cauchy_schwarz3 hqV hqG).2
      have hVle : (∫ x in Set.Ioc 0 a, Vn n x q ^ 2) ≤ a * Rne n q ^ 2 := by
        have hsq := Real.sq_sqrt (add_nonneg
          (mul_nonneg (inv_nonneg.mpr ha.le) (integral_nonneg (μ := μa) fun x => sq_nonneg (Vn n x q)))
          (sq_nonneg ε))
        change Rne n q ^ 2 = _ at hsq
        have hmul := congrArg (a * ·) hsq
        simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at hmul
        nlinarith [mul_nonneg ha.le (sq_nonneg ε)]
      have hrt := Real.sqrt_le_sqrt (hcs.trans (mul_le_mul_of_nonneg_right hVle (integral_nonneg fun _ => sq_nonneg _)))
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity), Real.sqrt_mul ha.le, Real.sqrt_sq hRp.le] at hrt
      rw [abs_mul, abs_of_pos (inv_pos.mpr (mul_pos ha hRp))]
      have h1 : (a * Rne n q)⁻¹ * |∫ x in Set.Ioc 0 a, Vn n x q * Gn n x q| ≤
          (Real.sqrt a)⁻¹ * Real.sqrt (∫ x in Set.Ioc 0 a, Gn n x q ^ 2) := by
        have hs := mul_le_mul_of_nonneg_left hrt (inv_nonneg.mpr (mul_pos ha hRp).le)
        refine hs.trans_eq ?_
        have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
        have hsne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
        dsimp only [μa]; field_simp [hRp.ne', ha.ne', hsne]; rw [hsqa]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have hR0_int : Integrable (fun q : Vec2 =>
        (((a * Re q)⁻¹ * (∫ x in Set.Ioc 0 a, V0 x q * G0 x q) : ℝ) : ℂ) * Φ q) volume := by
      have hRe_m : AEStronglyMeasurable Re volume :=
        Real.continuous_sqrt.comp_aestronglyMeasurable
          ((aestronglyMeasurable_integral_prod_left3 (hV0_mem.aestronglyMeasurable.pow 2) |>.const_mul a⁻¹).add aestronglyMeasurable_const)
      have hVG_m : AEStronglyMeasurable (fun q : Vec2 => ∫ x in Set.Ioc 0 a, V0 x q * G0 x q) volume :=
        aestronglyMeasurable_integral_prod_left3 (hV0_mem.aestronglyMeasurable.mul hG0_mem.aestronglyMeasurable)
      refine Integrable.mono' ((real_cauchy_schwarz3 htG_mem hΦ_mem).1.const_mul (Real.sqrt a)⁻¹)
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable
          ((aestronglyMeasurable_inv_real3 (hRe_m.const_mul a)).mul hVG_m)).mul
          hΦ_cd.continuous.aestronglyMeasurable) ?_
      filter_upwards [hV0_slice_q, hG0_slice_q] with q hqV hqG
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hRp : 0 < Re q := lt_of_lt_of_le hε (hRe_pos q)
      have hcs := (real_cauchy_schwarz3 hqV hqG).2
      have hVle : (∫ x in Set.Ioc 0 a, V0 x q ^ 2) ≤ a * Re q ^ 2 := by
        have hsq := Real.sq_sqrt (add_nonneg
          (mul_nonneg (inv_nonneg.mpr ha.le) (integral_nonneg (μ := μa) fun x => sq_nonneg (V0 x q)))
          (sq_nonneg ε))
        change Re q ^ 2 = _ at hsq
        have hmul := congrArg (a * ·) hsq
        simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at hmul
        nlinarith [mul_nonneg ha.le (sq_nonneg ε)]
      have hrt := Real.sqrt_le_sqrt (hcs.trans (mul_le_mul_of_nonneg_right hVle (integral_nonneg fun _ => sq_nonneg _)))
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity), Real.sqrt_mul ha.le, Real.sqrt_sq hRp.le] at hrt
      rw [abs_mul, abs_of_pos (inv_pos.mpr (mul_pos ha hRp))]
      have h1 : (a * Re q)⁻¹ * |∫ x in Set.Ioc 0 a, V0 x q * G0 x q| ≤
          (Real.sqrt a)⁻¹ * Real.sqrt (∫ x in Set.Ioc 0 a, G0 x q ^ 2) := by
        have hs := mul_le_mul_of_nonneg_left hrt (inv_nonneg.mpr (mul_pos ha hRp).le)
        refine hs.trans_eq ?_
        have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
        have hsne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
        dsimp only [μa]; field_simp [hRp.ne', ha.ne', hsne]; rw [hsqa]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    rw [← integral_sub hRn_int hR0_int]
    have hpt_bound : ∀ᵐ q : Vec2 ∂volume,
        ‖(((a * Rne n q)⁻¹ * (∫ x in Set.Ioc 0 a, Vn n x q * Gn n x q) : ℝ) : ℂ) * Φ q -
          (((a * Re q)⁻¹ * (∫ x in Set.Ioc 0 a, V0 x q * G0 x q) : ℝ) : ℂ) * Φ q‖ ≤
          t1 q + t2 q + t3 q := by
      filter_upwards [ae_slice_memLp_right3 hVn_mem3, ae_slice_memLp_right3 hGn_mem3,
        hV0_slice_q, hG0_slice_q] with q hqVn hqGn hqV0 hqG0
      have hRp1 : 0 < Rne n q := lt_of_lt_of_le hε (hRne_pos_ge n q)
      have hRp0 : 0 < Re q := lt_of_lt_of_le hε (hRe_pos q)
      have hdiff_c :
          (((a * Rne n q)⁻¹ * (∫ x in Set.Ioc 0 a, Vn n x q * Gn n x q) : ℝ) : ℂ) * Φ q -
          (((a * Re q)⁻¹ * (∫ x in Set.Ioc 0 a, V0 x q * G0 x q) : ℝ) : ℂ) * Φ q =
          ((((a * Rne n q)⁻¹ * (∫ x in Set.Ioc 0 a, Vn n x q * Gn n x q) -
            (a * Re q)⁻¹ * (∫ x in Set.Ioc 0 a, V0 x q * G0 x q) : ℝ) : ℂ)) * Φ q := by
        push_cast; ring
      rw [hdiff_c, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      -- Split integral difference into 3 pieces
      have hsplit_int :
          (∫ x in Set.Ioc 0 a, Vn n x q * Gn n x q) - (∫ x in Set.Ioc 0 a, V0 x q * G0 x q) =
            (∫ x in Set.Ioc 0 a, Vn n x q * (Gn n x q - G0 x q)) +
            (∫ x in Set.Ioc 0 a, (Vn n x q - V0 x q) * G0 x q) := by
        have h1i : Integrable (fun x => Vn n x q * (Gn n x q - G0 x q)) μa :=
          (real_cauchy_schwarz3 hqVn (hqGn.sub hqG0)).1
        have h2i : Integrable (fun x => (Vn n x q - V0 x q) * G0 x q) μa :=
          (real_cauchy_schwarz3 (hqVn.sub hqV0) hqG0).1
        rw [← integral_sub (real_cauchy_schwarz3 hqVn hqGn).1 (real_cauchy_schwarz3 hqV0 hqG0).1,
          ← integral_add h1i h2i]
        congr 1; funext x; ring
      have hsplit_r :
          (a * Rne n q)⁻¹ * (∫ x in Set.Ioc 0 a, Vn n x q * Gn n x q) -
            (a * Re q)⁻¹ * (∫ x in Set.Ioc 0 a, V0 x q * G0 x q) =
          (a * Rne n q)⁻¹ * (∫ x in Set.Ioc 0 a, Vn n x q * (Gn n x q - G0 x q)) +
          (a * Rne n q)⁻¹ * (∫ x in Set.Ioc 0 a, (Vn n x q - V0 x q) * G0 x q) +
          ((a * Rne n q)⁻¹ - (a * Re q)⁻¹) * (∫ x in Set.Ioc 0 a, V0 x q * G0 x q) := by
        have h1 : (∫ x in Set.Ioc 0 a, Vn n x q * Gn n x q) =
            (∫ x in Set.Ioc 0 a, Vn n x q * (Gn n x q - G0 x q)) +
            (∫ x in Set.Ioc 0 a, (Vn n x q - V0 x q) * G0 x q) +
            (∫ x in Set.Ioc 0 a, V0 x q * G0 x q) := by linarith [hsplit_int]
        rw [h1]; ring
      rw [hsplit_r]
      have habs3 :
          |(a * Rne n q)⁻¹ * (∫ x in Set.Ioc 0 a, Vn n x q * (Gn n x q - G0 x q)) +
            (a * Rne n q)⁻¹ * (∫ x in Set.Ioc 0 a, (Vn n x q - V0 x q) * G0 x q) +
            ((a * Rne n q)⁻¹ - (a * Re q)⁻¹) * (∫ x in Set.Ioc 0 a, V0 x q * G0 x q)| ≤
          |(a * Rne n q)⁻¹ * (∫ x in Set.Ioc 0 a, Vn n x q * (Gn n x q - G0 x q))| +
            |(a * Rne n q)⁻¹ * (∫ x in Set.Ioc 0 a, (Vn n x q - V0 x q) * G0 x q)| +
            |((a * Rne n q)⁻¹ - (a * Re q)⁻¹) * (∫ x in Set.Ioc 0 a, V0 x q * G0 x q)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have hmul_Φ := mul_le_mul_of_nonneg_right habs3 (norm_nonneg (Φ q))
      refine hmul_Φ.trans ?_
      rw [add_mul, add_mul]
      refine add_le_add (add_le_add ?_ ?_) ?_
      · -- Term 1 ≤ t1 q
        have hcs1 := (real_cauchy_schwarz3 hqVn (hqGn.sub hqG0)).2
        have hVle : (∫ x in Set.Ioc 0 a, Vn n x q ^ 2) ≤ a * Rne n q ^ 2 := by
          have hsq := Real.sq_sqrt (add_nonneg
            (mul_nonneg (inv_nonneg.mpr ha.le) (integral_nonneg (μ := μa) fun x => sq_nonneg (Vn n x q)))
            (sq_nonneg ε))
          change Rne n q ^ 2 = _ at hsq
          have hmul := congrArg (a * ·) hsq
          simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at hmul
          nlinarith [mul_nonneg ha.le (sq_nonneg ε)]
        have hrt := Real.sqrt_le_sqrt (hcs1.trans (mul_le_mul_of_nonneg_right hVle (integral_nonneg fun _ => sq_nonneg _)))
        rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity), Real.sqrt_mul ha.le, Real.sqrt_sq hRp1.le] at hrt
        rw [abs_mul, abs_of_pos (inv_pos.mpr (mul_pos ha hRp1))]
        have h1 : (a * Rne n q)⁻¹ * |∫ x in Set.Ioc 0 a, Vn n x q * (Gn n x q - G0 x q)| ≤
            (Real.sqrt a)⁻¹ * Real.sqrt (∫ x in Set.Ioc 0 a, (Gn n x q - G0 x q) ^ 2) := by
          have hs := mul_le_mul_of_nonneg_left hrt (inv_nonneg.mpr (mul_pos ha hRp1).le)
          refine hs.trans_eq ?_
          have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
          have hsne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
          dsimp only [μa]; simp only [Pi.sub_apply]; field_simp [hRp1.ne', ha.ne', hsne]; rw [hsqa]
        exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      · -- Term 2 ≤ t2 q
        have hcs2 := Real.sqrt_le_sqrt (real_cauchy_schwarz3 (hqVn.sub hqV0) hqG0).2
        simp only [Pi.sub_apply] at hcs2
        rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)] at hcs2
        rw [abs_mul, abs_of_pos (inv_pos.mpr (mul_pos ha hRp1))]
        have hinv : (a * Rne n q)⁻¹ ≤ (a * ε)⁻¹ :=
          inv_anti₀ (mul_pos ha hε) (mul_le_mul_of_nonneg_left (hRne_pos_ge n q) ha.le)
        have h1 : (a * Rne n q)⁻¹ * |∫ x in Set.Ioc 0 a, (Vn n x q - V0 x q) * G0 x q| * ‖Φ q‖ ≤
            (a * ε)⁻¹ * (Real.sqrt (∫ x in Set.Ioc 0 a, (Vn n x q - V0 x q) ^ 2) *
              Real.sqrt (∫ x in Set.Ioc 0 a, G0 x q ^ 2)) * CΦ :=
          mul_le_mul
            (mul_le_mul hinv hcs2 (abs_nonneg _) (inv_nonneg.mpr (mul_pos ha hε).le))
            (hΦb q) (norm_nonneg _)
            (mul_nonneg (inv_nonneg.mpr (mul_pos ha hε).le) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
        refine h1.trans_eq ?_
        dsimp only [t2]; ring
      · -- Term 3 ≤ t3 q
        have hcs3 := (real_cauchy_schwarz3 hqV0 hqG0).2
        have hVle : (∫ x in Set.Ioc 0 a, V0 x q ^ 2) ≤ a * Re q ^ 2 := by
          have hsq := Real.sq_sqrt (add_nonneg
            (mul_nonneg (inv_nonneg.mpr ha.le) (integral_nonneg (μ := μa) fun x => sq_nonneg (V0 x q)))
            (sq_nonneg ε))
          change Re q ^ 2 = _ at hsq
          have hmul := congrArg (a * ·) hsq
          simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at hmul
          nlinarith [mul_nonneg ha.le (sq_nonneg ε)]
        have hrt := Real.sqrt_le_sqrt (hcs3.trans (mul_le_mul_of_nonneg_right hVle (integral_nonneg fun _ => sq_nonneg _)))
        rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (mul_nonneg ha.le (sq_nonneg _)), Real.sqrt_mul ha.le, Real.sqrt_sq hRp0.le] at hrt
        have hdiff_inv : |(a * Rne n q)⁻¹ - (a * Re q)⁻¹| = |Rne n q - Re q| / (a * Rne n q * Re q) := by
          have heq : (a * Rne n q)⁻¹ - (a * Re q)⁻¹ = -(Rne n q - Re q) / (a * Rne n q * Re q) := by
            field_simp [ha.ne', hRp1.ne', hRp0.ne']; ring
          rw [heq, abs_div, abs_neg, abs_of_pos (mul_pos (mul_pos ha hRp1) hRp0)]
        rw [abs_mul, hdiff_inv]
        have h1 : |Rne n q - Re q| / (a * Rne n q * Re q) * |∫ x in Set.Ioc 0 a, V0 x q * G0 x q| ≤
            (ε * Real.sqrt a)⁻¹ * |Rne n q - Re q| * Real.sqrt (∫ x in Set.Ioc 0 a, G0 x q ^ 2) := by
          have hs := mul_le_mul_of_nonneg_left hrt (div_nonneg (abs_nonneg (Rne n q - Re q)) (mul_pos (mul_pos ha hRp1) hRp0).le)
          have hden : |Rne n q - Re q| / (a * Rne n q * Re q) * (Real.sqrt a * Re q * Real.sqrt (∫ x in Set.Ioc 0 a, G0 x q ^ 2)) =
              (Rne n q * Real.sqrt a)⁻¹ * |Rne n q - Re q| * Real.sqrt (∫ x in Set.Ioc 0 a, G0 x q ^ 2) := by
            have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
            have hsne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
            field_simp [ha.ne', hRp1.ne', hRp0.ne', hsne]; rw [hsqa]
          rw [hden] at hs
          have hinv : (Rne n q * Real.sqrt a)⁻¹ ≤ (ε * Real.sqrt a)⁻¹ :=
            inv_anti₀ (mul_pos hε (Real.sqrt_pos.mpr ha))
              (mul_le_mul_of_nonneg_right (hRne_pos_ge n q) (Real.sqrt_nonneg _))
          exact hs.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hinv (abs_nonneg _)) (Real.sqrt_nonneg _))
        have h2 := mul_le_mul h1 (hΦb q) (norm_nonneg _) (by positivity)
        refine h2.trans_eq ?_
        dsimp only [t3]; ring
    have hint_le : ‖∫ q : Vec2,
        (((a * Rne n q)⁻¹ * (∫ x in Set.Ioc 0 a, Vn n x q * Gn n x q) : ℝ) : ℂ) * Φ q -
          (((a * Re q)⁻¹ * (∫ x in Set.Ioc 0 a, V0 x q * G0 x q) : ℝ) : ℂ) * Φ q‖ ≤
        (∫ q : Vec2, t1 q) + (∫ q : Vec2, t2 q) + (∫ q : Vec2, t3 q) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have h12 : Integrable (fun q => t1 q + t2 q) volume := ht1_int.add ht2_int
      have h123 : Integrable (fun q => t1 q + t2 q + t3 q) volume := h12.add ht3_int
      refine (integral_mono_ae (hRn_int.sub hR0_int).norm h123 hpt_bound).trans_eq ?_
      rw [integral_add h12 ht3_int, integral_add ht1_int ht2_int]
    -- Apply Cauchy-Schwarz in q to each of ∫ t1, ∫ t2, ∫ t3
    have hI1 : (∫ q : Vec2, t1 q) ≤
        (Real.sqrt a)⁻¹ * Real.sqrt (∫ x in Set.Ioc 0 a, ∫ q : Vec2, (Gn n x q - G0 x q) ^ 2) *
          Real.sqrt (∫ q : Vec2, ‖Φ q‖ ^ 2) := by
      have hcs := Real.sqrt_le_sqrt (real_cauchy_schwarz3 ht1_mem hΦ_mem).2
      rw [Real.sqrt_sq (integral_nonneg fun _ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
        Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)] at hcs
      have hsq1 : (∫ q : Vec2, Real.sqrt (∫ x in Set.Ioc 0 a, (Gn n x q - G0 x q) ^ 2) ^ 2) =
          ∫ x in Set.Ioc 0 a, ∫ q : Vec2, (Gn n x q - G0 x q) ^ 2 := by
        simp_rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
        rw [← integral_prod_symm _ hGdiff_sq3, integral_prod _ hGdiff_sq3]
      rw [hsq1] at hcs
      have hpull : (∫ q : Vec2, t1 q) = (Real.sqrt a)⁻¹ *
          ∫ q : Vec2, Real.sqrt (∫ x in Set.Ioc 0 a, (Gn n x q - G0 x q) ^ 2) * ‖Φ q‖ := by
        rw [← integral_const_mul]; congr 1; funext q; dsimp only [t1]; ring
      rw [hpull, mul_assoc]
      exact mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hI2 : (∫ q : Vec2, t2 q) ≤
        CΦ * (a * ε)⁻¹ * Real.sqrt (∫ x in Set.Ioc 0 a, ∫ q : Vec2, (Vn n x q - V0 x q) ^ 2) *
          Real.sqrt (∫ x in Set.Ioc 0 a, ∫ q : Vec2, G0 x q ^ 2) := by
      have hcs := Real.sqrt_le_sqrt (real_cauchy_schwarz3 ht2V_mem htG_mem).2
      rw [Real.sqrt_sq (integral_nonneg fun _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
        Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)] at hcs
      have hsq1 : (∫ q : Vec2, Real.sqrt (∫ x in Set.Ioc 0 a, (Vn n x q - V0 x q) ^ 2) ^ 2) =
          ∫ x in Set.Ioc 0 a, ∫ q : Vec2, (Vn n x q - V0 x q) ^ 2 := by
        simp_rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
        rw [← integral_prod_symm _ hVdiff_sq3, integral_prod _ hVdiff_sq3]
      have hsq2 : (∫ q : Vec2, Real.sqrt (∫ x in Set.Ioc 0 a, G0 x q ^ 2) ^ 2) =
          ∫ x in Set.Ioc 0 a, ∫ q : Vec2, G0 x q ^ 2 := by
        simp_rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
        rw [← integral_prod_symm _ hG0_sq, integral_prod _ hG0_sq]
      rw [hsq1, hsq2] at hcs
      have hpull : (∫ q : Vec2, t2 q) = (CΦ * (a * ε)⁻¹) *
          ∫ q : Vec2, Real.sqrt (∫ x in Set.Ioc 0 a, (Vn n x q - V0 x q) ^ 2) *
            Real.sqrt (∫ x in Set.Ioc 0 a, G0 x q ^ 2) := by
        rw [← integral_const_mul]; congr 1; funext q; dsimp only [t2]; ring
      rw [hpull, mul_assoc (CΦ * (a * ε)⁻¹)]
      exact mul_le_mul_of_nonneg_left hcs (mul_nonneg hCΦ_nn (inv_nonneg.mpr (mul_pos ha hε).le))
    have hI3 : (∫ q : Vec2, t3 q) ≤
        CΦ * (ε * Real.sqrt a)⁻¹ * Real.sqrt (a⁻¹ * ∫ x in Set.Ioc 0 a, ∫ q : Vec2, (Vn n x q - V0 x q) ^ 2) *
          Real.sqrt (∫ x in Set.Ioc 0 a, ∫ q : Vec2, G0 x q ^ 2) := by
      have hcs := Real.sqrt_le_sqrt (real_cauchy_schwarz3 hRdiff_mem htG_mem).2
      rw [Real.sqrt_sq (integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)),
        Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)] at hcs
      have hsq1 : (∫ q : Vec2, |Rne n q - Re q| ^ 2) ≤
          a⁻¹ * ∫ x in Set.Ioc 0 a, ∫ q : Vec2, (Vn n x q - V0 x q) ^ 2 := by
        have hswap_eq : (∫ q : Vec2, ∫ x in Set.Ioc 0 a, (Vn n x q - V0 x q) ^ 2) =
            ∫ x in Set.Ioc 0 a, ∫ q : Vec2, (Vn n x q - V0 x q) ^ 2 := by
          rw [← integral_prod_symm _ hVdiff_sq3, integral_prod _ hVdiff_sq3]
        rw [← hswap_eq, ← integral_const_mul]
        refine integral_mono_ae
          (by simpa only [Real.norm_eq_abs, sq_abs] using
            (memLp_two_iff_integrable_sq_norm hRdiff_mem.aestronglyMeasurable).mp hRdiff_mem)
          (hVdiff_sq3.integral_prod_right.const_mul a⁻¹) ?_
        filter_upwards [ae_slice_memLp_right3 hVn_mem3, hV0_slice_q] with q hq1 hq2
        rw [sq_abs]
        exact hR_diff_sq n q hq1 hq2
      have hsq2 : (∫ q : Vec2, Real.sqrt (∫ x in Set.Ioc 0 a, G0 x q ^ 2) ^ 2) =
          ∫ x in Set.Ioc 0 a, ∫ q : Vec2, G0 x q ^ 2 := by
        simp_rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
        rw [← integral_prod_symm _ hG0_sq, integral_prod _ hG0_sq]
      rw [hsq2] at hcs
      have hpull : (∫ q : Vec2, t3 q) = (CΦ * (ε * Real.sqrt a)⁻¹) *
          ∫ q : Vec2, |Rne n q - Re q| * Real.sqrt (∫ x in Set.Ioc 0 a, G0 x q ^ 2) := by
        rw [← integral_const_mul]; congr 1; funext q; dsimp only [t3]; ring
      rw [hpull, mul_assoc (CΦ * (ε * Real.sqrt a)⁻¹)]
      exact mul_le_mul_of_nonneg_left
        (hcs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsq1) (Real.sqrt_nonneg _)))
        (mul_nonneg hCΦ_nn (inv_nonneg.mpr (mul_pos hε (Real.sqrt_pos.mpr ha)).le))
    exact hint_le.trans (add_le_add (add_le_add hI1 hI2) hI3)
  have hRHS_neg := hRHS_tendsto.neg
  have hLHS_eq_neg : (fun n : ℕ => ∫ q : Vec2, ((Rne n q : ℝ) : ℂ) * fderiv ℝ Φ q e2) =
      fun n : ℕ => -(∫ q : Vec2, (((a * Rne n q)⁻¹ * (∫ x in Set.Ioc 0 a, Vn n x q * Gn n x q) : ℝ) : ℂ) * Φ q) :=
    funext hibp_n
  rw [hLHS_eq_neg] at hLHS_tendsto
  exact tendsto_nhds_unique hLHS_tendsto hRHS_neg

private lemma wg_gradient_average3 {a : ℝ} {V : ℝ → ℝ → ℝ}
    (ψ : WaveguideState3D a V) (hd : DiamagneticWaveguide ψ) :
    ∃ u : WaveguideState3D a V,
      (∀ r : Vec3, u.psi r =
        ((Real.sqrt (waveguideRhoBar a ψ.psi (r 1) (r 2)) : ℝ) : ℂ)) ∧
      wgGradient3 u ≤ wgGradient3 ψ := by
  obtain ⟨v, hv_psi, hv_grad⟩ := hd
  have ha : 0 < a := ψ.hLx
  have hv_norm (r : Vec3) : ‖v.psi r‖ = ‖ψ.psi r‖ := by
    rw [hv_psi r, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hv_real (r : Vec3) : v.psi r = ((‖v.psi r‖ : ℝ) : ℂ) := by
    rw [hv_norm, hv_psi]
  let μa : Measure ℝ := volume.restrict (Set.Ioc 0 a)
  let μ3 : Measure (ℝ × Vec2) := μa.prod volume
  haveI : IsFiniteMeasure μa := by constructor; simp [μa, Real.volume_Ioc]
  have hμa_real : μa.real Set.univ = a := by
    simp [μa, Measure.real, Real.volume_Ioc, ha.le]
  have hmp3 : MeasurePreserving (fun p : ℝ × Vec2 => xyz3 (p.1, p.2 0, p.2 1))
      μ3 (volume.restrict (waveguideDomain a)) := by
    have h1 : MeasurePreserving xyz3 (μa.prod planeMeasure3) (volume.restrict (waveguideDomain a)) := by
      simpa only [Set.mem_univ, and_true, Measure.restrict_univ, waveguideDomain, planeMeasure3, μa] using
        xyz_measure3 a Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
    have h2 : MeasurePreserving (fun p : ℝ × Vec2 => (p.1, toVec2Equiv3.symm p.2))
        μ3 (μa.prod planeMeasure3) :=
      (MeasurePreserving.id μa).prod toVec2Equiv_mp3.symm
    have hcomp := h1.comp h2
    have hfun : (xyz3 ∘ fun p : ℝ × Vec2 => (p.1, toVec2Equiv3.symm p.2)) =
        fun p : ℝ × Vec2 => xyz3 (p.1, p.2 0, p.2 1) := by
      funext p; simp [Function.comp_apply, toVec2Equiv3_symm_apply]
    exact hfun ▸ hcomp
  let inv3 : Vec3 → ℝ × Vec2 := fun r => (r 0, toVec23 (r 1, r 2))
  have hinv3_mp : MeasurePreserving inv3 (volume.restrict (waveguideDomain a)) μ3 := by
    have h1 : MeasurePreserving xyz3 (μa.prod planeMeasure3) (volume.restrict (waveguideDomain a)) := by
      simpa only [Set.mem_univ, and_true, Measure.restrict_univ, waveguideDomain, planeMeasure3, μa] using
        xyz_measure3 a Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
    let e3 : (ℝ × Vec2) ≃ᵐ Vec3 :=
      { toFun := fun p => xyz3 (p.1, p.2 0, p.2 1)
        invFun := inv3
        left_inv := fun p => by
          refine Prod.ext rfl ?_
          ext i; fin_cases i <;> rfl
        right_inv := fun r => by
          ext i; fin_cases i <;> rfl
        measurable_toFun := hmp3.measurable
        measurable_invFun := (EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).continuous.measurable.prodMk
          (toVec2_mp3.measurable.comp
            ((EuclideanSpace.proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ).continuous.measurable.prodMk
              (EuclideanSpace.proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).continuous.measurable)) }
    have hmp_e3 : MeasurePreserving e3 μ3 (volume.restrict (waveguideDomain a)) := hmp3
    exact hmp_e3.symm
  let V0 : ℝ → Vec2 → ℝ := fun x q => ‖v.psi (xyz3 (x, q 0, q 1))‖
  let G0 : Fin 3 → ℝ → Vec2 → ℝ := fun j x q => (v.grad (xyz3 (x, q 0, q 1)) j).re
  let R0 : Vec2 → ℝ := fun q => Real.sqrt (a⁻¹ * ∫ x in Set.Ioc 0 a, V0 x q ^ 2)
  have hR0_eq (y z : ℝ) :
      Real.sqrt (waveguideRhoBar a ψ.psi y z) = R0 (toVec23 (y, z)) := by
    dsimp only [R0, V0, waveguideRhoBar]
    rw [intervalIntegral.integral_of_le ha.le]
    congr 2; congr 1; funext x
    have hxyz : xyz3 (x, (toVec23 (y, z)) 0, (toVec23 (y, z)) 1) = WithLp.toLp 2 ![x, y, z] := by
      ext i; fin_cases i <;> rfl
    rw [hxyz, hv_norm]
  have hV0_mem : MemLp (fun p : ℝ × Vec2 => V0 p.1 p.2) 2 μ3 :=
    (v.memLp_psi.norm).comp_measurePreserving hmp3
  have hG0_mem (j : Fin 3) : MemLp (fun p : ℝ × Vec2 => G0 j p.1 p.2) 2 μ3 :=
    (Complex.reCLM.comp_memLp' (v.memLp_grad j)).comp_measurePreserving hmp3
  have hV0_sq : Integrable (fun p : ℝ × Vec2 => V0 p.1 p.2 ^ 2) μ3 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hV0_mem.aestronglyMeasurable).mp hV0_mem
  have hG0_sq (j : Fin 3) : Integrable (fun p : ℝ × Vec2 => G0 j p.1 p.2 ^ 2) μ3 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (hG0_mem j).aestronglyMeasurable).mp (hG0_mem j)
  have hV0_slice_q : ∀ᵐ q : Vec2 ∂volume, MemLp (fun x => V0 x q) 2 μa :=
    ae_slice_memLp_right3 hV0_mem
  have hG0_slice_q (j : Fin 3) : ∀ᵐ q : Vec2 ∂volume, MemLp (fun x => G0 j x q) 2 μa :=
    ae_slice_memLp_right3 (hG0_mem j)
  have hR0_meas : AEStronglyMeasurable R0 volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      ((aestronglyMeasurable_integral_prod_left3 hV0_sq.aestronglyMeasurable).const_mul a⁻¹)
  let gReal (j : Fin 3) (q : Vec2) : ℝ :=
    if R0 q = 0 then 0 else (a * R0 q)⁻¹ * ∫ x in Set.Ioc 0 a, V0 x q * G0 j x q
  have hgReal_meas (j : Fin 3) : AEStronglyMeasurable (gReal j) volume := by
    have hVG_m : AEStronglyMeasurable (fun q : Vec2 => ∫ x in Set.Ioc 0 a, V0 x q * G0 j x q) volume :=
      aestronglyMeasurable_integral_prod_left3 (hV0_mem.aestronglyMeasurable.mul (hG0_mem j).aestronglyMeasurable)
    have hq_m : AEStronglyMeasurable (fun q : Vec2 => (a * R0 q)⁻¹ * ∫ x in Set.Ioc 0 a, V0 x q * G0 j x q) volume :=
      (aestronglyMeasurable_inv_real3 (hR0_meas.const_mul a)).mul hVG_m
    have hite : Measurable (fun q : Vec2 =>
        if hR0_meas.mk R0 q = 0 then (0 : ℝ) else hq_m.mk _ q) :=
      Measurable.ite (measurableSet_eq_fun hR0_meas.measurable_mk measurable_const)
        measurable_const hq_m.measurable_mk
    refine hite.aestronglyMeasurable.congr ?_
    filter_upwards [hR0_meas.ae_eq_mk, hq_m.ae_eq_mk] with q hq1 hq2
    dsimp only [gReal]; rw [← hq1, ← hq2]
  have hgReal_sq_le (j : Fin 3) :
      ∀ᵐ q : Vec2 ∂volume, gReal j q ^ 2 ≤ a⁻¹ * ∫ x in Set.Ioc 0 a, G0 j x q ^ 2 := by
    filter_upwards [hV0_slice_q, hG0_slice_q j] with q hqV hqG
    dsimp only [gReal]
    by_cases h0 : R0 q = 0
    · rw [if_pos h0, zero_pow two_ne_zero]
      exact mul_nonneg (inv_nonneg.mpr ha.le) (integral_nonneg fun _ => sq_nonneg _)
    · rw [if_neg h0]
      have hcs := (real_cauchy_schwarz3 hqV hqG).2
      have hR0_sq : R0 q ^ 2 = a⁻¹ * ∫ x in Set.Ioc 0 a, V0 x q ^ 2 :=
        Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr ha.le) (integral_nonneg fun _ => sq_nonneg _))
      have hVeq : (∫ x in Set.Ioc 0 a, V0 x q ^ 2) = a * R0 q ^ 2 := by
        have := congrArg (a * ·) hR0_sq
        rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at this
        exact this.symm
      rw [hVeq] at hcs
      rw [mul_pow, inv_pow, mul_pow]
      have hden : 0 < a ^ 2 * R0 q ^ 2 := mul_pos (sq_pos_of_pos ha) (sq_pos_of_ne_zero h0)
      have hstep := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hden.le)
      refine hstep.trans_eq ?_
      dsimp only [μa]
      field_simp [ha.ne', h0]
  have hgReal_mem (j : Fin 3) : MemLp (gReal j) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm (hgReal_meas j)).mpr ?_
    refine Integrable.mono' ((hG0_sq j).integral_prod_right.const_mul a⁻¹)
      ((hgReal_meas j).norm.pow 2) ?_
    filter_upwards [hgReal_sq_le j] with q hq
    simp only [Real.norm_eq_abs, sq_abs, Real.norm_of_nonneg (sq_nonneg _)]
    exact hq
  let uPsi : Vec3 → ℂ := fun r => ((Real.sqrt (waveguideRhoBar a ψ.psi (r 1) (r 2)) : ℝ) : ℂ)
  let uGrad : Vec3 → Fin 3 → ℂ := fun r j =>
    if j = 0 then 0 else ((gReal j (toVec23 (r 1, r 2)) : ℝ) : ℂ)
  have huPsi_eq (r : Vec3) : uPsi r = ((R0 (inv3 r).2 : ℝ) : ℂ) := by
    dsimp only [uPsi, inv3]; rw [hR0_eq]
  have huPsi_meas : AEStronglyMeasurable uPsi (volume.restrict (waveguideDomain a)) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × Vec2 => ((R0 p.2 : ℝ) : ℂ)) μ3 :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hR0_meas.comp_snd
    exact (h1.comp_measurePreserving hinv3_mp).congr (Filter.Eventually.of_forall fun r => (huPsi_eq r).symm)
  have huPsi_norm (p : ℝ × Vec2) : ‖uPsi (xyz3 (p.1, p.2 0, p.2 1))‖ = R0 p.2 := by
    have hinv : (inv3 (xyz3 (p.1, p.2 0, p.2 1))).2 = p.2 := by ext i; fin_cases i <;> rfl
    have h1 : uPsi (xyz3 (p.1, p.2 0, p.2 1)) = ((R0 p.2 : ℝ) : ℂ) := by
      rw [huPsi_eq, hinv]
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hu_mem2 : MemLp uPsi 2 (volume.restrict (waveguideDomain a)) := by
    refine (memLp_two_iff_integrable_sq_norm huPsi_meas).mpr ?_
    rw [← hmp3.map_eq, integrable_map_measure (by rw [hmp3.map_eq]; exact huPsi_meas.norm.pow 2)
      hmp3.measurable.aemeasurable]
    have h1 : Integrable (fun p : ℝ × Vec2 => (1 : ℝ) * (R0 p.2) ^ 2) μ3 := by
      have hR2 : Integrable (fun q : Vec2 => R0 q ^ 2) volume := by
        refine (hV0_sq.integral_prod_right.const_mul a⁻¹).congr (Filter.Eventually.of_forall fun q => ?_)
        exact (Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr ha.le) (integral_nonneg fun _ => sq_nonneg _))).symm
      exact (integrable_const (1 : ℝ)).mul_prod hR2
    refine h1.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [Function.comp_apply, huPsi_norm, one_mul]
  have hu_mem4 : MemLp uPsi 4 (volume.restrict (waveguideDomain a)) := by
    have h4v : Integrable (fun p : ℝ × Vec2 => (V0 p.1 p.2 ^ 2) ^ 2) μ3 := by
      have h1 := int_comp_mp3 hmp3 (wg_four3 v)
      exact h1
    have hR4_le : ∀ᵐ q : Vec2 ∂volume, R0 q ^ 4 ≤ a⁻¹ * ∫ x in Set.Ioc 0 a, (V0 x q ^ 2) ^ 2 := by
      filter_upwards [hV0_sq.prod_left_ae, h4v.prod_left_ae] with q hq2 hq4
      have hsh := (shifted_square3 hq2 hq4 (R0 q ^ 2)).2
      rw [hμa_real] at hsh
      have hR2 : R0 q ^ 2 = a⁻¹ * ∫ x in Set.Ioc 0 a, V0 x q ^ 2 :=
        Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr ha.le) (integral_nonneg fun _ => sq_nonneg _))
      have hmul : a * R0 q ^ 2 = ∫ x in Set.Ioc 0 a, V0 x q ^ 2 := by
        rw [hR2, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
      have hnn : 0 ≤ ∫ x in Set.Ioc 0 a, (V0 x q ^ 2 - R0 q ^ 2) ^ 2 :=
        integral_nonneg fun _ => sq_nonneg _
      have hge : a * R0 q ^ 4 ≤ ∫ x in Set.Ioc 0 a, (V0 x q ^ 2) ^ 2 := by
        nlinarith [hsh, hmul, hnn]
      have := mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr ha.le)
      rwa [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul] at this
    have hR4_int : Integrable (fun q : Vec2 => R0 q ^ 4) volume := by
      refine Integrable.mono' (h4v.integral_prod_right.const_mul a⁻¹) (hR0_meas.pow 4) ?_
      filter_upwards [hR4_le] with q hq
      rw [Real.norm_of_nonneg (by positivity)]
      exact hq
    have h3_int : Integrable (fun p : ℝ × Vec2 => ‖uPsi (xyz3 (p.1, p.2 0, p.2 1))‖ ^ (4 : ℕ)) μ3 := by
      have h1 : Integrable (fun p : ℝ × Vec2 => (1 : ℝ) * R0 p.2 ^ 4) μ3 :=
        (integrable_const (1 : ℝ)).mul_prod hR4_int
      refine h1.congr (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      rw [huPsi_norm, one_mul]
    have hint : Integrable (fun r : Vec3 => ‖uPsi r‖ ^ (4 : ℕ))
        (volume.restrict (waveguideDomain a)) := by
      rw [← hmp3.map_eq, integrable_map_measure
        (by rw [hmp3.map_eq]; exact huPsi_meas.norm.pow 4)
        hmp3.measurable.aemeasurable]
      exact h3_int
    exact (integrable_norm_rpow_iff huPsi_meas (by norm_num) ENNReal.ofNat_ne_top).mp (by
      have h4 : (4 : ENNReal).toReal = ((4 : ℕ) : ℝ) := by norm_num
      rw [h4]; simpa only [Real.rpow_natCast] using hint)
  have hu_mem5 : MemLp uPsi 5 (volume.restrict (waveguideDomain a)) := by
    have h5v : Integrable (fun p : ℝ × Vec2 => (V0 p.1 p.2 ^ 2) ^ ((5 : ℝ) / 2)) μ3 :=
      int_comp_mp3 hmp3 (wg_five3 v)
    have hR5_le : ∀ᵐ q : Vec2 ∂volume,
        R0 q ^ 5 ≤ a⁻¹ * ∫ x in Set.Ioc 0 a, (V0 x q ^ 2) ^ ((5 : ℝ) / 2) := by
      filter_upwards [hV0_sq.prod_left_ae, h5v.prod_left_ae] with q hq2 hq5
      have hR2 : R0 q ^ 2 = a⁻¹ * ∫ x in Set.Ioc 0 a, V0 x q ^ 2 :=
        Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr ha.le) (integral_nonneg fun _ => sq_nonneg _))
      have hmul : a * R0 q ^ 2 = ∫ x in Set.Ioc 0 a, V0 x q ^ 2 := by
        rw [hR2, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
      have hnn : 0 ≤ ∫ x in Set.Ioc 0 a,
          ((V0 x q ^ 2) ^ ((5 : ℝ) / 2) - (R0 q ^ 2) ^ ((5 : ℝ) / 2) -
            (5 / 2 * (R0 q ^ 2) ^ ((3 : ℝ) / 2)) * (V0 x q ^ 2 - R0 q ^ 2)) :=
        integral_nonneg fun x => (wg_fifth_tangent3 (V0 x q ^ 2) (R0 q ^ 2) (sq_nonneg _) (sq_nonneg _)).1
      have hc1 : Integrable (fun _ : ℝ => (R0 q ^ 2) ^ ((5 : ℝ) / 2)) μa := integrable_const _
      have hc2 : Integrable (fun _ : ℝ => R0 q ^ 2) μa := integrable_const _
      have h12 : Integrable (fun x => (V0 x q ^ 2) ^ ((5 : ℝ) / 2) - (R0 q ^ 2) ^ ((5 : ℝ) / 2)) μa :=
        hq5.sub hc1
      have h3 : Integrable (fun x => (5 / 2 * (R0 q ^ 2) ^ ((3 : ℝ) / 2)) * (V0 x q ^ 2 - R0 q ^ 2)) μa :=
        (hq2.sub hc2).const_mul _
      rw [integral_sub h12 h3, integral_sub hq5 hc1, integral_const_mul, integral_sub hq2 hc2,
        integral_const, integral_const, smul_eq_mul, smul_eq_mul, hμa_real, hmul, sub_self,
        mul_zero, sub_zero, rpow_sq_five3 (Real.sqrt_nonneg _)] at hnn
      have hge : a * R0 q ^ 5 ≤ ∫ x in Set.Ioc 0 a, (V0 x q ^ 2) ^ ((5 : ℝ) / 2) := by linarith
      have := mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr ha.le)
      rwa [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul] at this
    have hR5_int : Integrable (fun q : Vec2 => R0 q ^ 5) volume := by
      refine Integrable.mono' (h5v.integral_prod_right.const_mul a⁻¹) (hR0_meas.pow 5) ?_
      filter_upwards [hR5_le] with q hq
      rw [Real.norm_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) 5)]
      exact hq
    have h3_int : Integrable (fun p : ℝ × Vec2 => ‖uPsi (xyz3 (p.1, p.2 0, p.2 1))‖ ^ (5 : ℕ)) μ3 := by
      have h1 : Integrable (fun p : ℝ × Vec2 => (1 : ℝ) * R0 p.2 ^ 5) μ3 :=
        (integrable_const (1 : ℝ)).mul_prod hR5_int
      refine h1.congr (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      rw [huPsi_norm, one_mul]
    have hint : Integrable (fun r : Vec3 => ‖uPsi r‖ ^ (5 : ℕ))
        (volume.restrict (waveguideDomain a)) := by
      rw [← hmp3.map_eq, integrable_map_measure
        (by rw [hmp3.map_eq]; exact huPsi_meas.norm.pow 5)
        hmp3.measurable.aemeasurable]
      exact h3_int
    exact (integrable_norm_rpow_iff huPsi_meas (by norm_num) ENNReal.ofNat_ne_top).mp (by
      have h5 : (5 : ENNReal).toReal = ((5 : ℕ) : ℝ) := by norm_num
      rw [h5]; simpa only [Real.rpow_natCast] using hint)
  have hu_intV : Integrable (fun r : Vec3 => V (r 1) (r 2) * ‖uPsi r‖ ^ 2)
      (volume.restrict (waveguideDomain a)) := by
    have hVv : Integrable (fun p : ℝ × Vec2 => V (p.2 0) (p.2 1) * V0 p.1 p.2 ^ 2) μ3 :=
      int_comp_mp3 hmp3 v.integrable_V
    have hV_eq (q : Vec2) :
        V (q 0) (q 1) * R0 q ^ 2 = a⁻¹ * ∫ x in Set.Ioc 0 a, V (q 0) (q 1) * V0 x q ^ 2 := by
      rw [integral_const_mul, Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr ha.le)
        (integral_nonneg fun _ => sq_nonneg _))]
      ring
    have hVq_int : Integrable (fun q : Vec2 => V (q 0) (q 1) * R0 q ^ 2) volume := by
      refine (hVv.integral_prod_right.const_mul a⁻¹).congr (Filter.Eventually.of_forall fun q => ?_)
      exact (hV_eq q).symm
    have h3_int : Integrable (fun p : ℝ × Vec2 => (1 : ℝ) * (V (p.2 0) (p.2 1) * R0 p.2 ^ 2)) μ3 :=
      (integrable_const (1 : ℝ)).mul_prod hVq_int
    rw [← hmp3.map_eq]
    have hsm : AEStronglyMeasurable (fun r : Vec3 => V (r 1) (r 2) * ‖uPsi r‖ ^ 2)
        (μ3.map (fun p : ℝ × Vec2 => xyz3 (p.1, p.2 0, p.2 1))) := by
      rw [hmp3.map_eq]
      have hcomp := (h3_int.aestronglyMeasurable).comp_measurePreserving hinv3_mp
      refine hcomp.congr (Filter.Eventually.of_forall fun r => ?_)
      simp only [Function.comp_apply, inv3, one_mul, huPsi_eq, Complex.norm_real, Real.norm_eq_abs,
        sq_abs]
      rfl
    rw [integrable_map_measure hsm hmp3.measurable.aemeasurable]
    refine h3_int.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [Function.comp_apply, huPsi_norm, one_mul]
    rfl
  have hu_memGrad (j : Fin 3) :
      MemLp (fun r => uGrad r j) 2 (volume.restrict (waveguideDomain a)) := by
    by_cases hj0 : j = 0
    · subst hj0
      have hzero : (fun r : Vec3 => uGrad r 0) = fun _ => (0 : ℂ) := by
        funext r; simp [uGrad]
      rw [hzero]; exact MemLp.zero
    · have hmeas : AEStronglyMeasurable (fun r : Vec3 => uGrad r j)
          (volume.restrict (waveguideDomain a)) := by
        have h1 : AEStronglyMeasurable (fun p : ℝ × Vec2 => ((gReal j p.2 : ℝ) : ℂ)) μ3 :=
          Complex.continuous_ofReal.comp_aestronglyMeasurable (hgReal_meas j).comp_snd
        refine (h1.comp_measurePreserving hinv3_mp).congr (Filter.Eventually.of_forall fun r => ?_)
        simp [uGrad, hj0, inv3]
      refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
      rw [← hmp3.map_eq, integrable_map_measure (by rw [hmp3.map_eq]; exact hmeas.norm.pow 2)
        hmp3.measurable.aemeasurable]
      have hg2 : Integrable (fun q : Vec2 => gReal j q ^ 2) volume := by
        simpa only [Real.norm_eq_abs, sq_abs] using
          (memLp_two_iff_integrable_sq_norm (hgReal_meas j)).mp (hgReal_mem j)
      refine ((integrable_const (1 : ℝ)).mul_prod hg2).congr (Filter.Eventually.of_forall fun p => ?_)
      have hto : toVec23 ((xyz3 (p.1, p.2 0, p.2 1)) 1, (xyz3 (p.1, p.2 0, p.2 1)) 2) = p.2 := by
        ext i; fin_cases i <;> rfl
      simp only [Function.comp_apply, uGrad, hj0, ite_false, hto, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, one_mul]
  have hu_weakDeriv : ∀ j : Fin 3, ∀ φ : Vec3 → ℂ,
      ContDiff ℝ 1 φ → (∃ R : ℝ, ∀ r : Vec3, R < (r 1) ^ 2 + (r 2) ^ 2 → φ r = 0) →
      (∀ r : Vec3, φ (r + a • EuclideanSpace.single 0 1) = φ r) →
      (∫ r in waveguideDomain a, uPsi r * fderiv ℝ φ r (EuclideanSpace.single j 1)) =
        -(∫ r in waveguideDomain a, uGrad r j * φ r) := by
    intro j φ hφ_cd ⟨Rφ, hφ_supp⟩ hφ_per
    let R0φ : ℝ := max Rφ 1
    have hR0φ_pos : 0 < R0φ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hφ_zero_far (r : Vec3) (hr : R0φ < (r 1) ^ 2 + (r 2) ^ 2) : φ r = 0 :=
      hφ_supp r (lt_of_le_of_lt (le_max_left _ _) hr)
    have hfdφ_zero_far (r : Vec3) (hr : R0φ < (r 1) ^ 2 + (r 2) ^ 2) : fderiv ℝ φ r = 0 := by
      have hopen : IsOpen {x : Vec3 | R0φ < (x 1) ^ 2 + (x 2) ^ 2} :=
        isOpen_lt continuous_const (((EuclideanSpace.proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ).continuous.pow 2).add
          ((EuclideanSpace.proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).continuous.pow 2))
      have hev : φ =ᶠ[𝓝 r] 0 := by
        filter_upwards [hopen.mem_nhds hr] with x hx
        exact hφ_zero_far x hx
      rw [hev.fderiv_eq]; simp
    -- Compactness bound on [0, a] × closedBall 0 (√R0φ + 1)
    let K3 : Set Vec3 := (fun p : ℝ × Vec2 => xyz3 (p.1, p.2 0, p.2 1)) ''
      (Set.Icc 0 a ×ˢ Metric.closedBall (0 : Vec2) (Real.sqrt R0φ + 1))
    have hxyz_cont : Continuous (fun p : ℝ × Vec2 => xyz3 (p.1, p.2 0, p.2 1)) := by
      let L3 : ℝ × Vec2 →L[ℝ] Vec3 :=
        ((ContinuousLinearMap.fst ℝ ℝ Vec2).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) +
        (((EuclideanSpace.proj (0 : Fin 2) : Vec2 →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Vec2)).smulRight
          (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) +
        (((EuclideanSpace.proj (1 : Fin 2) : Vec2 →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Vec2)).smulRight
          (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
      have heq : (fun p : ℝ × Vec2 => xyz3 (p.1, p.2 0, p.2 1)) = L3 := by
        funext p; ext i; fin_cases i <;> simp [L3, xyz3]
      rw [heq]; exact L3.continuous
    have hK3_comp : IsCompact K3 :=
      (isCompact_Icc.prod (isCompact_closedBall _ _)).image hxyz_cont
    obtain ⟨Mφ, hMφ⟩ := hK3_comp.exists_bound_of_continuousOn hφ_cd.continuous.continuousOn
    obtain ⟨Mdφ, hMdφ⟩ := hK3_comp.exists_bound_of_continuousOn
      ((contDiff_one_iff_fderiv.mp hφ_cd).2).continuousOn
    let Cφ : ℝ := max Mφ 0
    let Cdφ : ℝ := max Mdφ 0
    have hφ_bd (x : ℝ) (hx : x ∈ Set.Icc 0 a) (q : Vec2) :
        ‖φ (xyz3 (x, q 0, q 1))‖ ≤
          (Metric.closedBall (0 : Vec2) (Real.sqrt R0φ + 1)).indicator (fun _ => Cφ) q := by
      by_cases hq : q ∈ Metric.closedBall (0 : Vec2) (Real.sqrt R0φ + 1)
      · rw [Set.indicator_of_mem hq]
        exact (hMφ _ ⟨(x, q), ⟨hx, hq⟩, rfl⟩).trans (le_max_left _ _)
      · rw [Set.indicator_of_notMem hq]
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hq
        have hgt : R0φ < (xyz3 (x, q 0, q 1) 1) ^ 2 + (xyz3 (x, q 0, q 1) 2) ^ 2 := by
          have hsq : ‖q‖ ^ 2 = (q 0) ^ 2 + (q 1) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
          have h1 : Real.sqrt R0φ < ‖q‖ := by linarith
          have h2 : R0φ < ‖q‖ ^ 2 := by
            have := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
            rwa [Real.sq_sqrt hR0φ_pos.le] at this
          change R0φ < (q 0) ^ 2 + (q 1) ^ 2
          rwa [← hsq]
        rw [hφ_zero_far _ hgt, norm_zero]
    have hdφ_bd (x : ℝ) (hx : x ∈ Set.Icc 0 a) (q : Vec2) :
        ‖fderiv ℝ φ (xyz3 (x, q 0, q 1))‖ ≤
          (Metric.closedBall (0 : Vec2) (Real.sqrt R0φ + 1)).indicator (fun _ => Cdφ) q := by
      by_cases hq : q ∈ Metric.closedBall (0 : Vec2) (Real.sqrt R0φ + 1)
      · rw [Set.indicator_of_mem hq]
        exact (hMdφ _ ⟨(x, q), ⟨hx, hq⟩, rfl⟩).trans (le_max_left _ _)
      · rw [Set.indicator_of_notMem hq]
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hq
        have hgt : R0φ < (xyz3 (x, q 0, q 1) 1) ^ 2 + (xyz3 (x, q 0, q 1) 2) ^ 2 := by
          have hsq : ‖q‖ ^ 2 = (q 0) ^ 2 + (q 1) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
          have h1 : Real.sqrt R0φ < ‖q‖ := by linarith
          have h2 : R0φ < ‖q‖ ^ 2 := by
            have := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
            rwa [Real.sq_sqrt hR0φ_pos.le] at this
          change R0φ < (q 0) ^ 2 + (q 1) ^ 2
          rwa [← hsq]
        rw [hfdφ_zero_far _ hgt, norm_zero]
    have hdφ_mem : MemLp (fun p : ℝ × Vec2 =>
        ‖fderiv ℝ φ (xyz3 (p.1, p.2 0, p.2 1)) (EuclideanSpace.single j 1)‖) 2 μ3 := by
      have hcont : Continuous (fun p : ℝ × Vec2 =>
          ‖fderiv ℝ φ (xyz3 (p.1, p.2 0, p.2 1)) (EuclideanSpace.single j 1)‖) :=
        ((((contDiff_one_iff_fderiv.mp hφ_cd).2).clm_apply continuous_const).comp hxyz_cont).norm
      have hind : Integrable (fun q : Vec2 =>
          ((Metric.closedBall (0 : Vec2) (Real.sqrt R0φ + 1)).indicator (fun _ => Cdφ) q) ^ 2) volume := by
        have h1 : Integrable ((Metric.closedBall (0 : Vec2) (Real.sqrt R0φ + 1)).indicator (fun _ => Cdφ ^ 2)) volume :=
          (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
            measurableSet_closedBall
        refine h1.congr (Filter.Eventually.of_forall fun q => ?_)
        by_cases hq : q ∈ Metric.closedBall (0 : Vec2) (Real.sqrt R0φ + 1) <;> simp [hq]
      refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
      refine Integrable.mono' ((integrable_const (1 : ℝ)).mul_prod hind)
        (hcont.aestronglyMeasurable.norm.pow 2) ?_
      have hae_x : ∀ᵐ p : ℝ × Vec2 ∂μ3, p.1 ∈ Set.Icc 0 a := by
        have h1 : ∀ᵐ x ∂μa, x ∈ Set.Icc 0 a := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          exact Set.Ioc_subset_Icc_self hx
        exact Measure.quasiMeasurePreserving_fst.ae h1
      filter_upwards [hae_x] with p hp
      simp only [Real.norm_eq_abs, sq_abs, Real.norm_of_nonneg (sq_nonneg _), one_mul]
      have h1 : ‖fderiv ℝ φ (xyz3 (p.1, p.2 0, p.2 1)) (EuclideanSpace.single j 1)‖ ≤
          ‖fderiv ℝ φ (xyz3 (p.1, p.2 0, p.2 1))‖ * ‖(EuclideanSpace.single j (1 : ℝ) : Vec3)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have hej : ‖(EuclideanSpace.single j (1 : ℝ) : Vec3)‖ = 1 := by simp
      rw [hej, mul_one] at h1
      exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans (hdφ_bd p.1 hp p.2)) 2
    have hφ_mem : MemLp (fun p : ℝ × Vec2 => ‖φ (xyz3 (p.1, p.2 0, p.2 1))‖) 2 μ3 := by
      have hcont : Continuous (fun p : ℝ × Vec2 => ‖φ (xyz3 (p.1, p.2 0, p.2 1))‖) :=
        (hφ_cd.continuous.comp hxyz_cont).norm
      have hind : Integrable (fun q : Vec2 =>
          ((Metric.closedBall (0 : Vec2) (Real.sqrt R0φ + 1)).indicator (fun _ => Cφ) q) ^ 2) volume := by
        have h1 : Integrable ((Metric.closedBall (0 : Vec2) (Real.sqrt R0φ + 1)).indicator (fun _ => Cφ ^ 2)) volume :=
          (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
            measurableSet_closedBall
        refine h1.congr (Filter.Eventually.of_forall fun q => ?_)
        by_cases hq : q ∈ Metric.closedBall (0 : Vec2) (Real.sqrt R0φ + 1) <;> simp [hq]
      refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
      refine Integrable.mono' ((integrable_const (1 : ℝ)).mul_prod hind)
        (hcont.aestronglyMeasurable.norm.pow 2) ?_
      have hae_x : ∀ᵐ p : ℝ × Vec2 ∂μ3, p.1 ∈ Set.Icc 0 a :=
        Measure.quasiMeasurePreserving_fst.ae (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          exact Set.Ioc_subset_Icc_self hx)
      filter_upwards [hae_x] with p hp
      simp only [Real.norm_eq_abs, sq_abs, Real.norm_of_nonneg (sq_nonneg _), one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (hφ_bd p.1 hp p.2) 2
    have hL_int3 : Integrable (fun p : ℝ × Vec2 =>
        uPsi (xyz3 (p.1, p.2 0, p.2 1)) * fderiv ℝ φ (xyz3 (p.1, p.2 0, p.2 1)) (EuclideanSpace.single j 1)) μ3 := by
      have hu_n : MemLp (fun p : ℝ × Vec2 => ‖uPsi (xyz3 (p.1, p.2 0, p.2 1))‖) 2 μ3 :=
        (hu_mem2.norm).comp_measurePreserving hmp3
      refine Integrable.mono' (real_cauchy_schwarz3 hu_n hdφ_mem).1.abs
        ((huPsi_meas.comp_measurePreserving hmp3).mul
          ((((contDiff_one_iff_fderiv.mp hφ_cd).2).clm_apply continuous_const).comp hxyz_cont).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun p => ?_)
      rw [norm_mul]
      exact le_abs_self _
    have hR_int3 : Integrable (fun p : ℝ × Vec2 =>
        uGrad (xyz3 (p.1, p.2 0, p.2 1)) j * φ (xyz3 (p.1, p.2 0, p.2 1))) μ3 := by
      have hg_n : MemLp (fun p : ℝ × Vec2 => ‖uGrad (xyz3 (p.1, p.2 0, p.2 1)) j‖) 2 μ3 :=
        ((hu_memGrad j).norm).comp_measurePreserving hmp3
      refine Integrable.mono' (real_cauchy_schwarz3 hg_n hφ_mem).1.abs
        (((hu_memGrad j).aestronglyMeasurable.comp_measurePreserving hmp3).mul
          (hφ_cd.continuous.comp hxyz_cont).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun p => ?_)
      rw [norm_mul]
      exact le_abs_self _
    by_cases hj0 : j = 0
    · subst hj0
      have hR_zero : (∫ r in waveguideDomain a, uGrad r 0 * φ r) = 0 := by
        have : (fun r : Vec3 => uGrad r 0 * φ r) = fun _ => 0 := by funext r; simp [uGrad]
        rw [this, integral_zero]
      rw [hR_zero, neg_zero]
      rw [← hmp3.map_eq, integral_map hmp3.measurable.aemeasurable
        (by
          rw [hmp3.map_eq]
          exact huPsi_meas.mul (((contDiff_one_iff_fderiv.mp hφ_cd).2).clm_apply continuous_const).aestronglyMeasurable),
        integral_prod_symm _ hL_int3]
      have hinner (q : Vec2) :
          (∫ x in Set.Ioc 0 a, uPsi (xyz3 (x, q 0, q 1)) *
            fderiv ℝ φ (xyz3 (x, q 0, q 1)) (EuclideanSpace.single 0 1)) = 0 := by
        have hconst : (fun x : ℝ => uPsi (xyz3 (x, q 0, q 1)) *
            fderiv ℝ φ (xyz3 (x, q 0, q 1)) (EuclideanSpace.single 0 1)) =
            fun x => ((R0 q : ℝ) : ℂ) * fderiv ℝ φ (xyz3 (x, q 0, q 1)) (EuclideanSpace.single 0 1) := by
          funext x; congr 1
          have hinv : (inv3 (xyz3 (x, q 0, q 1))).2 = q := by ext i; fin_cases i <;> rfl
          rw [huPsi_eq, hinv]
        rw [hconst, integral_const_mul, ← intervalIntegral.integral_of_le ha.le]
        have hderiv (x : ℝ) : HasDerivAt (fun t : ℝ => φ (xyz3 (t, q 0, q 1)))
            (fderiv ℝ φ (xyz3 (x, q 0, q 1)) (EuclideanSpace.single 0 1)) x := by
          have hline : HasDerivAt (fun t : ℝ => xyz3 (t, q 0, q 1)) (EuclideanSpace.single 0 1) x := by
            have heq : (fun t : ℝ => xyz3 (t, q 0, q 1)) =
                fun t => xyz3 (0, q 0, q 1) + t • EuclideanSpace.single 0 1 := by
              funext t; ext i; fin_cases i <;> simp [xyz3]
            rw [heq]
            have h1 : HasDerivAt (fun t : ℝ => t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
                (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) x := by
              simpa only [one_smul] using (hasDerivAt_id' x).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
            exact h1.const_add (xyz3 (0, q 0, q 1))
          exact (hφ_cd.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt x hline
        have hcont : Continuous (fun x : ℝ => fderiv ℝ φ (xyz3 (x, q 0, q 1)) (EuclideanSpace.single 0 1)) :=
          ((((contDiff_one_iff_fderiv.mp hφ_cd).2).clm_apply continuous_const).comp
            (hxyz_cont.comp (continuous_id.prodMk continuous_const)))
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) (hcont.intervalIntegrable 0 a)]
        have hper : xyz3 (a, q 0, q 1) = xyz3 (0, q 0, q 1) + a • EuclideanSpace.single 0 1 := by
          ext i; fin_cases i <;> simp [xyz3]
        rw [hper, hφ_per, sub_self, mul_zero]
      dsimp only [μa]
      simp_rw [hinner]
      exact integral_zero _ _
    · have hj : j = 1 ∨ j = 2 := by
        fin_cases j
        · exact (hj0 rfl).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      let j2 : Fin 2 := if j = 1 then 0 else 1
      let e2 : Vec2 := EuclideanSpace.single j2 1
      let Φ : Vec2 → ℂ := fun q => ∫ x in Set.Ioc 0 a, φ (xyz3 (x, q 0, q 1))
      let lift2 : Vec2 →L[ℝ] Vec3 :=
        ((EuclideanSpace.proj (0 : Fin 2) : Vec2 →L[ℝ] ℝ).smulRight
          (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) +
        ((EuclideanSpace.proj (1 : Fin 2) : Vec2 →L[ℝ] ℝ).smulRight
          (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
      have hlift2 (x : ℝ) (q : Vec2) :
          xyz3 (x, q 0, q 1) = xyz3 (x, 0, 0) + lift2 q := by
        ext i; fin_cases i <;> simp [xyz3, lift2]
      have hlift2_e2 : lift2 e2 = EuclideanSpace.single j 1 := by
        rcases hj with rfl | rfl <;> (ext i; fin_cases i <;> simp [lift2, e2, j2])
      have hΦ_fderiv (q0 : Vec2) :
          HasFDerivAt Φ (∫ x in Set.Ioc 0 a, (fderiv ℝ φ (xyz3 (x, q0 0, q0 1))).comp lift2) q0 := by
        have hdiff (x : ℝ) (q : Vec2) :
            HasFDerivAt (fun p : Vec2 => φ (xyz3 (x, p 0, p 1)))
              ((fderiv ℝ φ (xyz3 (x, q 0, q 1))).comp lift2) q := by
          have hl : HasFDerivAt (fun p : Vec2 => xyz3 (x, p 0, p 1)) lift2 q := by
            have : (fun p : Vec2 => xyz3 (x, p 0, p 1)) = fun p => xyz3 (x, 0, 0) + lift2 p :=
              funext (hlift2 x)
            rw [this]
            convert (hasFDerivAt_const (xyz3 (x, 0, 0)) q).add lift2.hasFDerivAt using 1
            simp
          exact (hφ_cd.differentiable one_ne_zero _).hasFDerivAt.comp q hl
        have hF_meas (q : Vec2) : AEStronglyMeasurable (fun x => φ (xyz3 (x, q 0, q 1))) μa :=
          (hφ_cd.continuous.comp (hxyz_cont.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
        have hF_int : Integrable (fun x => φ (xyz3 (x, q0 0, q0 1))) μa :=
          (hφ_cd.continuous.comp (hxyz_cont.comp (continuous_id.prodMk continuous_const))).continuousOn.integrableOn_Icc.mono_set
            Set.Ioc_subset_Icc_self
        have hF'_meas : AEStronglyMeasurable
            (fun x => (fderiv ℝ φ (xyz3 (x, q0 0, q0 1))).comp lift2) μa := by
          have hcont : Continuous (fun x : ℝ => (fderiv ℝ φ (xyz3 (x, q0 0, q0 1))).comp lift2) :=
            (ContinuousLinearMap.compL ℝ Vec2 Vec3 ℂ |>.flip lift2).continuous.comp
              (((contDiff_one_iff_fderiv.mp hφ_cd).2).comp
                (hxyz_cont.comp (continuous_id.prodMk continuous_const)))
          exact hcont.aestronglyMeasurable
        refine hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds q0 zero_lt_one)
          (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas ?_
          (integrable_const (Cdφ * ‖lift2‖))
          (Filter.Eventually.of_forall fun x q _ => hdiff x q)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        intro q _
        have h1 := ContinuousLinearMap.opNorm_comp_le (fderiv ℝ φ (xyz3 (x, q 0, q 1))) lift2
        have h2 : ‖fderiv ℝ φ (xyz3 (x, q 0, q 1))‖ ≤ Cdφ := by
          have hb := hdφ_bd x (Set.Ioc_subset_Icc_self hx) q
          by_cases hmem : q ∈ Metric.closedBall (0 : Vec2) (Real.sqrt R0φ + 1)
          · rwa [Set.indicator_of_mem hmem] at hb
          · rw [Set.indicator_of_notMem hmem] at hb
            exact hb.trans (le_max_right _ _)
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
      have hΦ_cd : ContDiff ℝ 1 Φ := by
        rw [contDiff_one_iff_fderiv]
        refine ⟨fun q => (hΦ_fderiv q).differentiableAt, ?_⟩
        have hfeq : fderiv ℝ Φ = fun q => ∫ x in Set.Ioc 0 a, (fderiv ℝ φ (xyz3 (x, q 0, q 1))).comp lift2 :=
          funext fun q => (hΦ_fderiv q).fderiv
        rw [hfeq]
        refine continuous_of_dominated (bound := fun _ => Cdφ * ‖lift2‖) ?_ ?_ (integrable_const _) ?_
        · intro q
          have hcont : Continuous (fun x : ℝ => (fderiv ℝ φ (xyz3 (x, q 0, q 1))).comp lift2) :=
            (ContinuousLinearMap.compL ℝ Vec2 Vec3 ℂ |>.flip lift2).continuous.comp
              (((contDiff_one_iff_fderiv.mp hφ_cd).2).comp
                (hxyz_cont.comp (continuous_id.prodMk continuous_const)))
          exact hcont.aestronglyMeasurable
        · intro q
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          have h1 := ContinuousLinearMap.opNorm_comp_le (fderiv ℝ φ (xyz3 (x, q 0, q 1))) lift2
          have h2 : ‖fderiv ℝ φ (xyz3 (x, q 0, q 1))‖ ≤ Cdφ := by
            have hb := hdφ_bd x (Set.Ioc_subset_Icc_self hx) q
            by_cases hmem : q ∈ Metric.closedBall (0 : Vec2) (Real.sqrt R0φ + 1)
            · rwa [Set.indicator_of_mem hmem] at hb
            · rw [Set.indicator_of_notMem hmem] at hb
              exact hb.trans (le_max_right _ _)
          exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
        · filter_upwards with x
          exact (ContinuousLinearMap.compL ℝ Vec2 Vec3 ℂ |>.flip lift2).continuous.comp
            (((contDiff_one_iff_fderiv.mp hφ_cd).2).comp
              (hxyz_cont.comp (continuous_const.prodMk continuous_id)))
      have hΦ_supp : HasCompactSupport Φ := by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : Vec2) (Real.sqrt R0φ + 1)) fun q hq => ?_
        by_contra hnot
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
        have hgt : R0φ < (q 0) ^ 2 + (q 1) ^ 2 := by
          have hsq : ‖q‖ ^ 2 = (q 0) ^ 2 + (q 1) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
          have h1 : Real.sqrt R0φ < ‖q‖ := by linarith
          have h2 : R0φ < ‖q‖ ^ 2 := by
            have := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
            rwa [Real.sq_sqrt hR0φ_pos.le] at this
          rwa [← hsq]
        have hzero : Φ q = 0 := by
          have : (fun x : ℝ => φ (xyz3 (x, q 0, q 1))) = fun _ => 0 := by
            funext x; exact hφ_zero_far _ hgt
          change (∫ x in Set.Ioc 0 a, φ (xyz3 (x, q 0, q 1))) = 0
          rw [this, integral_zero]
        exact hq hzero
      have hΦ_deriv_eq (q : Vec2) :
          fderiv ℝ Φ q e2 = ∫ x in Set.Ioc 0 a, fderiv ℝ φ (xyz3 (x, q 0, q 1)) (EuclideanSpace.single j 1) := by
        rw [(hΦ_fderiv q).fderiv]
        have hint : Integrable (fun x : ℝ => (fderiv ℝ φ (xyz3 (x, q 0, q 1))).comp lift2) μa :=
          ((ContinuousLinearMap.compL ℝ Vec2 Vec3 ℂ |>.flip lift2).continuous.comp
            (((contDiff_one_iff_fderiv.mp hφ_cd).2).comp
              (hxyz_cont.comp (continuous_id.prodMk continuous_const)))).continuousOn.integrableOn_Icc.mono_set
            Set.Ioc_subset_Icc_self
        have happ := (ContinuousLinearMap.apply ℝ ℂ e2).integral_comp_comm hint
        change (ContinuousLinearMap.apply ℝ ℂ e2) (∫ x in Set.Ioc 0 a, (fderiv ℝ φ (xyz3 (x, q 0, q 1))).comp lift2) = _
        rw [← happ]
        congr 1; funext x
        simp [hlift2_e2]
      -- Pass ε_k = 1 / (k + 1) → 0⁺ in wg_ibp_eps3
      let eps (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
      let Rek (k : ℕ) (q : Vec2) : ℝ := Real.sqrt (a⁻¹ * (∫ x in Set.Ioc 0 a, V0 x q ^ 2) + eps k ^ 2)
      have heps_pos (k : ℕ) : 0 < eps k := by positivity
      have heps_le1 (k : ℕ) : eps k ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
      have heps_lim : Tendsto eps atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hibp_k (k : ℕ) :
          (∫ q : Vec2, ((Rek k q : ℝ) : ℂ) * fderiv ℝ Φ q e2) =
            -(∫ q : Vec2, (((a * Rek k q)⁻¹ * (∫ x in Set.Ioc 0 a, V0 x q * G0 j x q) : ℝ) : ℂ) * Φ q) :=
        wg_ibp_eps3 v hv_real j hj Φ hΦ_cd hΦ_supp (heps_pos k)
      have hLHS_lim : Tendsto (fun k : ℕ => ∫ q : Vec2, ((Rek k q : ℝ) : ℂ) * fderiv ℝ Φ q e2)
          atTop (nhds (∫ q : Vec2, ((R0 q : ℝ) : ℂ) * fderiv ℝ Φ q e2)) := by
        have hdΦ_mem2 : MemLp (fun q : Vec2 => ‖fderiv ℝ Φ q e2‖) 2 volume := by
          have hcd : Continuous (fun q : Vec2 => ‖fderiv ℝ Φ q e2‖) :=
            (((contDiff_one_iff_fderiv.mp hΦ_cd).2).clm_apply (continuous_const (y := e2))).norm
          have hsupp : HasCompactSupport (fun q : Vec2 => ‖fderiv ℝ Φ q e2‖) := by
            refine HasCompactSupport.of_support_subset_isCompact hΦ_supp.isCompact fun q hq => ?_
            by_contra hnot
            have hopen : IsOpen (tsupport Φ)ᶜ := (isClosed_tsupport Φ).isOpen_compl
            have hev : Φ =ᶠ[𝓝 q] 0 := by
              filter_upwards [hopen.mem_nhds hnot] with y hy
              by_contra hne; exact hy (subset_tsupport Φ hne)
            exact hq (by simp [hev.fderiv_eq])
          have hsupp2 : HasCompactSupport ((fun x : ℝ => x ^ 2) ∘ fun q : Vec2 => ‖fderiv ℝ Φ q e2‖) :=
            hsupp.comp_left (by norm_num)
          have h2 : Integrable (fun q : Vec2 => ‖fderiv ℝ Φ q e2‖ ^ 2) volume :=
            (hcd.pow 2).integrable_of_hasCompactSupport hsupp2
          exact (memLp_two_iff_integrable_sq_norm hcd.aestronglyMeasurable).mpr
            (by simpa only [Real.norm_eq_abs, sq_abs] using h2)
        have hR0_mem2 : MemLp R0 2 volume := by
          refine (memLp_two_iff_integrable_sq_norm hR0_meas).mpr ?_
          refine (hV0_sq.integral_prod_right.const_mul a⁻¹).congr (Filter.Eventually.of_forall fun q => ?_)
          dsimp only [μa, R0]
          simp only [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr ha.le)
            (integral_nonneg fun _ => sq_nonneg _))]
        have hdΦ_int1 : Integrable (fun q : Vec2 => ‖fderiv ℝ Φ q e2‖) volume := by
          have hcd : Continuous (fun q : Vec2 => ‖fderiv ℝ Φ q e2‖) :=
            (((contDiff_one_iff_fderiv.mp hΦ_cd).2).clm_apply (continuous_const (y := e2))).norm
          have hsupp : HasCompactSupport (fun q : Vec2 => ‖fderiv ℝ Φ q e2‖) := by
            refine HasCompactSupport.of_support_subset_isCompact hΦ_supp.isCompact fun q hq => ?_
            by_contra hnot
            have hopen : IsOpen (tsupport Φ)ᶜ := (isClosed_tsupport Φ).isOpen_compl
            have hev : Φ =ᶠ[𝓝 q] 0 := by
              filter_upwards [hopen.mem_nhds hnot] with y hy
              by_contra hne; exact hy (subset_tsupport Φ hne)
            exact hq (by simp [hev.fderiv_eq])
          exact hcd.integrable_of_hasCompactSupport hsupp
        have hbound_int : Integrable (fun q : Vec2 => (R0 q + 1) * ‖fderiv ℝ Φ q e2‖) volume := by
          refine ((real_cauchy_schwarz3 hR0_mem2 hdΦ_mem2).1.add hdΦ_int1).congr
            (Filter.Eventually.of_forall fun q => by dsimp only [Pi.add_apply]; ring)
        refine tendsto_integral_of_dominated_convergence (bound := fun q => (R0 q + 1) * ‖fderiv ℝ Φ q e2‖)
          (fun k => (Complex.continuous_ofReal.comp_aestronglyMeasurable
            (Real.continuous_sqrt.comp_aestronglyMeasurable
              (((aestronglyMeasurable_integral_prod_left3 hV0_sq.aestronglyMeasurable).const_mul a⁻¹).add aestronglyMeasurable_const))).mul
            (((contDiff_one_iff_fderiv.mp hΦ_cd).2).clm_apply continuous_const).aestronglyMeasurable)
          hbound_int (fun k => Filter.Eventually.of_forall fun q => ?_)
          (Filter.Eventually.of_forall fun q => ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
          have hle : Rek k q ≤ R0 q + 1 := by
            have hsq : Rek k q ^ 2 ≤ (R0 q + 1) ^ 2 := by
              rw [Real.sq_sqrt (add_nonneg (mul_nonneg (inv_nonneg.mpr ha.le) (integral_nonneg fun x => sq_nonneg (V0 x q))) (sq_nonneg (eps k)))]
              have h0 := Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr ha.le) (integral_nonneg (μ := μa) fun x => sq_nonneg (V0 x q)))
              have he1 : eps k ^ 2 ≤ 1 := by nlinarith [heps_pos k, heps_le1 k]
              nlinarith [h0, Real.sqrt_nonneg (a⁻¹ * ∫ x in Set.Ioc 0 a, V0 x q ^ 2)]
            nlinarith [Real.sqrt_nonneg (a⁻¹ * (∫ x in Set.Ioc 0 a, V0 x q ^ 2) + eps k ^ 2),
              Real.sqrt_nonneg (a⁻¹ * ∫ x in Set.Ioc 0 a, V0 x q ^ 2)]
          exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
        · have ht : Tendsto (fun k => Rek k q) atTop (nhds (R0 q)) := by
            have h1 : Tendsto (fun k => a⁻¹ * (∫ x in Set.Ioc 0 a, V0 x q ^ 2) + eps k ^ 2)
                atTop (nhds (a⁻¹ * (∫ x in Set.Ioc 0 a, V0 x q ^ 2) + 0 ^ 2)) :=
              tendsto_const_nhds.add (heps_lim.pow 2)
            rw [zero_pow two_ne_zero, add_zero] at h1
            exact (Real.continuous_sqrt.continuousAt.tendsto).comp h1
          exact ((Complex.continuous_ofReal.continuousAt.tendsto).comp ht).mul tendsto_const_nhds
      have hRHS_lim : Tendsto (fun k : ℕ =>
            ∫ q : Vec2, (((a * Rek k q)⁻¹ * (∫ x in Set.Ioc 0 a, V0 x q * G0 j x q) : ℝ) : ℂ) * Φ q)
          atTop (nhds (∫ q : Vec2, ((gReal j q : ℝ) : ℂ) * Φ q)) := by
        have hΦ_mem2 : MemLp (fun q : Vec2 => ‖Φ q‖) 2 volume := by
          have hsupp2 : HasCompactSupport ((fun x : ℝ => x ^ 2) ∘ fun q : Vec2 => ‖Φ q‖) :=
            hΦ_supp.norm.comp_left (by norm_num)
          have h2 : Integrable (fun q : Vec2 => ‖Φ q‖ ^ 2) volume :=
            (hΦ_cd.continuous.norm.pow 2).integrable_of_hasCompactSupport hsupp2
          exact (memLp_two_iff_integrable_sq_norm hΦ_cd.continuous.norm.aestronglyMeasurable).mpr
            (by simpa only [Real.norm_eq_abs, sq_abs] using h2)
        have htG_mem2 : MemLp (fun q : Vec2 => Real.sqrt (∫ x in Set.Ioc 0 a, G0 j x q ^ 2)) 2 volume := by
          have hm := Real.continuous_sqrt.comp_aestronglyMeasurable
            (aestronglyMeasurable_integral_prod_left3 (hG0_sq j).aestronglyMeasurable)
          refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
          refine (hG0_sq j).integral_prod_right.congr (Filter.Eventually.of_forall fun q => ?_)
          simp only [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
        have hbound_int : Integrable (fun q : Vec2 =>
            (Real.sqrt a)⁻¹ * Real.sqrt (∫ x in Set.Ioc 0 a, G0 j x q ^ 2) * ‖Φ q‖) volume := by
          refine ((real_cauchy_schwarz3 htG_mem2 hΦ_mem2).1.const_mul (Real.sqrt a)⁻¹).congr
            (Filter.Eventually.of_forall fun q => by ring)
        refine tendsto_integral_of_dominated_convergence
          (bound := fun q => (Real.sqrt a)⁻¹ * Real.sqrt (∫ x in Set.Ioc 0 a, G0 j x q ^ 2) * ‖Φ q‖)
          (fun k => (Complex.continuous_ofReal.comp_aestronglyMeasurable
            ((aestronglyMeasurable_inv_real3 ((Real.continuous_sqrt.comp_aestronglyMeasurable
              (((aestronglyMeasurable_integral_prod_left3 hV0_sq.aestronglyMeasurable).const_mul a⁻¹).add aestronglyMeasurable_const)).const_mul a)).mul
              (aestronglyMeasurable_integral_prod_left3 (hV0_mem.aestronglyMeasurable.mul (hG0_mem j).aestronglyMeasurable)))).mul
            hΦ_cd.continuous.aestronglyMeasurable)
          hbound_int (fun k => ?_) ?_
        · filter_upwards [hV0_slice_q, hG0_slice_q j] with q hqV hqG
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hRp : 0 < Rek k q := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos
            (mul_nonneg (inv_nonneg.mpr ha.le) (integral_nonneg fun x => sq_nonneg (V0 x q)))
            (sq_pos_of_pos (heps_pos k)))
          have hcs := (real_cauchy_schwarz3 hqV hqG).2
          have hVle : (∫ x in Set.Ioc 0 a, V0 x q ^ 2) ≤ a * Rek k q ^ 2 := by
            have hsq := Real.sq_sqrt (add_nonneg
              (mul_nonneg (inv_nonneg.mpr ha.le) (integral_nonneg (μ := μa) fun x => sq_nonneg (V0 x q)))
              (sq_nonneg (eps k)))
            change Rek k q ^ 2 = _ at hsq
            have hmul := congrArg (a * ·) hsq
            simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at hmul
            nlinarith [mul_nonneg ha.le (sq_nonneg (eps k))]
          have hrt := Real.sqrt_le_sqrt (hcs.trans (mul_le_mul_of_nonneg_right hVle (integral_nonneg fun _ => sq_nonneg _)))
          rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity), Real.sqrt_mul ha.le, Real.sqrt_sq hRp.le] at hrt
          rw [abs_mul, abs_of_pos (inv_pos.mpr (mul_pos ha hRp))]
          have h1 : (a * Rek k q)⁻¹ * |∫ x in Set.Ioc 0 a, V0 x q * G0 j x q| ≤
              (Real.sqrt a)⁻¹ * Real.sqrt (∫ x in Set.Ioc 0 a, G0 j x q ^ 2) := by
            have hs := mul_le_mul_of_nonneg_left hrt (inv_nonneg.mpr (mul_pos ha hRp).le)
            refine hs.trans_eq ?_
            have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
            have hsne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
            dsimp only [μa]; field_simp [hRp.ne', ha.ne', hsne]; rw [hsqa]
          exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        · filter_upwards [hV0_slice_q, hG0_slice_q j] with q hqV hqG
          by_cases h0 : R0 q = 0
          · have hV0z : (∫ x in Set.Ioc 0 a, V0 x q ^ 2) = 0 := by
              have hsq := Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr ha.le) (integral_nonneg (μ := μa) fun x => sq_nonneg (V0 x q)))
              change R0 q ^ 2 = _ at hsq
              rw [h0, zero_pow two_ne_zero] at hsq
              exact (mul_eq_zero.mp hsq.symm).resolve_left (inv_ne_zero ha.ne')
            have hVGz : (∫ x in Set.Ioc 0 a, V0 x q * G0 j x q) = 0 := by
              have hcs := (real_cauchy_schwarz3 hqV hqG).2
              rw [hV0z, zero_mul] at hcs
              exact sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
            have hg0 : gReal j q = 0 := by simp [gReal, h0]
            simp only [hVGz, mul_zero, hg0, Complex.ofReal_zero, zero_mul]
            exact tendsto_const_nhds
          · have ht : Tendsto (fun k => Rek k q) atTop (nhds (R0 q)) := by
              have h1 : Tendsto (fun k => a⁻¹ * (∫ x in Set.Ioc 0 a, V0 x q ^ 2) + eps k ^ 2)
                  atTop (nhds (a⁻¹ * (∫ x in Set.Ioc 0 a, V0 x q ^ 2) + 0 ^ 2)) :=
                tendsto_const_nhds.add (heps_lim.pow 2)
              rw [zero_pow two_ne_zero, add_zero] at h1
              exact (Real.continuous_sqrt.continuousAt.tendsto).comp h1
            have hinv : Tendsto (fun k => (a * Rek k q)⁻¹) atTop (nhds (a * R0 q)⁻¹) :=
              (ht.const_mul a).inv₀ (mul_ne_zero ha.ne' h0)
            have hg_eq : gReal j q = (a * R0 q)⁻¹ * ∫ x in Set.Ioc 0 a, V0 x q * G0 j x q := by
              simp [gReal, h0]
            rw [hg_eq]
            exact ((Complex.continuous_ofReal.continuousAt.tendsto).comp
              (hinv.mul_const _)).mul tendsto_const_nhds
      have hibp_0 : (∫ q : Vec2, ((R0 q : ℝ) : ℂ) * fderiv ℝ Φ q e2) =
          -(∫ q : Vec2, ((gReal j q : ℝ) : ℂ) * Φ q) := by
        have heq_fn : (fun k : ℕ => ∫ q : Vec2, ((Rek k q : ℝ) : ℂ) * fderiv ℝ Φ q e2) =
            fun k : ℕ => -(∫ q : Vec2, (((a * Rek k q)⁻¹ * (∫ x in Set.Ioc 0 a, V0 x q * G0 j x q) : ℝ) : ℂ) * Φ q) :=
          funext hibp_k
        rw [heq_fn] at hLHS_lim
        exact tendsto_nhds_unique hLHS_lim hRHS_lim.neg
      -- Rewrite both sides of hibp_0 as 3D waveguide integrals via hmp3 + Fubini
      have hL3_eq : (∫ r in waveguideDomain a, uPsi r * fderiv ℝ φ r (EuclideanSpace.single j 1)) =
          ∫ q : Vec2, ((R0 q : ℝ) : ℂ) * fderiv ℝ Φ q e2 := by
        rw [← hmp3.map_eq, integral_map hmp3.measurable.aemeasurable
          (by
            rw [hmp3.map_eq]
            exact huPsi_meas.mul (((contDiff_one_iff_fderiv.mp hφ_cd).2).clm_apply continuous_const).aestronglyMeasurable),
          integral_prod_symm _ hL_int3]
        congr 1; funext q
        rw [hΦ_deriv_eq q, ← integral_const_mul]
        congr 1; funext x
        congr 1
        have hinv : (inv3 (xyz3 (x, q 0, q 1))).2 = q := by ext i; fin_cases i <;> rfl
        rw [huPsi_eq, hinv]
      have hR3_eq : (∫ r in waveguideDomain a, uGrad r j * φ r) =
          ∫ q : Vec2, ((gReal j q : ℝ) : ℂ) * Φ q := by
        rw [← hmp3.map_eq, integral_map hmp3.measurable.aemeasurable
          (by
            rw [hmp3.map_eq]
            exact (hu_memGrad j).aestronglyMeasurable.mul hφ_cd.continuous.aestronglyMeasurable),
          integral_prod_symm _ hR_int3]
        congr 1; funext q
        change (∫ x in Set.Ioc 0 a, uGrad (xyz3 (x, q 0, q 1)) j * φ (xyz3 (x, q 0, q 1))) =
          ((gReal j q : ℝ) : ℂ) * ∫ x in Set.Ioc 0 a, φ (xyz3 (x, q 0, q 1))
        rw [← integral_const_mul]
        congr 1; funext x
        have hto : toVec23 ((xyz3 (x, q 0, q 1)) 1, (xyz3 (x, q 0, q 1)) 2) = q := by
          ext i; fin_cases i <;> rfl
        simp [uGrad, hj0, hto]
      rw [hL3_eq, hR3_eq, hibp_0]
  let u : WaveguideState3D a V :=
    { psi := uPsi
      grad := uGrad
      hLx := ψ.hLx
      hV_nonneg := ψ.hV_nonneg
      periodic_x := fun r => by
        dsimp only [uPsi]
        have h1 : (r + a • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 1 = r 1 := by simp
        have h2 : (r + a • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 2 = r 2 := by simp
        rw [h1, h2]
      memLp_psi := hu_mem2
      memLp_grad := hu_memGrad
      weakDeriv := hu_weakDeriv
      memLp_four := hu_mem4
      memLp_five := hu_mem5
      integrable_V := hu_intV }
  refine ⟨u, fun _ => rfl, ?_⟩
  -- Prove wgGradient3 u ≤ wgGradient3 ψ component-by-component
  have hcomp_le (j : Fin 3) :
      (∫ r in waveguideDomain a, ‖u.grad r j‖ ^ 2) ≤
        ∫ r in waveguideDomain a, ‖ψ.grad r j‖ ^ 2 := by
    have hv_le_ψ : (∫ r in waveguideDomain a, ‖v.grad r j‖ ^ 2) ≤
        ∫ r in waveguideDomain a, ‖ψ.grad r j‖ ^ 2 := by
      refine integral_mono_ae
        ((memLp_two_iff_integrable_sq_norm (v.memLp_grad j).aestronglyMeasurable).mp (v.memLp_grad j))
        ((memLp_two_iff_integrable_sq_norm (ψ.memLp_grad j).aestronglyMeasurable).mp (ψ.memLp_grad j)) ?_
      filter_upwards [hv_grad j] with r hr
      exact pow_le_pow_left₀ (norm_nonneg _) hr 2
    by_cases hj0 : j = 0
    · subst hj0
      have hz : (∫ r in waveguideDomain a, ‖u.grad r 0‖ ^ 2) = 0 := by
        have : (fun r : Vec3 => ‖u.grad r 0‖ ^ 2) = fun _ => 0 := by funext r; simp [u, uGrad]
        rw [this, integral_zero]
      rw [hz]; exact integral_nonneg fun _ => sq_nonneg _
    · have hu_eq : (∫ r in waveguideDomain a, ‖u.grad r j‖ ^ 2) =
          a * ∫ q : Vec2, gReal j q ^ 2 := by
        have hi : Integrable (fun r : Vec3 => ‖u.grad r j‖ ^ 2) (volume.restrict (waveguideDomain a)) :=
          (memLp_two_iff_integrable_sq_norm (hu_memGrad j).aestronglyMeasurable).mp (hu_memGrad j)
        rw [← hmp3.map_eq, integral_map hmp3.measurable.aemeasurable
          (by rw [hmp3.map_eq]; exact hi.aestronglyMeasurable)]
        change (∫ p : ℝ × Vec2, ((fun r : Vec3 => ‖u.grad r j‖ ^ 2) ∘
          fun p : ℝ × Vec2 => xyz3 (p.1, p.2 0, p.2 1)) p ∂μ3) = a * ∫ q : Vec2, gReal j q ^ 2
        rw [integral_prod_symm _ (int_comp_mp3 hmp3 hi)]
        simp only [Function.comp_apply]
        dsimp only [μa]
        have hinner (q : Vec2) :
            (∫ x in Set.Ioc 0 a, ‖u.grad (xyz3 (x, q 0, q 1)) j‖ ^ 2) = a * gReal j q ^ 2 := by
          have hc : (fun x : ℝ => ‖u.grad (xyz3 (x, q 0, q 1)) j‖ ^ 2) = fun _ => gReal j q ^ 2 := by
            funext x
            have hto : toVec23 ((xyz3 (x, q 0, q 1)) 1, (xyz3 (x, q 0, q 1)) 2) = q := by
              ext i; fin_cases i <;> rfl
            simp [u, uGrad, hj0, hto]
          rw [hc, integral_const, smul_eq_mul, hμa_real]
        simp_rw [hinner]
        rw [integral_const_mul]
      have hu_le_G0 : a * (∫ q : Vec2, gReal j q ^ 2) ≤
          ∫ r in waveguideDomain a, ‖v.grad r j‖ ^ 2 := by
        have hG0_eq : (∫ q : Vec2, ∫ x in Set.Ioc 0 a, G0 j x q ^ 2) ≤
            ∫ r in waveguideDomain a, ‖v.grad r j‖ ^ 2 := by
          have hi := (memLp_two_iff_integrable_sq_norm (v.memLp_grad j).aestronglyMeasurable).mp (v.memLp_grad j)
          rw [← integral_prod_symm _ (hG0_sq j), ← hmp3.map_eq,
            integral_map hmp3.measurable.aemeasurable
              (by rw [hmp3.map_eq]; exact hi.aestronglyMeasurable)]
          refine integral_mono (hG0_sq j) (int_comp_mp3 hmp3 hi) fun p => ?_
          have hre := Complex.abs_re_le_norm (v.grad (xyz3 (p.1, p.2 0, p.2 1)) j)
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hre 2
        have hq_le : (∫ q : Vec2, gReal j q ^ 2) ≤
            a⁻¹ * ∫ q : Vec2, ∫ x in Set.Ioc 0 a, G0 j x q ^ 2 := by
          rw [← integral_const_mul]
          refine integral_mono_ae
            (by simpa only [Real.norm_eq_abs, sq_abs] using
              (memLp_two_iff_integrable_sq_norm (hgReal_meas j)).mp (hgReal_mem j))
            ((hG0_sq j).integral_prod_right.const_mul a⁻¹) (hgReal_sq_le j)
        have hmul := mul_le_mul_of_nonneg_left hq_le ha.le
        rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at hmul
        exact hmul.trans hG0_eq
      exact (hu_eq ▸ hu_le_G0).trans hv_le_ψ
  unfold wgGradient3
  linarith [hcomp_le 0, hcomp_le 1, hcomp_le 2]

private lemma wg_average3 {Lx : ℝ} {V : ℝ → ℝ → ℝ}
    (ψ : WaveguideState3D Lx V) (hd : DiamagneticWaveguide ψ) :
    ∃ u : WaveguideState3D Lx V,
      (∀ r : Vec3, u.psi r =
        ((Real.sqrt (waveguideRhoBar Lx ψ.psi (r 1) (r 2)) : ℝ) : ℂ)) ∧
      wgGradient3 u ≤ wgGradient3 ψ ∧
      wgPotential3 u = wgPotential3 ψ ∧
      wgFourth3 u ≤ wgFourth3 ψ ∧
      wgFifth3 u ≤ wgFifth3 ψ ∧
      ((¬ ∀ᵐ r ∂(volume.restrict (waveguideDomain Lx)),
        ‖ψ.psi r‖ ^ 2 = waveguideRhoBar Lx ψ.psi (r 1) (r 2)) →
        wgFifth3 u < wgFifth3 ψ) := by
  obtain ⟨u, hu, hk⟩ := wg_gradient_average3 ψ hd
  have h4 := wg_tangent3 ψ u hu (fun x => x ^ 2) (fun b => 2 * b)
    (fun w => wg_four3 w) (by
      intro x b _ _
      have he : x ^ 2 - b ^ 2 - 2 * b * (x - b) = (x - b) ^ 2 := by ring
      rw [he]
      exact ⟨sq_nonneg _, fun h => by nlinarith only [h]⟩)
  have h5 := wg_tangent3 ψ u hu
    (fun x => x ^ ((5 : ℝ) / 2))
    (fun b => 5 / 2 * b ^ ((3 : ℝ) / 2))
    (fun w => wg_five3 w) wg_fifth_tangent3
  refine ⟨u, hu, hk, wg_potential_eq3 ψ u hu, h4.1, h5.1, ?_⟩
  intro hne
  exact lt_of_le_of_ne h5.1 (fun he => hne (h5.2 he))

private lemma wg_energy3 (P : PhysicalParams) (hgamma : 0 < P.gammaQF)
    (hsub : alphaEff P ≤ 0) {Lx : ℝ} {V : ℝ → ℝ → ℝ}
    (ψ : WaveguideState3D Lx V) (hd : DiamagneticWaveguide ψ) :
    ∃ u : WaveguideState3D Lx V,
      (∀ r : Vec3, u.psi r =
        ((Real.sqrt (waveguideRhoBar Lx ψ.psi (r 1) (r 2)) : ℝ) : ℂ)) ∧
      waveguideEnergy P u ≤ waveguideEnergy P ψ ∧
      ((¬ ∀ᵐ r ∂(volume.restrict (waveguideDomain Lx)),
        ‖ψ.psi r‖ ^ 2 = waveguideRhoBar Lx ψ.psi (r 1) (r 2)) →
        waveguideEnergy P u < waveguideEnergy P ψ) := by
  obtain ⟨u, hu, hk, hv, h4, h5, hs⟩ := wg_average3 ψ hd
  have hL := ψ.hLx
  have hC := P.hCdd
  have hm := P.hmass
  have hspec := wg_spectral3 ψ u hu
  have hkin := mul_le_mul_of_nonneg_left hk
    (show 0 ≤ P.hbar ^ 2 / (2 * P.mass) by positivity)
  have hcontact : 0 ≤ (P.g / 2 - P.Cdd / 6) * (wgFourth3 ψ - wgFourth3 u) := by
    apply mul_nonneg _ (sub_nonneg.mpr h4)
    unfold alphaEff at hsub
    linarith
  have hspec' := mul_le_mul_of_nonneg_left hspec
    (show 0 ≤ P.Cdd / (2 * Lx) by positivity)
  have hcancel :
      P.Cdd / (2 * Lx) * (-(Lx / 3) * (wgFourth3 ψ - wgFourth3 u)) =
        -(P.Cdd / 6) * (wgFourth3 ψ - wgFourth3 u) := by
    field_simp
    <;> ring
  rw [hcancel] at hspec'
  have hbase :
      P.hbar ^ 2 / (2 * P.mass) * wgGradient3 u + wgPotential3 u +
        P.g / 2 * wgFourth3 u + P.Cdd / (2 * Lx) * wgSpectrum3 u ≤
      P.hbar ^ 2 / (2 * P.mass) * wgGradient3 ψ + wgPotential3 ψ +
        P.g / 2 * wgFourth3 ψ + P.Cdd / (2 * Lx) * wgSpectrum3 ψ := by
    rw [hv]
    linarith only [hkin, hcontact, hspec']
  refine ⟨u, hu, ?_, ?_⟩
  · exact add_le_add hbase
      (mul_le_mul_of_nonneg_left h5 (show 0 ≤ 2 / 5 * P.gammaQF by positivity))
  · intro hne
    exact add_lt_add_of_le_of_lt hbase
      (mul_lt_mul_of_pos_left (hs hne) (show 0 < 2 / 5 * P.gammaQF by positivity))

theorem theorem_3_a_no_modulation_proof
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
          waveguideEnergy P ψu < waveguideEnergy P ψ)) := by
  constructor
  · intro L c0 b hb ψ hm
    have hcoef : 0 ≤ (3 / 5) * P.gammaQF * Real.sqrt b - alphaEff P / 2 := by
      exact sub_nonneg.mpr (le_trans (div_nonpos_of_nonpos_of_nonneg hsub
        (by norm_num)) (by positivity))
    obtain ⟨h, he⟩ := uniform_criterion3 P hgamma c0 hb.le hcoef ψ hm
    exact ⟨sub_nonneg.mp ((kinetic_nonneg3 P ψ).trans h), he⟩
  · intro Lx Vwg ψ hd
    exact wg_energy3 P hgamma hsub ψ hd

private lemma rho_eq_pos3 (P : PhysicalParams)
    (halpha : 0 < alphaEff P) (hgamma : 0 < P.gammaQF) :
    0 < rhoEq P := by
  unfold rhoEq
  positivity

private lemma sqrt_eq3 (P : PhysicalParams)
    (halpha : 0 < alphaEff P) (hgamma : 0 < P.gammaQF) :
    Real.sqrt (rhoEq P) = 5 * alphaEff P / (6 * P.gammaQF) := by
  unfold rhoEq
  exact Real.sqrt_sq (by positivity)

private lemma threshold_coef3 (P : PhysicalParams)
    (halpha : 0 < alphaEff P) (hgamma : 0 < P.gammaQF)
    {b : ℝ} (hb : rhoEq P ≤ b) :
    0 ≤ (3 / 5) * P.gammaQF * Real.sqrt b - alphaEff P / 2 := by
  have hs := Real.sqrt_le_sqrt hb
  rw [sqrt_eq3 P halpha hgamma] at hs
  have hh := (div_le_iff₀ (show 0 < 6 * P.gammaQF by positivity)).mp hs
  linarith

private lemma bulk_factor3 (P : PhysicalParams) (hgamma : 0 < P.gammaQF)
    {b : ℝ} (hb : 0 ≤ b) :
    eBulk P b - eEq P =
      (Real.sqrt b - 5 * alphaEff P / (6 * P.gammaQF)) ^ 2 *
        ((2 / 5) * P.gammaQF * Real.sqrt b + alphaEff P / 6) := by
  unfold eBulk eEq
  rw [rpow_three3 hb]
  have ha := Real.sq_sqrt hb
  generalize Real.sqrt b = a at ha ⊢
  rw [← ha]
  field_simp
  <;> ring

private lemma bulk_min3 (P : PhysicalParams)
    (halpha : 0 < alphaEff P) (hgamma : 0 < P.gammaQF)
    {b : ℝ} (hb : 0 ≤ b) : eEq P ≤ eBulk P b := by
  apply sub_nonneg.mp
  rw [bulk_factor3 P hgamma hb]
  positivity

private lemma bulk_strict3 (P : PhysicalParams)
    (halpha : 0 < alphaEff P) (hgamma : 0 < P.gammaQF)
    {b : ℝ} (hb : 0 < b) (hlt : b < rhoEq P) :
    eEq P < eBulk P b := by
  have hs := Real.sqrt_lt_sqrt hb.le hlt
  rw [sqrt_eq3 P halpha hgamma] at hs
  apply sub_pos.mp
  rw [bulk_factor3 P hgamma hb.le]
  exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hs.ne)) (by positivity)

private noncomputable def bulkGap3 (P : PhysicalParams) (x : ℝ) : ℝ :=
  x ^ 2 * (eBulk P (x ^ 2) - eEq P)

private lemma bulk_gap_nonneg3 (P : PhysicalParams)
    (halpha : 0 < alphaEff P) (hgamma : 0 < P.gammaQF) (x : ℝ) :
    0 ≤ bulkGap3 P x :=
  mul_nonneg (sq_nonneg _) (sub_nonneg.mpr
    (bulk_min3 P halpha hgamma (sq_nonneg _)))

private lemma cost_bulk3 (P : PhysicalParams)
    {b x : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) :
    cost3 P b x = bulkGap3 P x + (eEq P - eBulk P b) * x ^ 2 +
      (alphaEff P * b / 2 - (3 / 5) * P.gammaQF * Real.sqrt b ^ 3) *
        (x ^ 2 - b) := by
  unfold cost3 bulkGap3 eBulk
  rw [rpow_sq_three3 hx, rpow_three3 hb]
  have ha := Real.sq_sqrt hb
  generalize Real.sqrt b = a at ha ⊢
  rw [← ha]
  ring

private lemma bulk_integral3 {L : BoxParams} (P : PhysicalParams)
    {b : ℝ} (hb : 0 ≤ b) (ψ : TorusState3D L)
    (hm : torusMass ψ = b * L.vol) :
    (∫ r in L.domain, cost3 P b ‖ψ.psi r‖) =
      (∫ r in L.domain, bulkGap3 P ‖ψ.psi r‖) +
      (eEq P - eBulk P b) * (b * L.vol) := by
  letI := box_finite3 L
  let A := eEq P - eBulk P b
  let B := alphaEff P * b / 2 - (3 / 5) * P.gammaQF * Real.sqrt b ^ 3
  have hc : Integrable (fun _ : Vec3 => b) (volume.restrict L.domain) :=
    integrable_const _
  have h2 := norm_two3 ψ
  have hA := h2.const_mul A
  have hdiff : Integrable (fun r => ‖ψ.psi r‖ ^ 2 - b)
      (volume.restrict L.domain) := h2.sub hc
  have hB := hdiff.const_mul B
  have hcost := cost_integrable3 P b ψ hm
  have hgap : Integrable (fun r => bulkGap3 P ‖ψ.psi r‖)
      (volume.restrict L.domain) := by
    refine ((hcost.sub hB).sub hA).congr (Filter.Eventually.of_forall fun r => ?_)
    change cost3 P b ‖ψ.psi r‖ - B * (‖ψ.psi r‖ ^ 2 - b) -
      A * ‖ψ.psi r‖ ^ 2 = bulkGap3 P ‖ψ.psi r‖
    rw [cost_bulk3 P hb (norm_nonneg _)]
    dsimp [A, B]
    ring
  have he :
      (fun r => cost3 P b ‖ψ.psi r‖) =
      (fun r => bulkGap3 P ‖ψ.psi r‖ + A * ‖ψ.psi r‖ ^ 2 +
        B * (‖ψ.psi r‖ ^ 2 - b)) := by
    funext r
    exact cost_bulk3 P hb (norm_nonneg _)
  have hsum : Integrable (fun r =>
      bulkGap3 P ‖ψ.psi r‖ + A * ‖ψ.psi r‖ ^ 2)
      (volume.restrict L.domain) := hgap.add hA
  rw [he, integral_add hsum hB, integral_add hgap hA,
    integral_const_mul, integral_const_mul, integral_sub h2 hc,
    integral_const, smul_eq_mul, box_real3]
  unfold torusMass at hm
  rw [hm]
  dsimp [A, B]
  ring

private lemma periodic_extension3 {a : ℝ} (ha : 1 ≤ a)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hleft : ∀ x, x ≤ 1 / 4 → f x = 0)
    (hright : ∀ x, a - 1 / 4 ≤ x → f x = 0) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧ Function.Periodic F a ∧
      ∀ x ∈ Set.Icc 0 a, F =ᶠ[𝓝 x] f := by
  have ha0 : 0 < a := by linarith
  let F : ℝ → ℝ := fun x => f (x - (⌊x / a⌋ : ℝ) * a)
  have hcell (k : ℤ) (x : ℝ)
      (hl : 0 ≤ x - (k : ℝ) * a)
      (hr : x - (k : ℝ) * a < a) :
      F x = f (x - (k : ℝ) * a) := by
    have he : ⌊x / a⌋ = k := by
      apply Int.floor_eq_iff.mpr
      constructor
      · exact (le_div_iff₀ ha0).mpr (by linarith)
      · exact (div_lt_iff₀ ha0).mpr (by linarith)
    simp only [F, he]
  have hwide (k : ℤ) (x : ℝ)
      (hl : -(1 / 4) < x - (k : ℝ) * a)
      (hr : x - (k : ℝ) * a < a + 1 / 4) :
      F x = f (x - (k : ℝ) * a) := by
    by_cases h0 : x - (k : ℝ) * a < 0
    · have hk1 : ((k - 1 : ℤ) : ℝ) * a = (k : ℝ) * a - a := by push_cast; ring
      have he := hcell (k - 1) x
        (by rw [hk1]; linarith) (by rw [hk1]; linarith)
      rw [he, hright _ (by rw [hk1]; linarith), hleft _ (by linarith)]
    · by_cases h1 : x - (k : ℝ) * a < a
      · exact hcell k x (le_of_not_gt h0) h1
      · have hk1 : ((k + 1 : ℤ) : ℝ) * a = (k : ℝ) * a + a := by push_cast; ring
        have he := hcell (k + 1) x
          (by rw [hk1]; linarith) (by rw [hk1]; linarith)
        rw [he, hleft _ (by rw [hk1]; linarith), hright _ (by linarith)]
  have hnear (k : ℤ) (x : ℝ)
      (hl : 0 ≤ x - (k : ℝ) * a)
      (hr : x - (k : ℝ) * a ≤ a) :
      F =ᶠ[𝓝 x] (fun y => f (y - (k : ℝ) * a)) := by
    have hc : Continuous (fun y : ℝ => y - (k : ℝ) * a) := by fun_prop
    have ht := hc.tendsto x
    filter_upwards [ht.eventually (eventually_gt_nhds
      (show -(1 / 4) < x - (k : ℝ) * a by linarith)),
      ht.eventually (eventually_lt_nhds
        (show x - (k : ℝ) * a < a + 1 / 4 by linarith))] with y hy hz
    exact hwide k y hy hz
  refine ⟨F, ?_, ?_, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    let k : ℤ := ⌊x / a⌋
    have hk : (k : ℝ) ≤ x / a := Int.floor_le _
    have hk' : x / a < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hl := (le_div_iff₀ ha0).mp hk
    have hr := (div_lt_iff₀ ha0).mp hk'
    have hc : ContDiff ℝ 1 (fun y : ℝ => f (y - (k : ℝ) * a)) :=
      hf.comp (contDiff_id.sub contDiff_const)
    exact hc.contDiffAt.congr_of_eventuallyEq
      (hnear k x (by linarith) (by linarith))
  · intro x
    dsimp [F]
    rw [add_div, div_self ha0.ne', Int.floor_add_one]
    push_cast
    congr 1
    ring
  · intro x hx
    simpa using hnear 0 x (by simpa using hx.1) (by simpa using hx.2)

private noncomputable def slabRamp3 (x : ℝ) : ℝ :=
  Real.smoothTransition (2 * x - 1 / 2)

private lemma slab_ramp_smooth3 : ContDiff ℝ 1 slabRamp3 := by
  unfold slabRamp3
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

private lemma slab_ramp_zero3 {x : ℝ} (hx : x ≤ 1 / 4) :
    slabRamp3 x = 0 := by
  unfold slabRamp3
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma slab_ramp_one3 {x : ℝ} (hx : 3 / 4 ≤ x) :
    slabRamp3 x = 1 := by
  unfold slabRamp3
  exact Real.smoothTransition.one_of_one_le (by linarith)

private noncomputable def slabRise3 (h x : ℝ) : ℝ :=
  h * slabRamp3 x

private noncomputable def slabFall3 (h x : ℝ) : ℝ :=
  h * (1 - slabRamp3 x)

private noncomputable def slabEdges3 (h : ℝ) (J : ℝ → ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..1, J (slabRise3 h x) (deriv (slabRise3 h) x)) +
  (∫ x in (0 : ℝ)..1, J (slabFall3 h x) (deriv (slabFall3 h) x))

private lemma slab_profile3 {a w : ℝ} (hw : 1 ≤ w) (ha : w + 1 ≤ a)
    (h : ℝ) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧ Function.Periodic F a ∧
      ∀ J : ℝ → ℝ → ℝ,
        (∀ f g : ℝ → ℝ, Continuous f → Continuous g →
          Continuous (fun x => J (f x) (g x))) →
        J 0 0 = 0 →
        (∫ x in (0 : ℝ)..a, J (F x) (deriv F x)) =
          slabEdges3 h J + (w - 1) * J h 0 := by
  let f : ℝ → ℝ := fun x => h * (slabRamp3 x - slabRamp3 (x - w))
  have hf : ContDiff ℝ 1 f := by
    have hr := slab_ramp_smooth3
    exact contDiff_const.mul (hr.sub (hr.comp (contDiff_id.sub contDiff_const)))
  have hleft : ∀ x, x ≤ 1 / 4 → f x = 0 := by
    intro x hx
    dsimp [f]
    rw [slab_ramp_zero3 hx, slab_ramp_zero3 (by linarith : x - w ≤ 1 / 4)]
    ring
  have hright : ∀ x, a - 1 / 4 ≤ x → f x = 0 := by
    intro x hx
    dsimp [f]
    rw [slab_ramp_one3 (by linarith : 3 / 4 ≤ x),
      slab_ramp_one3 (by linarith : 3 / 4 ≤ x - w)]
    ring
  obtain ⟨F, hF, hper, hlocal⟩ :=
    periodic_extension3 (by linarith : 1 ≤ a) hf hleft hright
  have hA : ContDiff ℝ 1 (slabRise3 h) :=
    contDiff_const.mul slab_ramp_smooth3
  have hB : ContDiff ℝ 1 (slabFall3 h) :=
    contDiff_const.mul (contDiff_const.sub slab_ramp_smooth3)
  have hrise (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      F =ᶠ[𝓝 x] slabRise3 h := by
    refine (hlocal x ⟨hx.1, by linarith [hx.2]⟩).trans ?_
    filter_upwards [eventually_lt_nhds
      (show x < w + 1 / 4 by linarith [hx.2])] with y hy
    dsimp [f, slabRise3]
    rw [slab_ramp_zero3 (by linarith : y - w ≤ 1 / 4), sub_zero]
  have hflat (x : ℝ) (hx : x ∈ Set.Icc 1 w) :
      F =ᶠ[𝓝 x] (fun _ => h) := by
    refine (hlocal x ⟨by linarith [hx.1], by linarith [hx.2]⟩).trans ?_
    filter_upwards [eventually_gt_nhds
      (show 3 / 4 < x by linarith [hx.1]),
      eventually_lt_nhds (show x < w + 1 / 4 by linarith [hx.2])] with y hy hz
    dsimp [f]
    rw [slab_ramp_one3 hy.le,
      slab_ramp_zero3 (by linarith : y - w ≤ 1 / 4)]
    ring
  have hfall (x : ℝ) (hx : x ∈ Set.Icc w (w + 1)) :
      F =ᶠ[𝓝 x] (fun y => slabFall3 h (y - w)) := by
    refine (hlocal x ⟨by linarith [hx.1], by linarith [hx.2]⟩).trans ?_
    filter_upwards [eventually_gt_nhds
      (show 3 / 4 < x by linarith [hx.1])] with y hy
    dsimp [f, slabFall3]
    rw [slab_ramp_one3 hy.le]
  have hoff (x : ℝ) (hx : x ∈ Set.Icc (w + 1) a) :
      F =ᶠ[𝓝 x] (fun _ => 0) := by
    refine (hlocal x ⟨by linarith [hx.1], hx.2⟩).trans ?_
    filter_upwards [eventually_gt_nhds
      (show w + 3 / 4 < x by linarith [hx.1])] with y hy
    dsimp [f]
    rw [slab_ramp_one3 (by linarith : 3 / 4 ≤ y),
      slab_ramp_one3 (by linarith : 3 / 4 ≤ y - w)]
    ring
  refine ⟨F, hF, hper, ?_⟩
  intro J hJ hzero
  let G := fun x : ℝ => J (F x) (deriv F x)
  have hG : Continuous G :=
    hJ F (deriv F) hF.continuous (contDiff_one_iff_deriv.mp hF).2
  have hgi (x y : ℝ) : IntervalIntegrable G volume x y :=
    hG.intervalIntegrable _ _
  have he1 : (∫ x in (0 : ℝ)..1, G x) =
      ∫ x in (0 : ℝ)..1, J (slabRise3 h x) (deriv (slabRise3 h) x) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    intro x hx
    have he := hrise x hx
    change J (F x) (deriv F x) = _
    rw [he.eq_of_nhds, he.deriv_eq]
  have he2 : (∫ x in (1 : ℝ)..w, G x) = (w - 1) * J h 0 := by
    calc
      _ = ∫ _ in (1 : ℝ)..w, J h 0 := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le hw]
        intro x hx
        have he := hflat x hx
        change J (F x) (deriv F x) = _
        rw [he.eq_of_nhds, he.deriv_eq, deriv_const']
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]
  have he3 : (∫ x in w..w + 1, G x) =
      ∫ x in (0 : ℝ)..1, J (slabFall3 h x) (deriv (slabFall3 h) x) := by
    let H := fun x : ℝ => J (slabFall3 h x) (deriv (slabFall3 h) x)
    calc
      _ = ∫ x in w..w + 1, H (x - w) := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le (by linarith : w ≤ w + 1)]
        intro x hx
        have he := hfall x hx
        have hd : HasDerivAt (fun y : ℝ => slabFall3 h (y - w))
            (deriv (slabFall3 h) (x - w)) x := by
          have ht := (hB.differentiable one_ne_zero (x - w)).hasDerivAt.comp x
            ((hasDerivAt_id' x).sub_const w)
          simpa only [Function.comp_def, mul_one] using ht
        change J (F x) (deriv F x) =
          J (slabFall3 h (x - w)) (deriv (slabFall3 h) (x - w))
        rw [he.eq_of_nhds, he.deriv_eq, hd.deriv]
      _ = _ := by
        rw [intervalIntegral.integral_comp_sub_right, sub_self,
          add_sub_cancel_left]
  have he4 : (∫ x in w + 1..a, G x) = 0 := by
    calc
      _ = ∫ _ in w + 1..a, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le ha]
        intro x hx
        have he := hoff x hx
        change J (F x) (deriv F x) = 0
        rw [he.eq_of_nhds, he.deriv_eq, deriv_const', hzero]
      _ = 0 := by simp
  change (∫ x in (0 : ℝ)..a, G x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hgi 0 (w + 1))
      (hgi (w + 1) a),
    ← intervalIntegral.integral_add_adjacent_intervals (hgi 0 w) (hgi w (w + 1)),
    ← intervalIntegral.integral_add_adjacent_intervals (hgi 0 1) (hgi 1 w),
    he1, he2, he3, he4]
  unfold slabEdges3
  ring

private lemma slab_bulk_zero3 (P : PhysicalParams)
    (halpha : 0 < alphaEff P) (hgamma : 0 < P.gammaQF) :
    bulkGap3 P (Real.sqrt (rhoEq P)) = 0 := by
  have hq := rho_eq_pos3 P halpha hgamma
  unfold bulkGap3
  rw [Real.sq_sqrt hq.le, bulk_factor3 P hgamma hq.le,
    sqrt_eq3 P halpha hgamma, sub_self]
  ring

private lemma slab_scalar3 (P : PhysicalParams)
    (halpha : 0 < alphaEff P) (hgamma : 0 < P.gammaQF)
    {b : ℝ} (hb : 0 < b) (hlt : b < rhoEq P) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
      ∀ a : ℝ, R ≤ a →
        ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧ Function.Periodic F a ∧
          (∫ x in (0 : ℝ)..a, F x ^ 2) = b * a ∧
          P.hbar ^ 2 / (2 * P.mass) *
              (∫ x in (0 : ℝ)..a, deriv F x ^ 2) +
            (∫ x in (0 : ℝ)..a, bulkGap3 P |F x|) ≤ C := by
  let q := rhoEq P
  let h := Real.sqrt q
  have hq : 0 < q := rho_eq_pos3 P halpha hgamma
  have hh : 0 ≤ h := Real.sqrt_nonneg _
  have hh2 : h ^ 2 = q := Real.sq_sqrt hq.le
  let M : ℝ → ℝ → ℝ := fun x _ => x ^ 2
  let K : ℝ → ℝ → ℝ := fun _ y => y ^ 2
  let B : ℝ → ℝ → ℝ := fun x _ => bulkGap3 P |x|
  let d := slabEdges3 h M
  let E := P.hbar ^ 2 / (2 * P.mass) * slabEdges3 h K + slabEdges3 h B
  let R := max 1 (max (d / b) ((2 * q - d) / (q - b)))
  have hqb : 0 < q - b := sub_pos.mpr hlt
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨|E| + 1, R, by positivity, hR, ?_⟩
  intro a ha
  have hr := (le_max_right 1 (max (d / b) ((2 * q - d) / (q - b)))).trans ha
  have hd := (div_le_iff₀ hb).mp ((le_max_left _ _).trans hr)
  have he := (div_le_iff₀ hqb).mp ((le_max_right _ _).trans hr)
  let w := (b * a - d) / q + 1
  have hw : 1 ≤ w := by
    have ht : 0 ≤ (b * a - d) / q := div_nonneg (by linarith) hq.le
    dsimp [w]
    linarith
  have hwa : w + 1 ≤ a := by
    have ht : (b * a - d) / q ≤ a - 2 := by
      apply (div_le_iff₀ hq).mpr
      linarith only [he]
    dsimp [w]
    linarith
  obtain ⟨F, hF, hper, hint⟩ := slab_profile3 hw hwa h
  have hM := hint M (by
    intro f g hf hg
    exact hf.pow 2) (by norm_num [M])
  have hK := hint K (by
    intro f g hf hg
    exact hg.pow 2) (by norm_num [K])
  have hB := hint B (by
    intro f g hf hg
    change Continuous (fun x => bulkGap3 P |f x|)
    have hfun : (fun x => bulkGap3 P |f x|) =
        (fun x => |f x| ^ 2 *
          (-(alphaEff P / 2) * |f x| ^ 2 +
            2 / 5 * P.gammaQF * |f x| ^ 3 - eEq P)) := by
      funext x
      unfold bulkGap3 eBulk
      rw [rpow_sq_three3 (abs_nonneg _)]
    rw [hfun]
    fun_prop) (by simp [B, bulkGap3])
  have hMh : M h 0 = q := hh2
  have hKh : K h 0 = 0 := by norm_num [K]
  have hBh : B h 0 = 0 := by
    dsimp [B]
    rw [abs_of_nonneg hh]
    exact slab_bulk_zero3 P halpha hgamma
  rw [hMh] at hM
  rw [hKh, mul_zero, add_zero] at hK
  rw [hBh, mul_zero, add_zero] at hB
  refine ⟨F, hF, hper, ?_, ?_⟩
  · change (∫ x in (0 : ℝ)..a, M (F x) (deriv F x)) = b * a
    rw [hM]
    change d + (w - 1) * q = b * a
    dsimp [w]
    field_simp
    <;> ring
  · change P.hbar ^ 2 / (2 * P.mass) *
        (∫ x in (0 : ℝ)..a, K (F x) (deriv F x)) +
        (∫ x in (0 : ℝ)..a, B (F x) (deriv F x)) ≤ |E| + 1
    rw [hK, hB]
    exact (le_abs_self E).trans (le_add_of_nonneg_right zero_le_one)

private lemma box_int_x3 (L : BoxParams) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ r in L.domain, g (r 0)) = (∫ x in (0 : ℝ)..L.Lx, g x) * L.Ly * L.Lz := by
  have hp : MeasurePreserving xyz3
      ((volume.restrict (Set.Ioc 0 L.Lx)).prod
        ((volume.restrict (Set.Ico 0 L.Ly)).prod
          (volume.restrict (Set.Ico 0 L.Lz))))
      (volume.restrict L.domain) := by
    have hset : {r : Vec3 | 0 ≤ r 0 ∧ r 0 < L.Lx ∧ r 1 ∈ Set.Ico 0 L.Ly ∧ r 2 ∈ Set.Ico 0 L.Lz} =
        L.domain := by
      ext r
      simp [BoxParams.domain, Set.mem_Ico, and_assoc]
    rw [← hset]
    exact xyz_measure3 L.Lx (Set.Ico 0 L.Ly) (Set.Ico 0 L.Lz)
      measurableSet_Ico measurableSet_Ico
  have hcomp : Continuous (fun r : Vec3 => g (r 0)) :=
    hg.comp (EuclideanSpace.proj (0 : Fin 3)).continuous
  have hbound : ∃ C : ℝ, ∀ r ∈ L.domain, ‖g (r 0)‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L.Lx)).exists_bound_of_continuousOn
      hg.continuousOn
    exact ⟨C, fun r hr => hC (r 0) ⟨hr.1, hr.2.1.le⟩⟩
  obtain ⟨C, hC⟩ := hbound
  letI := box_finite3 L
  have hi : Integrable (fun r : Vec3 => g (r 0)) (volume.restrict L.domain) :=
    Integrable.of_bound hcomp.aestronglyMeasurable C
      ((ae_restrict_iff' (by
        have hcoord (i : Fin 3) : Measurable (fun r : Vec3 => r i) :=
          (EuclideanSpace.proj i).continuous.measurable
        exact (measurableSet_le measurable_const (hcoord 0)).inter
          ((measurableSet_lt (hcoord 0) measurable_const).inter
            ((measurableSet_le measurable_const (hcoord 1)).inter
              ((measurableSet_lt (hcoord 1) measurable_const).inter
                ((measurableSet_le measurable_const (hcoord 2)).inter
                  (measurableSet_lt (hcoord 2) measurable_const))))))).mpr
        (Filter.Eventually.of_forall hC))
  obtain ⟨hpi, hpe⟩ := xyz_integral3 hp hi
  rw [hpe, integral_prod _ hpi]
  have hfun : (fun x : ℝ =>
      ∫ yz : ℝ × ℝ, g (xyz3 (x, yz) 0) ∂((volume.restrict (Set.Ico 0 L.Ly)).prod
        (volume.restrict (Set.Ico 0 L.Lz)))) =
      fun x : ℝ => (L.Ly * L.Lz) * g x := by
    funext x
    have hconst : (fun yz : ℝ × ℝ => g (xyz3 (x, yz) 0)) = fun _ => g x := by
      funext yz; rfl
    rw [hconst, integral_const, smul_eq_mul]
    have hmeas : ((volume.restrict (Set.Ico (0 : ℝ) L.Ly)).prod
        (volume.restrict (Set.Ico (0 : ℝ) L.Lz))).real Set.univ = L.Ly * L.Lz := by
      rw [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod]
      simp [Measure.restrict_apply_univ, Real.volume_Ico, L.hLy.le, L.hLz.le]
    rw [hmeas]
  rw [hfun, integral_const_mul, ← intervalIntegral.integral_of_le L.hLx.le]
  ring

private lemma slab_lift3 (P : PhysicalParams) (L : BoxParams)
    (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) (hper : Function.Periodic F L.Lx) :
    ∃ ψ : TorusState3D L,
      torusMass ψ = (∫ x in (0 : ℝ)..L.Lx, F x ^ 2) * L.Ly * L.Lz ∧
      (∀ r : Vec3, ψ.grad r 2 = 0) ∧
      axialSum3 ψ = 0 ∧
      torusKinetic P ψ + (∫ r in L.domain, bulkGap3 P ‖ψ.psi r‖) =
        (P.hbar ^ 2 / (2 * P.mass) *
          (∫ x in (0 : ℝ)..L.Lx, deriv F x ^ 2) +
          (∫ x in (0 : ℝ)..L.Lx, bulkGap3 P |F x|)) * L.Ly * L.Lz := by
  letI := box_finite3 L
  have hF' : Continuous (deriv F) := (contDiff_one_iff_deriv.mp hF).2
  have hdom : MeasurableSet L.domain := by
    have hcoord (i : Fin 3) : Measurable (fun r : Vec3 => r i) :=
      (EuclideanSpace.proj i).continuous.measurable
    exact (measurableSet_le measurable_const (hcoord 0)).inter
      ((measurableSet_lt (hcoord 0) measurable_const).inter
        ((measurableSet_le measurable_const (hcoord 1)).inter
          ((measurableSet_lt (hcoord 1) measurable_const).inter
            ((measurableSet_le measurable_const (hcoord 2)).inter
              (measurableSet_lt (hcoord 2) measurable_const)))))
  have hmem (g : ℝ → ℂ) (hg : Continuous g) (p : ENNReal) :
      MemLp (fun r : Vec3 => g (r 0)) p (volume.restrict L.domain) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L.Lx)).exists_bound_of_continuousOn
      hg.continuousOn
    refine MemLp.of_bound (hg.comp (EuclideanSpace.proj (0 : Fin 3)).continuous).aestronglyMeasurable
      C ((ae_restrict_iff' hdom).mpr (Filter.Eventually.of_forall fun r hr =>
        hC (r 0) ⟨hr.1, hr.2.1.le⟩))
  have hproj_single (j : Fin 3) :
      (EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ) (EuclideanSpace.single j 1) =
        if j = 0 then 1 else 0 := by
    fin_cases j <;> simp
  let psiFun : Vec3 → ℂ := fun r => ((F (r 0) : ℝ) : ℂ)
  let gradFun : Vec3 → Fin 3 → ℂ := fun r j =>
    if j = 0 then ((deriv F (r 0) : ℝ) : ℂ) else 0
  have hpsi_fderiv (r : Vec3) :
      HasFDerivAt psiFun
        (Complex.ofRealCLM.comp
          ((deriv F (r 0)) • (EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ))) r := by
    have h0 : HasFDerivAt (fun x : Vec3 => F (x 0))
        ((deriv F (r 0)) • (EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ)) r :=
      (hF.differentiable one_ne_zero (r 0)).hasDerivAt.comp_hasFDerivAt r
        (EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt
    exact (Complex.ofRealCLM.hasFDerivAt (x := F (r 0))).comp r h0
  obtain ⟨u, hu, hug, _⟩ := torus_uniform_exists L (rhoBar := 1) zero_le_one
  have hu_int (j : Fin 3) (h : Vec3 → ℂ) (hh : ContDiff ℝ 1 h)
      (hpx : ∀ r, h (r + L.Lx • EuclideanSpace.single 0 1) = h r)
      (hpy : ∀ r, h (r + L.Ly • EuclideanSpace.single 1 1) = h r)
      (hpz : ∀ r, h (r + L.Lz • EuclideanSpace.single 2 1) = h r) :
      (∫ r in L.domain, fderiv ℝ h r (EuclideanSpace.single j 1)) = 0 := by
    have hw := u.weakDeriv j h hh hpx hpy hpz
    simpa [hu, hug] using hw
  have hcd_psi : ContDiff ℝ 1 psiFun :=
    Complex.ofRealCLM.contDiff.comp (hF.comp ((EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).contDiff))
  have hpx_psi (r : Vec3) : psiFun (r + L.Lx • EuclideanSpace.single 0 1) = psiFun r := by
    have h0 : (r + L.Lx • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = r 0 + L.Lx := by simp
    simp [psiFun, h0, hper (r 0)]
  have hpy_psi (r : Vec3) : psiFun (r + L.Ly • EuclideanSpace.single 1 1) = psiFun r := by
    have h0 : (r + L.Ly • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 = r 0 := by simp
    simp [psiFun, h0]
  have hpz_psi (r : Vec3) : psiFun (r + L.Lz • EuclideanSpace.single 2 1) = psiFun r := by
    have h0 : (r + L.Lz • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 = r 0 := by simp
    simp [psiFun, h0]
  let ψ : TorusState3D L :=
    { psi := psiFun
      grad := gradFun
      periodic_x := hpx_psi
      periodic_y := hpy_psi
      periodic_z := hpz_psi
      memLp_psi := hmem (fun x => ((F x : ℝ) : ℂ)) (Complex.continuous_ofReal.comp hF.continuous) 2
      memLp_grad := fun j => by
        by_cases hj : j = 0
        · subst hj
          exact hmem (fun x => ((deriv F x : ℝ) : ℂ))
            (Complex.continuous_ofReal.comp hF') 2
        · simp only [gradFun, if_neg hj]
          exact memLp_const 0
      weakDeriv := fun j φ hφ hpx hpy hpz => by
        have h0 := hu_int j (fun r => psiFun r * φ r) (hcd_psi.mul hφ)
          (fun r => by rw [hpx_psi, hpx])
          (fun r => by rw [hpy_psi, hpy])
          (fun r => by rw [hpz_psi, hpz])
        have hderiv (r : Vec3) :
            fderiv ℝ (fun r => psiFun r * φ r) r (EuclideanSpace.single j 1) =
              psiFun r * fderiv ℝ φ r (EuclideanSpace.single j 1) +
                gradFun r j * φ r := by
          have hd := (hpsi_fderiv r).mul (hφ.differentiable one_ne_zero r).hasFDerivAt
          change fderiv ℝ (psiFun * φ) r (EuclideanSpace.single j 1) = _
          rw [hd.fderiv]
          change psiFun r • fderiv ℝ φ r (EuclideanSpace.single j 1) +
            φ r • Complex.ofRealCLM ((deriv F (r 0)) •
              (EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ) (EuclideanSpace.single j 1)) = _
          rw [hproj_single]
          simp only [Complex.ofRealCLM_apply, gradFun, smul_eq_mul]
          split_ifs <;> simp [mul_comm]
        have hcont_int (g : Vec3 → ℂ) (hg : Continuous g) :
            Integrable g (volume.restrict L.domain) := by
          let K : Set Vec3 := (fun p : ℝ × ℝ × ℝ => xyz3 p) ''
            (Set.Icc 0 L.Lx ×ˢ Set.Icc 0 L.Ly ×ˢ Set.Icc 0 L.Lz)
          have hK : IsCompact K :=
            ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image
              (by unfold xyz3; fun_prop))
          obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
          refine Integrable.of_bound hg.aestronglyMeasurable C
            ((ae_restrict_iff' hdom).mpr (Filter.Eventually.of_forall fun r hr => ?_))
          refine hC r ⟨(r 0, r 1, r 2),
            ⟨⟨hr.1, hr.2.1.le⟩, ⟨hr.2.2.1, hr.2.2.2.1.le⟩, ⟨hr.2.2.2.2.1, hr.2.2.2.2.2.le⟩⟩, ?_⟩
          ext i; fin_cases i <;> rfl
        have h1 : Integrable (fun r => psiFun r * fderiv ℝ φ r (EuclideanSpace.single j 1))
            (volume.restrict L.domain) :=
          hcont_int _ (hcd_psi.continuous.mul
            (((contDiff_one_iff_fderiv.mp hφ).2).clm_apply continuous_const))
        have h2 : Integrable (fun r => gradFun r j * φ r) (volume.restrict L.domain) := by
          refine hcont_int _ (Continuous.mul ?_ hφ.continuous)
          by_cases hj : j = 0
          · subst hj
            exact (Complex.continuous_ofReal.comp hF').comp
              (EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).continuous
          · simp only [gradFun, if_neg hj]; exact continuous_const
        have hsum : (∫ r in L.domain, psiFun r * fderiv ℝ φ r (EuclideanSpace.single j 1)) +
            (∫ r in L.domain, gradFun r j * φ r) = 0 := by
          rw [← integral_add h1 h2]
          simpa only [hderiv] using h0
        exact eq_neg_of_add_eq_zero_left hsum
      memLp_four := hmem (fun x => ((F x : ℝ) : ℂ)) (Complex.continuous_ofReal.comp hF.continuous) 4
      memLp_five := hmem (fun x => ((F x : ℝ) : ℂ)) (Complex.continuous_ofReal.comp hF.continuous) 5 }
  have hnorm_psi (r : Vec3) : ‖ψ.psi r‖ = |F (r 0)| := by
    simp [ψ, psiFun]
  have hnorm_sq (r : Vec3) : ‖ψ.psi r‖ ^ 2 = F (r 0) ^ 2 := by
    rw [hnorm_psi, sq_abs]
  refine ⟨ψ, ?_, ?_, ?_, ?_⟩
  · unfold torusMass
    simp only [hnorm_sq]
    exact box_int_x3 L (hF.continuous.pow 2)
  · intro r; simp [ψ, gradFun]
  · unfold axialSum3
    have hterm (n : Fin 3 → ℤ) :
        (if n = 0 then (0 : ℝ) else kHatZSq (L.kVec n) * ‖torusRhoHat L ψ.psi n‖ ^ 2) = 0 := by
      split_ifs with hn
      · rfl
      · by_cases hz : n 2 = 0
        · have hk2 : L.kVec n 2 = 0 := by
            simp [BoxParams.kVec, hz]
          have hkz : kHatZSq (L.kVec n) = 0 := by
            unfold kHatZSq
            split_ifs <;> simp [hk2]
          rw [hkz, zero_mul]
        · have hrho : torusRhoHat L ψ.psi n = 0 := by
            let kn : Vec3 := L.kVec n
            let lin : Vec3 →L[ℝ] ℂ :=
              (-Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ kn))
            let h : Vec3 → ℂ := fun r =>
              Complex.exp (lin r) * ((F (r 0) ^ 2 : ℝ) : ℂ)
            have hF2 : ContDiff ℝ 1 (fun r : Vec3 => ((F (r 0) ^ 2 : ℝ) : ℂ)) :=
              Complex.ofRealCLM.contDiff.comp
                ((hF.comp ((EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).contDiff)).pow 2)
            have hper_exp (j : Fin 3) (len : ℝ)
                (hlen : kn j * len = 2 * Real.pi * (n j : ℝ)) (r : Vec3) :
                Complex.exp (lin (r + len • EuclideanSpace.single j 1)) = Complex.exp (lin r) := by
              have hlin : lin (r + len • EuclideanSpace.single j 1) =
                  lin r + (-(n j : ℤ) : ℤ) * (2 * Real.pi * Complex.I) := by
                have hstep : lin (EuclideanSpace.single j 1) = -Complex.I * (kn j : ℂ) := by
                  simp [lin, innerSL_apply_apply, EuclideanSpace.inner_single_right]
                rw [map_add, map_smul, hstep, Complex.real_smul]
                have hcast : (len : ℂ) * (kn j : ℂ) = 2 * Real.pi * (n j : ℂ) := by
                  rw [← Complex.ofReal_mul, mul_comm, hlen]; push_cast; rfl
                push_cast
                linear_combination -Complex.I * hcast
              rw [hlin, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
            have h0 := hu_int 2 h (lin.contDiff.cexp.mul hF2)
              (fun r => by
                dsimp [h]
                rw [hper_exp 0 L.Lx (by simp [kn, BoxParams.kVec, div_mul_cancel₀ _ L.hLx.ne']) r]
                have hr0 : (r + L.Lx • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = r 0 + L.Lx := by simp
                simp [hr0, hper (r 0)])
              (fun r => by
                dsimp [h]
                rw [hper_exp 1 L.Ly (by simp [kn, BoxParams.kVec, div_mul_cancel₀ _ L.hLy.ne']) r]
                have hr0 : (r + L.Ly • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 = r 0 := by simp
                simp [hr0])
              (fun r => by
                dsimp [h]
                rw [hper_exp 2 L.Lz (by simp [kn, BoxParams.kVec, div_mul_cancel₀ _ L.hLz.ne']) r]
                have hr0 : (r + L.Lz • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 = r 0 := by simp
                simp [hr0])
            have hderiv (r : Vec3) :
                fderiv ℝ h r (EuclideanSpace.single 2 1) =
                  (-Complex.I * (kn 2 : ℂ)) * h r := by
              have hF2d : HasDerivAt (fun x : ℝ => F x ^ 2)
                  (2 * F (r 0) ^ (2 - 1) * deriv F (r 0)) (r 0) :=
                (hF.differentiable one_ne_zero (r 0)).hasDerivAt.pow 2
              have hsq := hF2d.comp_hasFDerivAt r
                (EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt
              have hd2 := (Complex.ofRealCLM.hasFDerivAt (x := F (r 0) ^ 2)).comp r hsq
              have hd := (lin.hasFDerivAt.cexp).mul hd2
              change fderiv ℝ ((fun r => Complex.exp (lin r)) *
                (Complex.ofRealCLM ∘ ((fun x : ℝ => F x ^ 2) ∘
                  (EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ)))) r
                (EuclideanSpace.single 2 1) = _
              rw [hd.fderiv]
              have hl2 : lin (EuclideanSpace.single 2 1) = -Complex.I * (kn 2 : ℂ) := by
                simp [lin, innerSL_apply_apply, EuclideanSpace.inner_single_right]
              change Complex.exp (lin r) • Complex.ofRealCLM
                  ((2 * F (r 0) ^ (2 - 1) * deriv F (r 0)) •
                    (EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ) (EuclideanSpace.single 2 1)) +
                ((F (r 0) ^ 2 : ℝ) : ℂ) • (Complex.exp (lin r) • lin (EuclideanSpace.single 2 1)) = _
              rw [hproj_single]
              simp only [show (2 : Fin 3) ≠ 0 by decide, ite_false, smul_zero, map_zero,
                smul_eq_mul, mul_zero, zero_add, hl2, h]
              ring
            have hfactor : (-Complex.I * (kn 2 : ℂ)) * torusRhoHat L ψ.psi n = 0 := by
              unfold torusRhoHat
              rw [← integral_const_mul]
              have heq : (fun r : Vec3 => (-Complex.I * (kn 2 : ℂ)) *
                  (Complex.exp (-Complex.I * ((inner ℝ (L.kVec n) r : ℝ) : ℂ)) *
                    ((‖ψ.psi r‖ ^ 2 : ℝ) : ℂ))) =
                  fun r => fderiv ℝ h r (EuclideanSpace.single 2 1) := by
                funext r
                rw [hderiv, hnorm_sq]
                simp [h, lin, kn, innerSL_apply_apply]
              rw [heq]
              exact h0
            have hkn2 : kn 2 ≠ 0 := by
              simp only [kn, BoxParams.kVec, Matrix.cons_val_two, Matrix.head_cons]
              exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
                (Int.cast_ne_zero.mpr hz)) L.hLz.ne'
            have hcne : (-Complex.I * (kn 2 : ℂ)) ≠ 0 :=
              mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hkn2)
            exact (mul_eq_zero.mp hfactor).resolve_left hcne
          rw [hrho, norm_zero, zero_pow two_ne_zero, mul_zero]
    simp only [hterm, tsum_zero]
  · unfold torusKinetic
    have hg0 : (∫ r in L.domain, ‖ψ.grad r 0‖ ^ 2) =
        (∫ x in (0 : ℝ)..L.Lx, deriv F x ^ 2) * L.Ly * L.Lz := by
      have he : (fun r : Vec3 => ‖ψ.grad r 0‖ ^ 2) = fun r => deriv F (r 0) ^ 2 := by
        funext r; simp [ψ, gradFun]
      rw [he]
      exact box_int_x3 L (hF'.pow 2)
    have hg1 : (∫ r in L.domain, ‖ψ.grad r 1‖ ^ 2) = 0 := by
      simp [ψ, gradFun]
    have hg2 : (∫ r in L.domain, ‖ψ.grad r 2‖ ^ 2) = 0 := by
      simp [ψ, gradFun]
    have hbg : (∫ r in L.domain, bulkGap3 P ‖ψ.psi r‖) =
        (∫ x in (0 : ℝ)..L.Lx, bulkGap3 P |F x|) * L.Ly * L.Lz := by
      have he : (fun r : Vec3 => bulkGap3 P ‖ψ.psi r‖) = fun r => bulkGap3 P |F (r 0)| := by
        funext r; rw [hnorm_psi]
      rw [he]
      exact box_int_x3 L (g := fun x => bulkGap3 P |F x|) (by
        have hfun : (fun x : ℝ => bulkGap3 P |F x|) =
            fun x => |F x| ^ 2 * (-(alphaEff P) / 2 * |F x| ^ 2 +
              2 / 5 * P.gammaQF * |F x| ^ 3 - eEq P) := by
          funext x
          unfold bulkGap3 eBulk
          rw [rpow_sq_three3 (abs_nonneg _)]
          ring
        rw [hfun]
        have habs : Continuous (fun x : ℝ => |F x|) := hF.continuous.abs
        exact (habs.pow 2).mul
          (((continuous_const.mul (habs.pow 2)).add
            (continuous_const.mul (habs.pow 3))).sub continuous_const))
    rw [hg0, hg1, hg2, hbg]
    ring

private lemma slab_interface3 (P : PhysicalParams)
    (halpha : 0 < alphaEff P) (hgamma : 0 < P.gammaQF)
    {b : ℝ} (hb : 0 < b) (hlt : b < rhoEq P) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
      ∀ L : BoxParams, R ≤ L.Lx →
        ∃ ψ : TorusState3D L,
          torusMass ψ = b * L.vol ∧
          (∀ r : Vec3, ψ.grad r 2 = 0) ∧
          axialSum3 ψ = 0 ∧
          torusKinetic P ψ + (∫ r in L.domain, bulkGap3 P ‖ψ.psi r‖) ≤
            C * L.Ly * L.Lz := by
  obtain ⟨C, R, hC, hR, hs⟩ := slab_scalar3 P halpha hgamma hb hlt
  refine ⟨C, R, hC, hR, ?_⟩
  intro L hL
  obtain ⟨F, hF, hper, hm, he⟩ := hs L.Lx hL
  obtain ⟨ψ, hmass, hz, hax, henergy⟩ := slab_lift3 P L F hF hper
  refine ⟨ψ, ?_, hz, hax, ?_⟩
  · rw [hmass, hm]
    unfold BoxParams.vol
    ring
  · rw [henergy]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right he L.hLy.le) L.hLz.le

private lemma slab_energy3 (P : PhysicalParams)
    (halpha : 0 < alphaEff P) (hgamma : 0 < P.gammaQF)
    (c0 : ℝ) {b : ℝ} (hb : 0 < b) (hlt : b < rhoEq P) :
    ∃ Lmin : ℝ, 0 < Lmin ∧ ∀ L : BoxParams, Lmin ≤ L.Lx →
      ∃ ψ : TorusState3D L,
        torusMass ψ = b * L.vol ∧
        (∀ r : Vec3, ψ.grad r 2 = 0) ∧
        torusEnergy P c0 ψ < torusUniformEnergy L P c0 b := by
  obtain ⟨C, R, hC, hR, hslab⟩ := slab_interface3 P halpha hgamma hb hlt
  let d := (eBulk P b - eEq P) * b
  have hd : 0 < d := mul_pos
    (sub_pos.mpr (bulk_strict3 P halpha hgamma hb hlt)) hb
  refine ⟨max R (C / d + 1), lt_of_lt_of_le hR (le_max_left _ _), ?_⟩
  intro L hL
  have hR' := (le_max_left R (C / d + 1)).trans hL
  have hC' : C / d < L.Lx := by
    have hh := (le_max_right R (C / d + 1)).trans hL
    linarith
  have hgain := (div_lt_iff₀ hd).mp hC'
  obtain ⟨ψ, hm, hz, ha, hi⟩ := hslab L hR'
  refine ⟨ψ, hm, hz, ?_⟩
  apply sub_neg.mp
  rw [energy_cost3 P c0 hb.le ψ hm, bulk_integral3 P hb.le ψ hm, ha, mul_zero]
  have hlarge := mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right hgain L.hLy) L.hLz
  dsimp [d] at hlarge
  unfold BoxParams.vol
  linarith only [hi, hlarge]

theorem theorem_3_b_uniformity_threshold_proof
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
          torusEnergy P c0 ψ < torusUniformEnergy L P c0 rhoBar) := by
  constructor
  · intro L c0 b hb ψ hm
    have hb0 := (rho_eq_pos3 P halpha hgamma).le.trans hb
    exact ⟨energy_exact3 P hgamma c0 hb0 ψ hm,
      uniform_criterion3 P hgamma c0 hb0
        (threshold_coef3 P halpha hgamma hb) ψ hm⟩
  · intro c0 b Lz hb hlt hLz
    obtain ⟨R, hR, h⟩ := slab_energy3 P halpha hgamma c0 hb hlt
    exact ⟨R, hR, fun L hx _ _ => h L hx⟩

private noncomputable def periodPoly3 (s t : ℝ) : ℝ :=
  (2 / 3) * s * (t ^ 3 + 2 * t ^ 2 + 3 * t + 3 / 2) - (t + 1) ^ 2

private noncomputable def periodInf3 (s : ℝ) : ℝ :=
  sInf {y : ℝ | ∃ t : ℝ, 0 ≤ t ∧ y = periodPoly3 s t}

private noncomputable def scaledPoly3 (s v : ℝ) : ℝ :=
  (2 / 3) * v ^ 3 + (4 * s / 3 - 1) * v ^ 2 +
    2 * s * (s - 1) * v + s ^ 2 * (s - 1)

private noncomputable def scaledArg3 (s : ℝ) : ℝ :=
  (Real.sqrt ((4 * s / 3 - 1) ^ 2 + 4 * s * (1 - s)) -
    (4 * s / 3 - 1)) / 2

private noncomputable def scaledMin3 (s : ℝ) : ℝ :=
  scaledPoly3 s (scaledArg3 s)

private lemma scaled_identity3 (s t : ℝ) :
    s ^ 2 * periodPoly3 s t = scaledPoly3 s (s * t) := by
  unfold periodPoly3 scaledPoly3
  ring

private lemma scaled_arg_spec3 {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ scaledArg3 s ∧
    0 ≤ (4 / 3) * scaledArg3 s + (4 * s / 3 - 1) ∧
    scaledArg3 s ^ 2 + (4 * s / 3 - 1) * scaledArg3 s + s * (s - 1) = 0 := by
  let d := 4 * s / 3 - 1
  let D := d ^ 2 + 4 * s * (1 - s)
  have hD : d ^ 2 ≤ D := by
    dsimp [D]
    exact le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (by norm_num) hs) (sub_nonneg.mpr hs1))
  have hD0 : 0 ≤ D := (sq_nonneg d).trans hD
  have he := Real.sq_sqrt hD0
  have hroot := Real.sqrt_le_sqrt hD
  rw [Real.sqrt_sq_eq_abs] at hroot
  have hp := (le_abs_self d).trans hroot
  have hn := (neg_le_abs d).trans hroot
  have h0 := Real.sqrt_nonneg D
  change 0 ≤ (Real.sqrt D - d) / 2 ∧
    0 ≤ 4 / 3 * ((Real.sqrt D - d) / 2) + d ∧
    ((Real.sqrt D - d) / 2) ^ 2 + d * ((Real.sqrt D - d) / 2) +
      s * (s - 1) = 0
  constructor
  · linarith
  constructor
  · linarith
  · dsimp [D] at he
    nlinarith only [he]

private lemma scaled_min_le3 {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    {w : ℝ} (hw : 0 ≤ w) : scaledMin3 s ≤ scaledPoly3 s w := by
  obtain ⟨hv, hc, he⟩ := scaled_arg_spec3 hs hs1
  let v := scaledArg3 s
  have hf :
      scaledPoly3 s w - scaledPoly3 s v =
        (w - v) ^ 2 * ((2 / 3) * w + ((4 / 3) * v + (4 * s / 3 - 1))) +
        2 * (w - v) * (v ^ 2 + (4 * s / 3 - 1) * v + s * (s - 1)) := by
    unfold scaledPoly3
    ring
  change v ^ 2 + (4 * s / 3 - 1) * v + s * (s - 1) = 0 at he
  change 0 ≤ (4 / 3) * v + (4 * s / 3 - 1) at hc
  apply sub_nonneg.mp
  change 0 ≤ scaledPoly3 s w - scaledPoly3 s v
  rw [hf, he, mul_zero, add_zero]
  exact mul_nonneg (sq_nonneg _) (add_nonneg (by positivity) hc)

private lemma period_inf_eq3 {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    periodInf3 s = scaledMin3 s / s ^ 2 := by
  let S := {y : ℝ | ∃ t : ℝ, 0 ≤ t ∧ y = periodPoly3 s t}
  have hlower : ∀ y ∈ S, scaledMin3 s / s ^ 2 ≤ y := by
    rintro y ⟨t, ht, rfl⟩
    apply (div_le_iff₀ (sq_pos_of_pos hs)).mpr
    rw [mul_comm, scaled_identity3]
    exact scaled_min_le3 hs.le hs1 (mul_nonneg hs.le ht)
  have hv := (scaled_arg_spec3 hs.le hs1).1
  have hmem : scaledMin3 s / s ^ 2 ∈ S := by
    refine ⟨scaledArg3 s / s, div_nonneg hv hs.le, ?_⟩
    apply (div_eq_iff (sq_pos_of_pos hs).ne').mpr
    rw [mul_comm, scaled_identity3, mul_div_cancel₀ _ hs.ne']
    rfl
  change sInf S = _
  exact le_antisymm
    (csInf_le ⟨_, hlower⟩ hmem)
    (le_csInf ⟨_, hmem⟩ hlower)

private lemma period_inf_le3 {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) : periodInf3 s ≤ periodPoly3 s t := by
  rw [period_inf_eq3 hs hs1]
  apply (div_le_iff₀ (sq_pos_of_pos hs)).mpr
  rw [mul_comm, scaled_identity3]
  exact scaled_min_le3 hs.le hs1 (mul_nonneg hs.le ht)

private lemma scaled_min_zero3 : scaledMin3 0 = -(1 / 3 : ℝ) := by
  norm_num [scaledMin3, scaledPoly3, scaledArg3]

private lemma scaled_min_one3 : scaledMin3 1 = 0 := by
  have he : scaledArg3 1 = 0 := by
    unfold scaledArg3
    rw [sub_self, mul_zero, add_zero, Real.sqrt_sq (by norm_num : 0 ≤ 4 * (1 : ℝ) / 3 - 1)]
    ring
  unfold scaledMin3
  rw [he]
  norm_num [scaledPoly3]

private lemma scaled_min_cont3 : Continuous scaledMin3 := by
  unfold scaledMin3 scaledPoly3 scaledArg3
  fun_prop

private lemma sr_range3 (P : PhysicalParams)
    (halpha : 0 < alphaEff P) (hgamma : 0 < P.gammaQF)
    {b : ℝ} (hb : 0 < b) (hlt : b < rhoEq P) :
    0 < Real.sqrt (b / rhoEq P) ∧ Real.sqrt (b / rhoEq P) < 1 := by
  have he := rho_eq_pos3 P halpha hgamma
  have hr := div_pos hb he
  have ht : b / rhoEq P < 1 := (div_lt_one he).mpr hlt
  exact ⟨Real.sqrt_pos.2 hr, by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hr.le ht⟩

private lemma period_pos3 (P : PhysicalParams)
    (halpha : 0 < alphaEff P) (hgamma : 0 < P.gammaQF)
    {b : ℝ} (hb : 0 < b) (hlt : b < rhoEq P) :
    0 < finitePeriodM P b := by
  obtain ⟨hs, hs1⟩ := sr_range3 P halpha hgamma hb hlt
  have hi := period_inf_le3 hs hs1.le (show (0 : ℝ) ≤ 0 from le_rfl)
  have hn : periodInf3 (Real.sqrt (b / rhoEq P)) < 0 := by
    unfold periodPoly3 at hi
    linarith
  change 0 < -(alphaEff P * b ^ 2 / 2) * periodInf3 (Real.sqrt (b / rhoEq P))
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos (by positivity)) hn

private lemma period_formula3 (P : PhysicalParams)
    (halpha : 0 < alphaEff P) (hgamma : 0 < P.gammaQF)
    {b : ℝ} (hb : 0 < b) (hlt : b < rhoEq P) :
    finitePeriodM P b =
      -(alphaEff P * b * rhoEq P / 2) * scaledMin3 (Real.sqrt (b / rhoEq P)) := by
  obtain ⟨hs, hs1⟩ := sr_range3 P halpha hgamma hb hlt
  have he := rho_eq_pos3 P halpha hgamma
  change -(alphaEff P * b ^ 2 / 2) * periodInf3 (Real.sqrt (b / rhoEq P)) = _
  rw [period_inf_eq3 hs hs1.le, Real.sq_sqrt (div_pos hb he).le]
  field_simp
  <;> ring

private lemma period_top_limit3 (P : PhysicalParams)
    (halpha : 0 < alphaEff P) (hgamma : 0 < P.gammaQF) :
    Tendsto (finitePeriodM P) (nhdsWithin (rhoEq P) (Set.Iio (rhoEq P))) (nhds 0) := by
  have he := rho_eq_pos3 P halpha hgamma
  let f : ℝ → ℝ := fun b =>
    -(alphaEff P * b * rhoEq P / 2) * scaledMin3 (Real.sqrt (b / rhoEq P))
  have hf : Continuous f := by
    unfold f
    exact (show Continuous (fun b : ℝ => -(alphaEff P * b * rhoEq P / 2)) by
      fun_prop).mul (scaled_min_cont3.comp
        (show Continuous (fun b : ℝ => Real.sqrt (b / rhoEq P)) by fun_prop))
  have hv : f (rhoEq P) = 0 := by
    dsimp [f]
    rw [div_self he.ne', Real.sqrt_one, scaled_min_one3, mul_zero]
  have ht : Tendsto f (nhdsWithin (rhoEq P) (Set.Iio (rhoEq P))) (nhds 0) := by
    rw [← hv]
    exact (hf.tendsto _).mono_left nhdsWithin_le_nhds
  apply ht.congr'
  have hpos : ∀ᶠ b in nhdsWithin (rhoEq P) (Set.Iio (rhoEq P)), 0 < b :=
    (eventually_gt_nhds he).filter_mono nhdsWithin_le_nhds
  filter_upwards [hpos, self_mem_nhdsWithin] with b hb hlt
  exact (period_formula3 P halpha hgamma hb hlt).symm

private lemma eq_energy_abs3 (P : PhysicalParams)
    (halpha : 0 < alphaEff P) (hgamma : 0 < P.gammaQF) :
    |eEq P| = alphaEff P * rhoEq P / 6 := by
  unfold eEq rhoEq
  rw [abs_of_neg (by
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (by norm_num) (by positivity)) (by positivity))]
  field_simp
  <;> ring

private lemma period_zero_limit3 (P : PhysicalParams)
    (halpha : 0 < alphaEff P) (hgamma : 0 < P.gammaQF) :
    Tendsto (fun b => finitePeriodM P b / b)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds |eEq P|) := by
  have he := rho_eq_pos3 P halpha hgamma
  let f : ℝ → ℝ := fun b =>
    -(alphaEff P * rhoEq P / 2) * scaledMin3 (Real.sqrt (b / rhoEq P))
  have hf : Continuous f := by
    unfold f
    exact continuous_const.mul (scaled_min_cont3.comp
      (show Continuous (fun b : ℝ => Real.sqrt (b / rhoEq P)) by fun_prop))
  have hv : f 0 = |eEq P| := by
    dsimp [f]
    rw [zero_div, Real.sqrt_zero, scaled_min_zero3, eq_energy_abs3 P halpha hgamma]
    ring
  have ht : Tendsto f (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds |eEq P|) := by
    rw [← hv]
    exact (hf.tendsto _).mono_left nhdsWithin_le_nhds
  apply ht.congr'
  have hlt : ∀ᶠ b in nhdsWithin (0 : ℝ) (Set.Ioi 0), b < rhoEq P :=
    (eventually_lt_nhds he).filter_mono nhdsWithin_le_nhds
  filter_upwards [hlt, self_mem_nhdsWithin] with b hbr hb
  change 0 < b at hb
  dsimp [f]
  rw [period_formula3 P halpha hgamma hb hbr]
  field_simp
  <;> ring

private lemma sr_formula3 (P : PhysicalParams)
    (halpha : 0 < alphaEff P) (hgamma : 0 < P.gammaQF)
    {b : ℝ} (hb : 0 ≤ b) :
    Real.sqrt (b / rhoEq P) =
      6 * P.gammaQF * Real.sqrt b / (5 * alphaEff P) := by
  rw [Real.sqrt_div hb, sqrt_eq3 P halpha hgamma]
  field_simp
  <;> ring

private lemma normalized_cost3 (P : PhysicalParams)
    (halpha : 0 < alphaEff P) (hgamma : 0 < P.gammaQF)
    {b : ℝ} (hb : 0 ≤ b) (t : ℝ) :
    cost3 P b (Real.sqrt b * t) =
      alphaEff P * b ^ 2 / 2 * (t - 1) ^ 2 *
        periodPoly3 (Real.sqrt (b / rhoEq P)) t := by
  have ha := Real.sq_sqrt hb
  rw [sr_formula3 P halpha hgamma hb]
  unfold cost3 periodPoly3
  generalize Real.sqrt b = a at ha ⊢
  rw [← ha]
  field_simp
  <;> ring

private lemma period_cost_bound3 (P : PhysicalParams)
    (halpha : 0 < alphaEff P) (hgamma : 0 < P.gammaQF)
    {b : ℝ} (hb : 0 < b) (hlt : b < rhoEq P)
    {A : ℝ} (hA : finitePeriodM P b ≤ A * b)
    {x : ℝ} (hx : 0 ≤ x) :
    -A * (x - Real.sqrt b) ^ 2 ≤ cost3 P b x := by
  let a := Real.sqrt b
  let t := x / a
  let s := Real.sqrt (b / rhoEq P)
  have ha : 0 < a := Real.sqrt_pos.mpr hb
  have hat : a * t = x := by
    dsimp [t]
    exact mul_div_cancel₀ _ ha.ne'
  have ha2 : a ^ 2 = b := Real.sq_sqrt hb.le
  have ht : 0 ≤ t := div_nonneg hx ha.le
  obtain ⟨hs, hs1⟩ := sr_range3 P halpha hgamma hb hlt
  have hi : periodInf3 s ≤ periodPoly3 s t := period_inf_le3 hs hs1.le ht
  have h1 := mul_le_mul_of_nonneg_left hi
    (show 0 ≤ alphaEff P * b ^ 2 / 2 * (t - 1) ^ 2 by positivity)
  have h2 := mul_le_mul_of_nonneg_right hA (sq_nonneg (t - 1))
  change -(alphaEff P * b ^ 2 / 2) * periodInf3 s * (t - 1) ^ 2 ≤
    A * b * (t - 1) ^ 2 at h2
  have hd : (x - a) ^ 2 = b * (t - 1) ^ 2 := by
    rw [← hat, ← ha2]
    ring
  have he : cost3 P b x =
      alphaEff P * b ^ 2 / 2 * (t - 1) ^ 2 * periodPoly3 s t := by
    calc
      _ = cost3 P b (a * t) := by rw [hat]
      _ = _ := normalized_cost3 P halpha hgamma hb.le t
  change -A * (x - a) ^ 2 ≤ _
  rw [hd, he]
  linarith only [h1, h2]

private lemma integral_pos_of_sq3 {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ f x) (hs : 0 < ∫ x, f x ^ 2 ∂μ) :
    0 < ∫ x, f x ∂μ := by
  have h0 := integral_nonneg_of_ae hn
  apply lt_of_le_of_ne h0
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hf).mp he.symm
  have hsq : (∫ x, f x ^ 2 ∂μ) = 0 := by
    calc
      _ = ∫ _ : X, (0 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hz] with x hx
        change f x = 0 at hx
        rw [hx]
        norm_num
      _ = 0 := integral_zero _ _
  exact hs.ne' hsq

private lemma finite_variance3 {L : BoxParams} (P : PhysicalParams)
    {b : ℝ} (hb : 0 < b) (ψ : TorusState3D L)
    (hm : torusMass ψ = b * L.vol) (hd : DiamagneticTorus P ψ) :
    let A := P.hbar ^ 2 * L.kMin ^ 2 / (4 * P.mass)
    let D := ∫ r in L.domain, (‖ψ.psi r‖ - Real.sqrt b) ^ 2
    A * D ≤ torusKinetic P ψ ∧
    (torusKinetic P ψ ≤ A * D → torusKinetic P ψ = 0) := by
  letI := box_finite3 L
  let a := Real.sqrt b
  let m := L.vol⁻¹ * (∫ r in L.domain, ‖ψ.psi r‖)
  let A := P.hbar ^ 2 * L.kMin ^ 2 / (4 * P.mass)
  let D := ∫ r in L.domain, (‖ψ.psi r‖ - a) ^ 2
  let W := ∫ r in L.domain, (‖ψ.psi r‖ - m) ^ 2
  change A * D ≤ torusKinetic P ψ ∧
    (torusKinetic P ψ ≤ A * D → torusKinetic P ψ = 0)
  have hv := vol_pos3 L
  have hk := kmin_pos3 L
  have hh := P.hhbar
  have hmass := P.hmass
  have ha : 0 < a := Real.sqrt_pos.mpr hb
  have ha2 : a ^ 2 = b := Real.sq_sqrt hb.le
  have hA : 0 < A := by dsimp [A]; positivity
  have hf : Integrable (fun r => ‖ψ.psi r‖) (volume.restrict L.domain) :=
    (ψ.memLp_psi.integrable (by norm_num)).norm
  have hf2 := norm_two3 ψ
  have hmass' : (∫ r in L.domain, ‖ψ.psi r‖ ^ 2) = b * L.vol := hm
  have hp : 0 < ∫ r in L.domain, ‖ψ.psi r‖ ^ 2 := by
    rw [hmass']
    exact mul_pos hb hv
  have hnorm := integral_pos_of_sq3 hf
    (Filter.Eventually.of_forall fun r => norm_nonneg (ψ.psi r)) hp
  have hmpos : 0 < m := mul_pos (inv_pos.mpr hv) hnorm
  have he : (∫ r in L.domain, ‖ψ.psi r‖) = m * L.vol := by
    dsimp [m]
    field_simp
  have hD : D = 2 * a * (a - m) * L.vol := by
    dsimp [D]
    rw [(shifted_square3 hf hf2 a).2, hmass', he, box_real3, ← ha2]
    ring
  have hW : W = (a ^ 2 - m ^ 2) * L.vol := by
    dsimp [W]
    rw [(shifted_square3 hf hf2 m).2, hmass', he, box_real3, ← ha2]
    ring
  have hD0 : 0 ≤ D := integral_nonneg fun _ => sq_nonneg _
  have ham : m ≤ a := by
    by_contra h
    have hneg : 2 * a * (a - m) * L.vol < 0 :=
      mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr (lt_of_not_ge h))) hv
    exact (not_lt_of_ge hD0) (hD ▸ hneg)
  have hdiff : 2 * W - D = 2 * m * (a - m) * L.vol := by
    rw [hD, hW]
    ring
  have hDW : D ≤ 2 * W := by
    apply sub_nonneg.mp
    rw [hdiff]
    exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ham)) hv.le
  obtain ⟨u, hu, hku⟩ := hd
  have hreal : ∀ r : Vec3, (u.psi r).im = 0 ∧ 0 ≤ (u.psi r).re := by
    intro r
    rw [hu]
    simp
  have hun : ∀ r, ‖u.psi r‖ = ‖ψ.psi r‖ := by
    intro r
    rw [hu, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hpo := (torus_parseval_and_rigidity P u).2.2.2.2 hreal
  simp only [hun] at hpo
  have hpo' : W ≤
      2 * P.mass / (P.hbar ^ 2 * L.kMin ^ 2) * torusKinetic P ψ := by
    exact hpo.trans (mul_le_mul_of_nonneg_left hku (by positivity))
  have hAW : A * (2 * W) ≤ torusKinetic P ψ := by
    calc
      _ ≤ A * (2 * (2 * P.mass / (P.hbar ^ 2 * L.kMin ^ 2) *
          torusKinetic P ψ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hpo' (by norm_num)) hA.le
      _ = _ := by
        dsimp [A]
        field_simp
        <;> ring
  refine ⟨(mul_le_mul_of_nonneg_left hDW hA.le).trans hAW, ?_⟩
  intro hrev
  have hDW' : 2 * W ≤ D := (mul_le_mul_iff_right₀ hA).mp (hAW.trans hrev)
  have heq : m = a := by
    apply le_antisymm ham
    by_contra h
    have hpos : 0 < 2 * m * (a - m) * L.vol :=
      mul_pos (mul_pos (by positivity) (sub_pos.mpr (lt_of_not_ge h))) hv
    linarith only [hdiff, hDW', hpos]
  rw [heq, sub_self, mul_zero, zero_mul] at hD
  rw [hD, mul_zero] at hrev
  exact le_antisymm hrev (kinetic_nonneg3 P ψ)

private lemma finite_uniform3 {L : BoxParams} (P : PhysicalParams)
    (halpha : 0 < alphaEff P) (hgamma : 0 < P.gammaQF)
    (c0 : ℝ) {b : ℝ} (hb : 0 < b) (hlt : b < rhoEq P)
    (hM : finitePeriodM P b ≤ (P.hbar ^ 2 * L.kMin ^ 2 / (4 * P.mass)) * b)
    (ψ : TorusState3D L) (hm : torusMass ψ = b * L.vol)
    (hd : DiamagneticTorus P ψ) :
    torusUniformEnergy L P c0 b ≤ torusEnergy P c0 ψ ∧
    (torusEnergy P c0 ψ = torusUniformEnergy L P c0 b ↔
      ∃ θ : ℝ, ∀ᵐ r ∂(volume.restrict L.domain),
        ψ.psi r = Complex.exp (Complex.I * (θ : ℂ)) * ((Real.sqrt b : ℝ) : ℂ)) := by
  letI := box_finite3 L
  let A := P.hbar ^ 2 * L.kMin ^ 2 / (4 * P.mass)
  let D := ∫ r in L.domain, (‖ψ.psi r‖ - Real.sqrt b) ^ 2
  have hf : Integrable (fun r => ‖ψ.psi r‖) (volume.restrict L.domain) :=
    (ψ.memLp_psi.integrable (by norm_num)).norm
  have hD := (shifted_square3 hf (norm_two3 ψ) (Real.sqrt b)).1
  have hcost := cost_integrable3 P b ψ hm
  have hlow : -A * D ≤ (∫ r in L.domain, cost3 P b ‖ψ.psi r‖) := by
    dsimp [D]
    rw [← integral_const_mul]
    exact integral_mono (hD.const_mul (-A)) hcost
      (fun r => period_cost_bound3 P halpha hgamma hb hlt hM (norm_nonneg _))
  have hv := vol_pos3 L
  have hC := P.hCdd
  have hax : 0 ≤ P.Cdd / (2 * L.vol) * axialSum3 ψ :=
    mul_nonneg (by positivity) (axial_nonneg3 _)
  have hvp : A * D ≤ torusKinetic P ψ ∧
      (torusKinetic P ψ ≤ A * D → torusKinetic P ψ = 0) :=
    finite_variance3 P hb ψ hm hd
  have he := energy_cost3 P c0 hb.le ψ hm
  refine ⟨?_, ?_, energy_of_phase3 P c0 hb.le ψ hm⟩
  · linarith only [he, hlow, hax, hvp.1]
  · intro heq
    apply phase_of_kinetic3 P hb.le ψ hm
    apply hvp.2
    linarith only [he, hlow, hax, heq]

private lemma rho1_moments3 {L : BoxParams} (ψ : TorusState3D L) :
    Integrable (rho1Avg ψ) (volume.restrict (Set.Ioc 0 L.Lx)) ∧
    Integrable (fun x => Real.sqrt (rho1Avg ψ x))
      (volume.restrict (Set.Ioc 0 L.Lx)) ∧
    (∫ x in Set.Ioc 0 L.Lx, rho1Avg ψ x) =
      torusMass ψ / (L.Ly * L.Lz) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 L.Lx)
  let ν : Measure (ℝ × ℝ) :=
    (volume.restrict (Set.Ico 0 L.Ly)).prod
      (volume.restrict (Set.Ico 0 L.Lz))
  let f : ℝ × ℝ × ℝ → ℝ := fun p => ‖ψ.psi (xyz3 p)‖ ^ 2
  have hp : MeasurePreserving xyz3 (μ.prod ν)
      (volume.restrict L.domain) := by
    simpa only [μ, ν, BoxParams.domain, Set.mem_Ico, and_assoc] using
      xyz_measure3 L.Lx (Set.Ico 0 L.Ly) (Set.Ico 0 L.Lz)
        measurableSet_Ico measurableSet_Ico
  obtain ⟨hfi, hmass⟩ := xyz_integral3 hp (norm_two3 ψ)
  have hf : Integrable f (μ.prod ν) := hfi
  have hslice : ∀ᵐ x ∂μ, Integrable (fun p => f (x, p)) ν := by
    first
    | exact hf.prod_right_ae
    | exact hf.prod_left_ae
  have hint : Integrable (fun x => ∫ p, f (x, p) ∂ν) μ := by
    first
    | exact hf.integral_prod_left
    | exact hf.integral_prod_right
  have he : rho1Avg ψ =ᵐ[μ]
      (fun x => (L.Ly * L.Lz)⁻¹ * ∫ p, f (x, p) ∂ν) := by
    filter_upwards [hslice] with x hx
    unfold rho1Avg
    dsimp only [ν] at hx ⊢
    rw [integral_prod _ hx]
    simp only [intervalIntegral.integral_of_le L.hLy.le,
      intervalIntegral.integral_of_le L.hLz.le, integral_Ico_eq_integral_Ioc]
    rfl
  have hr : Integrable (rho1Avg ψ) μ :=
    (hint.const_mul ((L.Ly * L.Lz)⁻¹)).congr he.symm
  have hs : Integrable (fun x => Real.sqrt (rho1Avg ψ x)) μ := by
    have hc : Integrable (fun _ : ℝ => (1 : ℝ)) μ := integrable_const _
    refine (hr.abs.add hc).mono'
      (Real.continuous_sqrt.comp_aestronglyMeasurable hr.aestronglyMeasurable) ?_
    apply Filter.Eventually.of_forall
    intro x
    change ‖Real.sqrt (rho1Avg ψ x)‖ ≤ |rho1Avg ψ x| + 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith only [le_abs_self (rho1Avg ψ x), abs_nonneg (rho1Avg ψ x),
      sq_nonneg |rho1Avg ψ x|]
  refine ⟨hr, hs, ?_⟩
  change (∫ x, rho1Avg ψ x ∂μ) = torusMass ψ / (L.Ly * L.Lz)
  have hm : torusMass ψ = ∫ p, f p ∂μ.prod ν := hmass
  rw [integral_congr_ae he, integral_const_mul, ← integral_prod f hf, ← hm]
  ring

private lemma leggett_young3 {b u y : ℝ} (hb : 0 < b) (hu : 0 ≤ u) (hy : 0 < y) :
    3 * u * b ≤ 2 * b * Real.sqrt y + u ^ 3 * (b / y) := by
  have hs := Real.sq_sqrt hy.le
  have hp : 0 ≤ b * (Real.sqrt y - u) ^ 2 * (2 * Real.sqrt y + u) := by
    positivity
  apply (mul_le_mul_iff_left₀ hy).mp
  rw [add_mul, mul_assoc (u ^ 3), div_mul_cancel₀ _ hy.ne']
  generalize Real.sqrt y = a at hs hp ⊢
  rw [← hs]
  linarith only [hp]

private lemma leggett_square3 {b y D : ℝ} (hb : 0 < b) (hy : 0 < y) :
    2 * D * |y / b - 1| ≤
      (D ^ 2 / b) * y + y / b - 2 + b / y := by
  have he : |y / b - 1| = |y - b| / b := by
    rw [show y / b - 1 = (y - b) / b by field_simp,
      abs_div, abs_of_pos hb]
  rw [he]
  have hs := sq_nonneg (D * y - |y - b|)
  have ha := sq_abs (y - b)
  field_simp
  <;> nlinarith only [hs, ha]

private lemma leggett_integral3 {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} {b l : ℝ}
    (hb : 0 < b) (hl : 0 < l) (hμ : μ.real Set.univ = l)
    (hf : Integrable f μ) (hr : Integrable (fun x => Real.sqrt (f x)) μ)
    (hm : (∫ x, f x ∂μ) = b * l)
    (hpos : ∀ᵐ x ∂μ, 0 < f x)
    (hi : Integrable (fun x => b / f x) μ) :
    let u := l⁻¹ * (∫ x, Real.sqrt (f x) ∂μ)
    let B := l⁻¹ * (∫ x, b / f x ∂μ)
    let D := l⁻¹ * (∫ x, |f x / b - 1| ∂μ)
    0 < B ∧ B⁻¹ ≤ u ^ 2 / b ∧ D ^ 2 + 1 ≤ B := by
  let u := l⁻¹ * (∫ x, Real.sqrt (f x) ∂μ)
  let B := l⁻¹ * (∫ x, b / f x ∂μ)
  let D := l⁻¹ * (∫ x, |f x / b - 1| ∂μ)
  change 0 < B ∧ B⁻¹ ≤ u ^ 2 / b ∧ D ^ 2 + 1 ≤ B
  have huI : (∫ x, Real.sqrt (f x) ∂μ) = u * l := by
    dsimp [u]
    field_simp
  have hBI : (∫ x, b / f x ∂μ) = B * l := by
    dsimp [B]
    field_simp
  have hDI : (∫ x, |f x / b - 1| ∂μ) = D * l := by
    dsimp [D]
    field_simp
  have hsq : 0 < ∫ x, Real.sqrt (f x) ^ 2 ∂μ := by
    have he : (∫ x, Real.sqrt (f x) ^ 2 ∂μ) = ∫ x, f x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hpos] with x hx
      exact Real.sq_sqrt hx.le
    rw [he, hm]
    exact mul_pos hb hl
  have hu : 0 < u := mul_pos (inv_pos.mpr hl)
    (integral_pos_of_sq3 hr
      (Filter.Eventually.of_forall fun x => Real.sqrt_nonneg (f x)) hsq)
  have h1 : Integrable (fun x => f x / b) μ := hf.div_const b
  have h2 : Integrable (fun _ : X => (1 : ℝ)) μ := integrable_const _
  have h3 : Integrable (fun _ : X => (2 : ℝ)) μ := integrable_const _
  have habs : Integrable (fun x => |f x / b - 1|) μ := (h1.sub h2).abs
  have hquad :
      (∫ x, 2 * D * |f x / b - 1| ∂μ) ≤
      (∫ x, (D ^ 2 / b) * f x + f x / b - 2 + b / f x ∂μ) := by
    apply integral_mono_ae (habs.const_mul (2 * D))
      ((((hf.const_mul (D ^ 2 / b)).add h1).sub h3).add hi)
    filter_upwards [hpos] with x hx
    exact leggett_square3 hb hx
  have hsum : Integrable (fun x => D ^ 2 / b * f x + f x / b) μ :=
    (hf.const_mul (D ^ 2 / b)).add h1
  have hsub : Integrable (fun x => D ^ 2 / b * f x + f x / b - 2) μ :=
    hsum.sub h3
  rw [integral_const_mul,
    integral_add hsub hi,
    integral_sub hsum h3,
    integral_add (hf.const_mul (D ^ 2 / b)) h1,
    integral_const_mul, integral_div, integral_const, smul_eq_mul,
    hμ, hm, hBI, hDI] at hquad
  have hDb : D ^ 2 + 1 ≤ B := by
    have he1 : D ^ 2 / b * (b * l) = D ^ 2 * l := by
      field_simp
    have he2 : b * l / b = l := by
      field_simp
    rw [he1, he2] at hquad
    apply (mul_le_mul_iff_left₀ hl).mp
    linarith only [hquad]
  have hB : 0 < B := by nlinarith only [hDb, sq_nonneg D]
  have hyoung :
      (∫ _ : X, 3 * u * b ∂μ) ≤
      (∫ x, 2 * b * Real.sqrt (f x) + u ^ 3 * (b / f x) ∂μ) := by
    apply integral_mono_ae (integrable_const _)
      ((hr.const_mul (2 * b)).add (hi.const_mul (u ^ 3)))
    filter_upwards [hpos] with x hx
    exact leggett_young3 hb hu.le hx
  rw [integral_const, smul_eq_mul, hμ,
    integral_add (hr.const_mul (2 * b)) (hi.const_mul (u ^ 3)),
    integral_const_mul, integral_const_mul, huI, hBI] at hyoung
  have hbu : b ≤ u ^ 2 * B := by
    apply (mul_le_mul_iff_left₀ (mul_pos hu hl)).mp
    linarith only [hyoung]
  refine ⟨hB, ?_, hDb⟩
  rw [inv_eq_one_div]
  exact (div_le_div_iff₀ hB hb).mpr (by simpa using hbu)

private lemma leggett_bounds3 {L : BoxParams} {b fs : ℝ}
    (hb : 0 < b) (ψ : TorusState3D L)
    (hm : torusMass ψ = b * L.vol)
    (hfs : 0 ≤ fs) (hleg : fs ≤ leggettUpperBound ψ b) :
    leggettUpperBound ψ b ≤ (uBar1 ψ) ^ 2 / b ∧
    fs * (L.Lx⁻¹ * intervalIntegral (fun x => |rho1Avg ψ x / b - 1|)
      0 L.Lx volume) ^ 2 ≤ 1 - fs := by
  have hx := L.hLx
  have hy := L.hLy
  have hz := L.hLz
  unfold leggettUpperBound at hleg ⊢
  split_ifs at hleg ⊢ with h
  · obtain ⟨hf, hr, hmass⟩ := rho1_moments3 ψ
    have hreal : (volume.restrict (Set.Ioc (0 : ℝ) L.Lx)).real Set.univ = L.Lx := by
      simp [Measure.real, Real.volume_Ioc, hx.le]
    have hm' : (∫ x in Set.Ioc 0 L.Lx, rho1Avg ψ x) = b * L.Lx := by
      rw [hmass, hm]
      unfold BoxParams.vol
      field_simp
      <;> ring
    have hi : Integrable (fun x => b / rho1Avg ψ x)
        (volume.restrict (Set.Ioc 0 L.Lx)) := h.1.1
    have hh := leggett_integral3 hb hx hreal hf hr hm' h.2 hi
    let B := L.Lx⁻¹ * (∫ x in Set.Ioc 0 L.Lx, b / rho1Avg ψ x)
    let D := L.Lx⁻¹ * (∫ x in Set.Ioc 0 L.Lx, |rho1Avg ψ x / b - 1|)
    have hB : 0 < B := hh.1
    have hD : D ^ 2 + 1 ≤ B := hh.2.2
    rw [intervalIntegral.integral_of_le hx.le] at hleg
    unfold uBar1
    rw [intervalIntegral.integral_of_le hx.le,
      intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_of_le hx.le]
    refine ⟨hh.2.1, ?_⟩
    change fs * D ^ 2 ≤ 1 - fs
    change fs ≤ B⁻¹ at hleg
    have hmul := mul_le_mul_of_nonneg_left hD hfs
    have hone : fs * B ≤ 1 := by
      rw [inv_eq_one_div] at hleg
      exact (le_div_iff₀ hB).mp hleg
    linarith only [hmul, hone]
  · have he := le_antisymm hleg hfs
    rw [he]
    exact ⟨div_nonneg (sq_nonneg _) hb.le, by simp⟩

private lemma cross_integral3 {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ}
    (hf : Integrable (fun x => f x ^ 2) μ)
    (hg : Integrable (fun x => g x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ)
    (hB : 0 < ∫ x, g x ^ 2 ∂μ) :
    (∫ x, f x * g x ∂μ) ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  let A := ∫ x, f x ^ 2 ∂μ
  let B := ∫ x, g x ^ 2 ∂μ
  let C := ∫ x, f x * g x ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have h1 := hf.const_mul (B ^ 2)
  have h2 := hfg.const_mul (2 * B * C)
  have h3 := hg.const_mul (C ^ 2)
  have h12 : Integrable (fun x => B ^ 2 * f x ^ 2 -
      2 * B * C * (f x * g x)) μ := h1.sub h2
  have hn : 0 ≤ ∫ x, B ^ 2 * f x ^ 2 -
      2 * B * C * (f x * g x) + C ^ 2 * g x ^ 2 ∂μ := by
    apply integral_nonneg
    intro x
    change 0 ≤ B ^ 2 * f x ^ 2 - 2 * B * C * (f x * g x) + C ^ 2 * g x ^ 2
    nlinarith only [sq_nonneg (B * f x - C * g x)]
  rw [integral_add h12 h3, integral_sub h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul] at hn
  change 0 ≤ B ^ 2 * A - 2 * B * C * C + C ^ 2 * B at hn
  change 0 < B at hB
  have hsq : C ^ 2 ≤ A * B := by
    apply (mul_le_mul_iff_right₀ hB).mp
    linarith only [hn]
  change C ≤ Real.sqrt A * Real.sqrt B
  rw [← Real.sqrt_mul hA]
  exact (le_abs_self C).trans (by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq)

private lemma integral_mean_square3 {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}
    (ha : 0 < μ.real Set.univ)
    (hf : Integrable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ μ.real Set.univ * (∫ x, f x ^ 2 ∂μ) := by
  let a := μ.real Set.univ
  let m := ∫ x, f x ∂μ
  have h : 0 ≤ ∫ x, (f x - m / a) ^ 2 ∂μ :=
    integral_nonneg fun _ => sq_nonneg _
  rw [(shifted_square3 hf hf2 (m / a)).2] at h
  change 0 ≤ (∫ x, f x ^ 2 ∂μ) - 2 * (m / a) * m + a * (m / a) ^ 2 at h
  change 0 < a at ha
  change m ^ 2 ≤ a * (∫ x, f x ^ 2 ∂μ)
  have he : a * ((∫ x, f x ^ 2 ∂μ) - 2 * (m / a) * m + a * (m / a) ^ 2) =
      a * (∫ x, f x ^ 2 ∂μ) - m ^ 2 := by
    field_simp
    <;> ring
  exact sub_nonneg.mp (he ▸ mul_nonneg ha.le h)

private lemma integral_minkowski3 {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : X × Y → ℝ} {q : X → ℝ}
    (ha : 0 < μ.real Set.univ)
    (hf : Integrable f (μ.prod ν))
    (hf2 : Integrable (fun p => f p ^ 2) (μ.prod ν))
    (hq : Integrable q μ)
    (he : ∀ᵐ x ∂μ, Real.sqrt (∫ y, f (x, y) ^ 2 ∂ν) = q x) :
    Integrable (fun y => (∫ x, f (x, y) ∂μ) ^ 2) ν ∧
    (∫ y, (∫ x, f (x, y) ∂μ) ^ 2 ∂ν) ≤ (∫ x, q x ∂μ) ^ 2 := by
  let m := fun y => ∫ x, f (x, y) ∂μ
  have hm : Integrable m ν := by
    first
    | exact hf.integral_prod_right
    | exact hf.integral_prod_left
  have h2 : Integrable (fun y => ∫ x, f (x, y) ^ 2 ∂μ) ν := by
    first
    | exact hf2.integral_prod_right
    | exact hf2.integral_prod_left
  have hfa : ∀ᵐ y ∂ν, Integrable (fun x => f (x, y)) μ := by
    first
    | exact hf.prod_left_ae
    | exact hf.prod_right_ae
  have h2a : ∀ᵐ y ∂ν, Integrable (fun x => f (x, y) ^ 2) μ := by
    first
    | exact hf2.prod_left_ae
    | exact hf2.prod_right_ae
  have hm2 : Integrable (fun y => m y ^ 2) ν := by
    have hmeas : AEStronglyMeasurable (fun y => m y ^ 2) ν := by
      simp only [pow_two]
      exact hm.aestronglyMeasurable.mul hm.aestronglyMeasurable
    refine (h2.const_mul (μ.real Set.univ)).mono' hmeas ?_
    filter_upwards [hfa, h2a] with y hy hy2
    change ‖m y ^ 2‖ ≤ μ.real Set.univ * (∫ x, f (x, y) ^ 2 ∂μ)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact integral_mean_square3 ha hy hy2
  refine ⟨hm2, ?_⟩
  let B := ∫ y, m y ^ 2 ∂ν
  change B ≤ (∫ x, q x ∂μ) ^ 2
  by_cases hB : 0 < B
  · have hone : Integrable (fun _ : X => (1 : ℝ)) μ := integrable_const _
    have hml : Integrable (fun p : X × Y => m p.2) (μ.prod ν) := by
      simpa only [one_mul] using hone.mul_prod hm
    have hm2l : Integrable (fun p : X × Y => m p.2 ^ 2) (μ.prod ν) := by
      simpa only [one_mul] using hone.mul_prod hm2
    have hc : Integrable (fun p => f p * m p.2) (μ.prod ν) := by
      refine (hf2.add hm2l).mono'
        (hf.aestronglyMeasurable.mul hml.aestronglyMeasurable) ?_
      apply Filter.Eventually.of_forall
      intro p
      change ‖f p * m p.2‖ ≤ f p ^ 2 + m p.2 ^ 2
      rw [Real.norm_eq_abs, abs_le]
      constructor <;>
        nlinarith only [sq_nonneg (f p + m p.2), sq_nonneg (f p - m p.2),
          sq_nonneg (f p), sq_nonneg (m p.2)]
    have hci : Integrable (fun x => ∫ y, f (x, y) * m y ∂ν) μ := by
      first
      | exact hc.integral_prod_left
      | exact hc.integral_prod_right
    have hca : ∀ᵐ x ∂μ, Integrable (fun y => f (x, y) * m y) ν := by
      first
      | exact hc.prod_right_ae
      | exact hc.prod_left_ae
    have hf2a : ∀ᵐ x ∂μ, Integrable (fun y => f (x, y) ^ 2) ν := by
      first
      | exact hf2.prod_right_ae
      | exact hf2.prod_left_ae
    have hce : (∫ x, ∫ y, f (x, y) * m y ∂ν ∂μ) = B := by
      calc
        _ = ∫ p, f p * m p.2 ∂μ.prod ν := (integral_prod _ hc).symm
        _ = ∫ y, ∫ x, f (x, y) * m y ∂μ ∂ν := integral_prod_symm _ hc
        _ = B := by
          apply integral_congr_ae
          apply Filter.Eventually.of_forall
          intro y
          change (∫ x, f (x, y) * m y ∂μ) = m y ^ 2
          rw [integral_mul_const]
          exact (pow_two (m y)).symm
    have hbound : (∫ x, ∫ y, f (x, y) * m y ∂ν ∂μ) ≤
        ∫ x, q x * Real.sqrt B ∂μ := by
      apply integral_mono_ae hci (hq.mul_const _)
      filter_upwards [hca, hf2a, he] with x hx hx2 heq
      have h := cross_integral3 hx2 hm2 hx hB
      rw [heq] at h
      exact h
    rw [hce, integral_mul_const] at hbound
    nlinarith only [hbound, Real.sq_sqrt hB.le,
      sq_nonneg ((∫ x, q x ∂μ) - Real.sqrt B)]
  · exact (le_of_not_gt hB).trans (sq_nonneg _)

private noncomputable abbrev transverseMeasure3 (L : BoxParams) : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ico 0 L.Ly)).prod
    (volume.restrict (Set.Ico 0 L.Lz))

private lemma box_product3 (L : BoxParams) :
    MeasurePreserving xyz3
      ((volume.restrict (Set.Ioc 0 L.Lx)).prod (transverseMeasure3 L))
      (volume.restrict L.domain) := by
  simpa only [transverseMeasure3, BoxParams.domain, Set.mem_Ico, and_assoc] using
    xyz_measure3 L.Lx (Set.Ico 0 L.Ly) (Set.Ico 0 L.Lz)
      measurableSet_Ico measurableSet_Ico

private lemma projection_bound3 {L : BoxParams} (ψ : TorusState3D L) :
    Integrable (fun p => (∫ x in Set.Ioc 0 L.Lx,
      ‖ψ.psi (xyz3 (x, p))‖) ^ 2) (transverseMeasure3 L) ∧
    (∫ p, (∫ x in Set.Ioc 0 L.Lx, ‖ψ.psi (xyz3 (x, p))‖) ^ 2
      ∂transverseMeasure3 L) ≤
      L.Ly * L.Lz * (L.Lx * uBar1 ψ) ^ 2 := by
  letI := box_finite3 L
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 L.Lx)
  let ν := transverseMeasure3 L
  let A := L.Ly * L.Lz
  let f := fun p : ℝ × ℝ × ℝ => ‖ψ.psi (xyz3 p)‖
  have hx := L.hLx
  have hA : 0 < A := mul_pos L.hLy L.hLz
  have ha : 0 < μ.real Set.univ := by
    simpa [μ, Measure.real, Real.volume_Ioc, hx.le] using hx
  have hf : Integrable f (μ.prod ν) :=
    (xyz_integral3 (box_product3 L)
      (ψ.memLp_psi.integrable (by norm_num)).norm).1
  have hf2 : Integrable (fun p => f p ^ 2) (μ.prod ν) :=
    (xyz_integral3 (box_product3 L) (norm_two3 ψ)).1
  have hslice : ∀ᵐ x ∂μ, Integrable (fun p => f (x, p) ^ 2) ν := by
    first
    | exact hf2.prod_right_ae
    | exact hf2.prod_left_ae
  have hq : Integrable (fun x => Real.sqrt A * Real.sqrt (rho1Avg ψ x)) μ :=
    (rho1_moments3 ψ).2.1.const_mul _
  have he : ∀ᵐ x ∂μ, Real.sqrt (∫ p, f (x, p) ^ 2 ∂ν) =
      Real.sqrt A * Real.sqrt (rho1Avg ψ x) := by
    filter_upwards [hslice] with x hxi
    have hr : rho1Avg ψ x = A⁻¹ * ∫ p, f (x, p) ^ 2 ∂ν := by
      unfold rho1Avg
      dsimp only [ν, transverseMeasure3] at hxi ⊢
      rw [integral_prod _ hxi]
      simp only [intervalIntegral.integral_of_le L.hLy.le,
        intervalIntegral.integral_of_le L.hLz.le, integral_Ico_eq_integral_Ioc]
      rfl
    rw [← Real.sqrt_mul hA.le, hr, mul_inv_cancel_left₀ hA.ne']
  obtain ⟨hi, h⟩ := integral_minkowski3 ha hf hf2 hq he
  refine ⟨hi, h.trans ?_⟩
  rw [integral_const_mul, mul_pow, Real.sq_sqrt hA.le]
  unfold uBar1
  rw [intervalIntegral.integral_of_le hx.le, mul_inv_cancel_left₀ hx.ne']

private lemma torus_grad_integrable3 {L : BoxParams}
    (ψ : TorusState3D L) (j : Fin 3) :
    Integrable (fun r => ‖ψ.grad r j‖ ^ 2) (volume.restrict L.domain) := by
  have h := (ψ.memLp_grad j).integrable_norm_rpow (by norm_num) (by norm_num)
  have e : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num
  rw [e] at h
  simpa only [Real.rpow_natCast] using h

private noncomputable abbrev segmentMeasure3 (a : ℝ) : Measure ℝ :=
  volume.restrict (Set.Ioc 0 a)

private noncomputable def mode3 (a : ℝ) (n : ℤ) (x : ℝ) : ℂ :=
  AddCircle.fourier (-n) (x : AddCircle a)

private noncomputable def modeRate3 (a : ℝ) (n : ℤ) : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I * ((-n : ℤ) : ℂ) / (a : ℂ)

private lemma mode_norm3 (a : ℝ) (n : ℤ) (x : ℝ) :
    ‖mode3 a n x‖ = 1 := by
  unfold mode3
  rw [AddCircle.fourier_apply, Circle.norm_coe]

private lemma mode_exp3 {a : ℝ} (ha : 0 < a) (n : ℤ) (x : ℝ) :
    mode3 a n x = Complex.exp (modeRate3 a n * (x : ℂ)) := by
  letI : Fact (0 < a) := ⟨ha⟩
  unfold mode3 modeRate3
  rw [AddCircle.fourier_coe_apply]
  congr 1
  push_cast
  <;> ring

private lemma mode_cont3 {a : ℝ} (ha : 0 < a) (n : ℤ) :
    Continuous (mode3 a n) := by
  rw [show mode3 a n = fun x : ℝ => Complex.exp (modeRate3 a n * (x : ℂ)) from
    funext (mode_exp3 ha n)]
  fun_prop

private lemma mode_period3 (a : ℝ) (n : ℤ) (x : ℝ) :
    mode3 a n (x + a) = mode3 a n x := by
  simp [mode3, AddCircle.coe_add]

private lemma mode_coeff3 {a : ℝ} (ha : 0 < a) (f : ℝ → ℂ) (n : ℤ) :
    AddCircle.fourierCoeffOn ha f n =
      a⁻¹ • (∫ x in Set.Ioc 0 a, mode3 a n x * f x) := by
  rw [AddCircle.fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le ha.le]
  have h0 : a - 0 = a := sub_zero a
  simp only [one_div, smul_eq_mul, mode3, h0]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  have h1 : (@AddCircle.fourier (a - 0) (-n)) (x : AddCircle (a - 0)) =
      (@AddCircle.fourier a (-n)) (x : AddCircle a) := by
    haveI : Fact (0 < a - 0) := ⟨by linarith⟩
    haveI : Fact (0 < a) := ⟨ha⟩
    rw [AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply, h0]
  rw [h1]

private lemma mode_parseval3 {a : ℝ} (ha : 0 < a) {f : ℝ → ℂ}
    (hf : MemLp f 2 (segmentMeasure3 a)) :
    HasSum (fun n : ℤ => ‖AddCircle.fourierCoeffOn ha f n‖ ^ 2)
      (a⁻¹ * (∫ x in Set.Ioc 0 a, ‖f x‖ ^ 2)) := by
  simpa only [sub_zero, one_div, smul_eq_mul,
    intervalIntegral.integral_of_le ha.le] using
    AddCircle.hasSum_sq_fourierCoeffOn ha hf

private lemma mode_unique3 {a : ℝ} (ha : 0 < a) {f : ℝ → ℂ}
    (hf : Integrable f (segmentMeasure3 a))
    (hf2 : Integrable (fun x => ‖f x‖ ^ 2) (segmentMeasure3 a))
    (hz : ∀ n : ℤ, (∫ x in Set.Ioc 0 a, mode3 a n x * f x) = 0) :
    f =ᵐ[segmentMeasure3 a] (fun _ => 0) := by
  have hm : MemLp f 2 (segmentMeasure3 a) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr hf2
  have hc (n : ℤ) : AddCircle.fourierCoeffOn ha f n = 0 := by
    rw [mode_coeff3, hz, smul_zero]
  have he := (mode_parseval3 ha hm).tsum_eq.symm
  simp only [hc, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), tsum_zero] at he
  have hi : (∫ x in Set.Ioc 0 a, ‖f x‖ ^ 2) = 0 :=
    (mul_eq_zero.mp he).resolve_left (inv_ne_zero ha.ne')
  have hn : 0 ≤ᵐ[segmentMeasure3 a] (fun x => ‖f x‖ ^ 2) :=
    Filter.Eventually.of_forall fun _ => sq_nonneg _
  have h := (integral_eq_zero_iff_of_nonneg_ae hn hf2).mp hi
  filter_upwards [h] with x hx
  change ‖f x‖ ^ 2 = 0 at hx
  exact norm_eq_zero.mp (by nlinarith only [hx])

private lemma mode_mul_integrable3 {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f w : X → ℂ}
    (hf : Integrable f μ) (hw : AEStronglyMeasurable w μ)
    (hn : ∀ x, ‖w x‖ = 1) :
    Integrable (fun x => w x * f x) μ := by
  refine hf.mono (hw.mul hf.aestronglyMeasurable) ?_
  apply Filter.Eventually.of_forall
  intro x
  change ‖w x * f x‖ ≤ ‖f x‖
  rw [norm_mul, hn, one_mul]

private lemma complex_marginal3 {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : X × Y → ℂ} (ha : 0 < μ.real Set.univ)
    (hf : Integrable f (μ.prod ν))
    (hf2 : Integrable (fun p => ‖f p‖ ^ 2) (μ.prod ν)) :
    Integrable (fun y => ∫ x, f (x, y) ∂μ) ν ∧
    Integrable (fun y => ‖∫ x, f (x, y) ∂μ‖ ^ 2) ν := by
  have hm := hf.integral_prod_right
  refine ⟨hm, ?_⟩
  have hmeas : AEStronglyMeasurable
      (fun y => ‖∫ x, f (x, y) ∂μ‖ ^ 2) ν := by
    simp only [pow_two]
    exact hm.aestronglyMeasurable.norm.mul hm.aestronglyMeasurable.norm
  refine (hf2.integral_prod_right.const_mul (μ.real Set.univ)).mono' hmeas ?_
  filter_upwards [hf.prod_left_ae, hf2.prod_left_ae] with y hy hy2
  change ‖‖∫ x, f (x, y) ∂μ‖ ^ 2‖ ≤
    μ.real Set.univ * (∫ x, ‖f (x, y)‖ ^ 2 ∂μ)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  refine le_trans ?_ (integral_mean_square3 ha hy.norm hy2)
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_integral_le_integral_norm _) 2

private noncomputable def modeMarginal3 {Y : Type*}
    (a : ℝ) (n : ℤ) (f : ℝ × Y → ℂ) (y : Y) : ℂ :=
  ∫ x in Set.Ioc 0 a, mode3 a n x * f (x, y)

private lemma mode_marginal3 {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν] {a : ℝ} (ha : 0 < a)
    (n : ℤ) {f : ℝ × Y → ℂ}
    (hf : Integrable f ((segmentMeasure3 a).prod ν))
    (hf2 : Integrable (fun p => ‖f p‖ ^ 2) ((segmentMeasure3 a).prod ν)) :
    Integrable (modeMarginal3 a n f) ν ∧
    Integrable (fun y => ‖modeMarginal3 a n f y‖ ^ 2) ν ∧
    ∀ w : Y → ℂ, AEStronglyMeasurable w ν → (∀ y, ‖w y‖ = 1) →
      (∫ p, w p.2 * (mode3 a n p.1 * f p) ∂(segmentMeasure3 a).prod ν) =
      (∫ y, w y * modeMarginal3 a n f y ∂ν) := by
  let F := fun p : ℝ × Y => mode3 a n p.1 * f p
  have hF : Integrable F ((segmentMeasure3 a).prod ν) :=
    mode_mul_integrable3 hf
      ((mode_cont3 ha n).measurable.comp measurable_fst).aestronglyMeasurable
      (fun p => mode_norm3 a n p.1)
  have hF2 : Integrable (fun p => ‖F p‖ ^ 2) ((segmentMeasure3 a).prod ν) := by
    simpa only [F, norm_mul, mode_norm3, one_mul] using hf2
  have hreal : 0 < (segmentMeasure3 a).real Set.univ := by
    simpa [segmentMeasure3, Measure.real, Real.volume_Ioc, ha.le] using ha
  obtain ⟨hi, hi2⟩ := complex_marginal3 hreal hF hF2
  refine ⟨hi, hi2, ?_⟩
  intro w hw hwn
  have hwF : Integrable (fun p : ℝ × Y => w p.2 * F p)
      ((segmentMeasure3 a).prod ν) :=
    mode_mul_integrable3 hF hw.comp_snd (fun p => hwn p.2)
  change (∫ p, w p.2 * F p ∂(segmentMeasure3 a).prod ν) = _
  rw [integral_prod_symm _ hwF]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  change (∫ x, w y * F (x, y) ∂segmentMeasure3 a) =
    w y * modeMarginal3 a n f y
  rw [integral_const_mul]
  rfl

private lemma plane_modes_unique3 {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℝ × ℝ → ℂ}
    (hf : Integrable f ((segmentMeasure3 a).prod (segmentMeasure3 b)))
    (hf2 : Integrable (fun p => ‖f p‖ ^ 2)
      ((segmentMeasure3 a).prod (segmentMeasure3 b)))
    (hz : ∀ m k : ℤ,
      (∫ p, mode3 b k p.2 * (mode3 a m p.1 * f p)
        ∂(segmentMeasure3 a).prod (segmentMeasure3 b)) = 0) :
    f =ᵐ[(segmentMeasure3 a).prod (segmentMeasure3 b)] (fun _ => 0) := by
  have hm (m : ℤ) :
      modeMarginal3 a m f =ᵐ[segmentMeasure3 b] (fun _ => 0) := by
    obtain ⟨hi, hi2, he⟩ := mode_marginal3 ha m hf hf2
    apply mode_unique3 hb hi hi2
    intro k
    exact (he (mode3 b k) (mode_cont3 hb k).aestronglyMeasurable
      (mode_norm3 b k)).symm.trans (hz m k)
  have hall : ∀ᵐ y ∂segmentMeasure3 b, ∀ m : ℤ, modeMarginal3 a m f y = 0 :=
    ae_all_iff.mpr hm
  have hslice : ∀ᵐ y ∂segmentMeasure3 b,
      (fun x => f (x, y)) =ᵐ[segmentMeasure3 a] (fun _ => 0) := by
    filter_upwards [hf.prod_left_ae, hf2.prod_left_ae, hall] with y hy hy2 he
    exact mode_unique3 ha hy hy2 he
  have hzero :
      (∫ p, ‖f p‖ ∂(segmentMeasure3 a).prod (segmentMeasure3 b)) = 0 := by
    rw [integral_prod_symm _ hf.norm]
    calc
      _ = ∫ _ : ℝ, (0 : ℝ) ∂segmentMeasure3 b := by
        apply integral_congr_ae
        filter_upwards [hslice] with y hy
        change (∫ x, ‖f (x, y)‖ ∂segmentMeasure3 a) = 0
        have he : (fun x => ‖f (x, y)‖) =ᵐ[segmentMeasure3 a] (fun _ => 0) := by
          filter_upwards [hy] with x hx
          change f (x, y) = 0 at hx
          simp [hx]
        rw [integral_congr_ae he, integral_zero]
      _ = 0 := integral_zero _ _
  have hn : 0 ≤ᵐ[(segmentMeasure3 a).prod (segmentMeasure3 b)]
      (fun p => ‖f p‖) := Filter.Eventually.of_forall fun _ => norm_nonneg _
  have h := (integral_eq_zero_iff_of_nonneg_ae hn hf.norm).mp hzero
  filter_upwards [h] with p hp
  exact norm_eq_zero.mp hp

private lemma torus_mode_test3 {L : BoxParams} (ψ : TorusState3D L)
    (n m k : ℤ) :
    (∫ r in L.domain,
      (mode3 L.Lz k (r 2) * mode3 L.Ly m (r 1)) *
        (mode3 L.Lx n (r 0) * (ψ.grad r 0 + modeRate3 L.Lx n * ψ.psi r))) = 0 := by
  letI := box_finite3 L
  let φ : Vec3 → ℂ := fun r =>
    (mode3 L.Lz k (r 2) * mode3 L.Ly m (r 1)) * mode3 L.Lx n (r 0)
  let D : Fin 3 → Vec3 →L[ℝ] ℂ := fun j =>
    Complex.ofRealCLM.comp (EuclideanSpace.proj j)
  let T : Vec3 →L[ℝ] ℂ :=
    (modeRate3 L.Lz k • D 2 + modeRate3 L.Ly m • D 1) +
      modeRate3 L.Lx n • D 0
  have he (r : Vec3) : φ r = Complex.exp (T r) := by
    change (mode3 L.Lz k (r 2) * mode3 L.Ly m (r 1)) * mode3 L.Lx n (r 0) =
      Complex.exp ((modeRate3 L.Lz k * (r 2 : ℂ) +
        modeRate3 L.Ly m * (r 1 : ℂ)) + modeRate3 L.Lx n * (r 0 : ℂ))
    rw [mode_exp3 L.hLz, mode_exp3 L.hLy, mode_exp3 L.hLx,
      Complex.exp_add, Complex.exp_add]
  have hφ : ContDiff ℝ 1 φ := by
    rw [funext he]
    fun_prop
  have hx : ∀ r : Vec3, φ (r + L.Lx • EuclideanSpace.single 0 1) = φ r := by
    intro r
    simp [φ, mode_period3]
  have hy : ∀ r : Vec3, φ (r + L.Ly • EuclideanSpace.single 1 1) = φ r := by
    intro r
    simp [φ, mode_period3]
  have hz : ∀ r : Vec3, φ (r + L.Lz • EuclideanSpace.single 2 1) = φ r := by
    intro r
    simp [φ, mode_period3]
  have hd (r : Vec3) :
      fderiv ℝ φ r (EuclideanSpace.single 0 1) = modeRate3 L.Lx n * φ r := by
    have ht : T (EuclideanSpace.single 0 1) = modeRate3 L.Lx n := by
      simp [T, D]
    rw [funext he, (T.hasFDerivAt.cexp).fderiv]
    simp [ht, smul_eq_mul, mul_comm]
  have hw := ψ.weakDeriv 0 φ hφ hx hy hz
  have hn (r : Vec3) : ‖φ r‖ = 1 := by
    simp only [φ, norm_mul, mode_norm3, one_mul]
  have hi : Integrable (fun r => ψ.grad r 0 * φ r)
      (volume.restrict L.domain) := by
    have h := mode_mul_integrable3 ((ψ.memLp_grad 0).integrable (by norm_num))
      hφ.continuous.aestronglyMeasurable hn
    simpa only [mul_comm] using h
  have hj : Integrable (fun r => ψ.psi r *
      fderiv ℝ φ r (EuclideanSpace.single 0 1)) (volume.restrict L.domain) := by
    have h := mode_mul_integrable3 (ψ.memLp_psi.integrable (by norm_num))
      hφ.continuous.aestronglyMeasurable hn
    refine (h.const_mul (modeRate3 L.Lx n)).congr
      (Filter.Eventually.of_forall fun r => ?_)
    change modeRate3 L.Lx n * (φ r * ψ.psi r) =
      ψ.psi r * fderiv ℝ φ r (EuclideanSpace.single 0 1)
    rw [hd]
    ring
  have hfun :
      (fun r : Vec3 =>
        (mode3 L.Lz k (r 2) * mode3 L.Ly m (r 1)) *
          (mode3 L.Lx n (r 0) * (ψ.grad r 0 + modeRate3 L.Lx n * ψ.psi r))) =
      (fun r => ψ.grad r 0 * φ r + ψ.psi r *
        fderiv ℝ φ r (EuclideanSpace.single 0 1)) := by
    funext r
    rw [hd]
    dsimp only [φ]
    ring
  rw [hfun, integral_add hi hj, hw, add_neg_cancel]

private lemma box_ioc_product3 (L : BoxParams) :
    MeasurePreserving xyz3
      ((segmentMeasure3 L.Lx).prod
        ((segmentMeasure3 L.Ly).prod (segmentMeasure3 L.Lz)))
      (volume.restrict L.domain) := by
  have hy : volume.restrict (Set.Ico 0 L.Ly) = segmentMeasure3 L.Ly :=
    Measure.restrict_congr_set Ico_ae_eq_Ioc
  have hz : volume.restrict (Set.Ico 0 L.Lz) = segmentMeasure3 L.Lz :=
    Measure.restrict_congr_set Ico_ae_eq_Ioc
  have hp := box_product3 L
  unfold transverseMeasure3 at hp
  rw [hy, hz] at hp
  exact hp

private lemma longitudinal_relation3 {L : BoxParams} (ψ : TorusState3D L)
    (n : ℤ) :
    ∀ᵐ p ∂((segmentMeasure3 L.Ly).prod (segmentMeasure3 L.Lz)),
      (∫ x in Set.Ioc 0 L.Lx, mode3 L.Lx n x *
        (ψ.grad (xyz3 (x, p)) 0 + modeRate3 L.Lx n * ψ.psi (xyz3 (x, p)))) = 0 := by
  letI := box_finite3 L
  let ν := (segmentMeasure3 L.Ly).prod (segmentMeasure3 L.Lz)
  let μ := (segmentMeasure3 L.Lx).prod ν
  let F : Vec3 → ℂ := fun r => ψ.grad r 0 + modeRate3 L.Lx n * ψ.psi r
  let f : ℝ × ℝ × ℝ → ℂ := fun p => F (xyz3 p)
  have hF : MemLp F 2 (volume.restrict L.domain) :=
    (ψ.memLp_grad 0).add (ψ.memLp_psi.const_smul (modeRate3 L.Lx n))
  have hp := box_ioc_product3 L
  have hf : MemLp f 2 μ := hF.comp_measurePreserving hp
  have hfi : Integrable f μ := hf.integrable (by norm_num)
  have hf2 : Integrable (fun p => ‖f p‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  obtain ⟨hi, hi2, he⟩ := mode_marginal3 L.hLx n hfi hf2
  have hz (m k : ℤ) :
      (∫ p, mode3 L.Lz k p.2 *
        (mode3 L.Ly m p.1 * modeMarginal3 L.Lx n f p) ∂ν) = 0 := by
    let w : ℝ × ℝ → ℂ := fun p => mode3 L.Lz k p.2 * mode3 L.Ly m p.1
    have hw : Continuous w :=
      ((mode_cont3 L.hLz k).comp continuous_snd).mul
        ((mode_cont3 L.hLy m).comp continuous_fst)
    have hwn (p : ℝ × ℝ) : ‖w p‖ = 1 := by
      simp only [w, norm_mul, mode_norm3, one_mul]
    have hwe := he w hw.aestronglyMeasurable hwn
    have ha :
        (fun p : ℝ × ℝ => mode3 L.Lz k p.2 *
          (mode3 L.Ly m p.1 * modeMarginal3 L.Lx n f p)) =
        (fun p => w p * modeMarginal3 L.Lx n f p) := by
      funext p
      exact (mul_assoc _ _ _).symm
    rw [ha, ← hwe]
    let W : Vec3 → ℂ := fun r =>
      (mode3 L.Lz k (r 2) * mode3 L.Ly m (r 1)) * mode3 L.Lx n (r 0)
    have hW : Continuous W := by
      have hx := mode_cont3 L.hLx n
      have hy := mode_cont3 L.hLy m
      have hz := mode_cont3 L.hLz k
      unfold W
      fun_prop
    have hWn (r : Vec3) : ‖W r‖ = 1 := by
      simp only [W, norm_mul, mode_norm3, one_mul]
    have hWF := mode_mul_integrable3 (hF.integrable (by norm_num))
      hW.aestronglyMeasurable hWn
    let H : Vec3 → ℂ := fun r =>
      (mode3 L.Lz k (r 2) * mode3 L.Ly m (r 1)) *
        (mode3 L.Lx n (r 0) * F r)
    have hH : Integrable H (volume.restrict L.domain) := by
      refine hWF.congr (Filter.Eventually.of_forall fun r => ?_)
      exact mul_assoc _ _ _
    have hmap : (∫ r in L.domain, H r) = ∫ p, H (xyz3 p) ∂μ := by
      rw [← hp.map_eq] at hH ⊢
      exact integral_map hp.measurable.aemeasurable hH.aestronglyMeasurable
    change (∫ p, H (xyz3 p) ∂μ) = 0
    rw [← hmap]
    exact torus_mode_test3 ψ n m k
  exact plane_modes_unique3 L.hLy L.hLz hi hi2 hz

private lemma mode_rate_bound3 {a : ℝ} (ha : 0 < a) {n : ℤ} (hn : n ≠ 0) :
    1 ≤ a / (2 * Real.pi) * ‖modeRate3 a n‖ := by
  have hp := Real.pi_pos
  have hn' : 1 ≤ |(n : ℝ)| := by
    rcases lt_or_gt_of_ne hn with h | h
    · have h' : (n : ℝ) ≤ -1 := by
        exact_mod_cast (show n ≤ -1 by omega)
      exact le_trans (by linarith : (1 : ℝ) ≤ -(n : ℝ)) (neg_le_abs _)
    · have h' : (1 : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show 1 ≤ n by omega)
      exact h'.trans (le_abs_self _)
  have hnrm : ‖(n : ℂ)‖ = |(n : ℝ)| := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  unfold modeRate3
  rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I,
    Int.cast_neg, norm_neg, hnrm, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp, abs_of_pos ha]
  norm_num
  field_simp
  <;> nlinarith [mul_le_mul_of_nonneg_left hn' hp.le]

private lemma mode_coefficient_bound3 {a : ℝ} (ha : 0 < a)
    {f g : ℝ → ℂ} (hf : MemLp f 2 (segmentMeasure3 a))
    (hg : MemLp g 2 (segmentMeasure3 a)) (n : ℤ)
    (he : (∫ x in Set.Ioc 0 a,
      mode3 a n x * (g x + modeRate3 a n * f x)) = 0) :
    ‖AddCircle.fourierCoeffOn ha f n‖ ^ 2 ≤
      (a / (2 * Real.pi)) ^ 2 * ‖AddCircle.fourierCoeffOn ha g n‖ ^ 2 +
        (if n = 0 then (a⁻¹ * (∫ x in Set.Ioc 0 a, ‖f x‖)) ^ 2 else 0) := by
  by_cases hn : n = 0
  · rw [if_pos hn]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [mode_coeff3, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
    apply pow_le_pow_left₀ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr ha).le
    have h := norm_integral_le_integral_norm
      (μ := segmentMeasure3 a) (fun x => mode3 a n x * f x)
    simpa only [norm_mul, mode_norm3, one_mul] using h
  · have hfi := mode_mul_integrable3 (hf.integrable (by norm_num))
      (mode_cont3 ha n).aestronglyMeasurable (mode_norm3 a n)
    have hgi := mode_mul_integrable3 (hg.integrable (by norm_num))
      (mode_cont3 ha n).aestronglyMeasurable (mode_norm3 a n)
    have hfun : (fun x => mode3 a n x * (g x + modeRate3 a n * f x)) =
        (fun x => mode3 a n x * g x + modeRate3 a n * (mode3 a n x * f x)) := by
      funext x
      ring
    rw [hfun, integral_add hgi (hfi.const_mul (modeRate3 a n)),
      integral_const_mul] at he
    have hrel : (∫ x in Set.Ioc 0 a, mode3 a n x * g x) =
        -(modeRate3 a n * (∫ x in Set.Ioc 0 a, mode3 a n x * f x)) :=
      eq_neg_of_add_eq_zero_left he
    rw [if_neg hn, add_zero, mode_coeff3, mode_coeff3, hrel,
      norm_smul, norm_smul, norm_neg, norm_mul, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have h := mul_le_mul_of_nonneg_right (mode_rate_bound3 ha hn)
      (show 0 ≤ ‖a⁻¹‖ * ‖∫ x in Set.Ioc 0 a, mode3 a n x * f x‖ by positivity)
    linarith only [h]

private lemma longitudinal_modes3 {L : BoxParams} (ψ : TorusState3D L) :
    ∀ᵐ p ∂transverseMeasure3 L,
      let f := fun x : ℝ => ψ.psi (xyz3 (x, p))
      let g := fun x : ℝ => ψ.grad (xyz3 (x, p)) 0
      MemLp f 2 (volume.restrict (Set.Ioc 0 L.Lx)) ∧
      MemLp g 2 (volume.restrict (Set.Ioc 0 L.Lx)) ∧
      ∀ n : ℤ, ‖AddCircle.fourierCoeffOn L.hLx f n‖ ^ 2 ≤
        (L.Lx / (2 * Real.pi)) ^ 2 * ‖AddCircle.fourierCoeffOn L.hLx g n‖ ^ 2 +
          (if n = 0 then (L.Lx⁻¹ * (∫ x in Set.Ioc 0 L.Lx, ‖f x‖)) ^ 2 else 0) := by
  have hy : volume.restrict (Set.Ico 0 L.Ly) = segmentMeasure3 L.Ly :=
    Measure.restrict_congr_set Ico_ae_eq_Ioc
  have hz : volume.restrict (Set.Ico 0 L.Lz) = segmentMeasure3 L.Lz :=
    Measure.restrict_congr_set Ico_ae_eq_Ioc
  unfold transverseMeasure3
  rw [hy, hz]
  let ν := (segmentMeasure3 L.Ly).prod (segmentMeasure3 L.Lz)
  let μ := (segmentMeasure3 L.Lx).prod ν
  let f := fun p : ℝ × ℝ × ℝ => ψ.psi (xyz3 p)
  let g := fun p : ℝ × ℝ × ℝ => ψ.grad (xyz3 p) 0
  have hf : MemLp f 2 μ := ψ.memLp_psi.comp_measurePreserving (box_ioc_product3 L)
  have hg : MemLp g 2 μ :=
    (ψ.memLp_grad 0).comp_measurePreserving (box_ioc_product3 L)
  have hfi : Integrable f μ := hf.integrable (by norm_num)
  have hgi : Integrable g μ := hg.integrable (by norm_num)
  have hf2 : Integrable (fun p => ‖f p‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hg2 : Integrable (fun p => ‖g p‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hall : ∀ᵐ p ∂ν, ∀ n : ℤ,
      (∫ x in Set.Ioc 0 L.Lx, mode3 L.Lx n x *
        (g (x, p) + modeRate3 L.Lx n * f (x, p))) = 0 :=
    ae_all_iff.mpr (longitudinal_relation3 ψ)
  filter_upwards [hfi.prod_left_ae, hgi.prod_left_ae,
    hf2.prod_left_ae, hg2.prod_left_ae, hall] with p hfp hgp hfp2 hgp2 he
  have hF : MemLp (fun x => f (x, p)) 2 (segmentMeasure3 L.Lx) :=
    (memLp_two_iff_integrable_sq_norm hfp.aestronglyMeasurable).mpr hfp2
  have hG : MemLp (fun x => g (x, p)) 2 (segmentMeasure3 L.Lx) :=
    (memLp_two_iff_integrable_sq_norm hgp.aestronglyMeasurable).mpr hgp2
  exact ⟨hF, hG, fun n => mode_coefficient_bound3 L.hLx hF hG n (he n)⟩

open AddCircle in
private lemma longitudinal_slice3 {L : BoxParams} (ψ : TorusState3D L) :
    ∀ᵐ p ∂transverseMeasure3 L,
      L.Lx * (∫ x in Set.Ioc 0 L.Lx, ‖ψ.psi (xyz3 (x, p))‖ ^ 2) ≤
        L.Lx * (L.Lx / (2 * Real.pi)) ^ 2 *
          (∫ x in Set.Ioc 0 L.Lx, ‖ψ.grad (xyz3 (x, p)) 0‖ ^ 2) +
        (∫ x in Set.Ioc 0 L.Lx, ‖ψ.psi (xyz3 (x, p))‖) ^ 2 := by
  filter_upwards [longitudinal_modes3 ψ] with p hp
  let f := fun x : ℝ => ψ.psi (xyz3 (x, p))
  let g := fun x : ℝ => ψ.grad (xyz3 (x, p)) 0
  let K := (L.Lx / (2 * Real.pi)) ^ 2
  let C := (L.Lx⁻¹ * (∫ x in Set.Ioc 0 L.Lx, ‖f x‖)) ^ 2
  have hx := L.hLx
  have hF := mode_parseval3 hx hp.1
  have hG := mode_parseval3 hx hp.2.1
  have hC : HasSum (fun n : ℤ => if n = 0 then C else 0) C := by
    simpa only [eq_comm] using hasSum_ite_eq (0 : ℤ) C
  have hR := (hG.mul_left K).add hC
  have h := hF.summable.tsum_le_tsum hp.2.2 hR.summable
  rw [hF.tsum_eq, hR.tsum_eq] at h
  change L.Lx⁻¹ * (∫ x in Set.Ioc 0 L.Lx, ‖f x‖ ^ 2) ≤
    K * (L.Lx⁻¹ * (∫ x in Set.Ioc 0 L.Lx, ‖g x‖ ^ 2)) + C at h
  change L.Lx * (∫ x in Set.Ioc 0 L.Lx, ‖f x‖ ^ 2) ≤
    L.Lx * K * (∫ x in Set.Ioc 0 L.Lx, ‖g x‖ ^ 2) +
      (∫ x in Set.Ioc 0 L.Lx, ‖f x‖) ^ 2
  calc
    _ = L.Lx ^ 2 * (L.Lx⁻¹ * (∫ x in Set.Ioc 0 L.Lx, ‖f x‖ ^ 2)) := by
      field_simp
    _ ≤ L.Lx ^ 2 * (K * (L.Lx⁻¹ *
        (∫ x in Set.Ioc 0 L.Lx, ‖g x‖ ^ 2)) + C) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by
      dsimp only [C]
      field_simp
      <;> ring

private lemma longitudinal_poincare3 {L : BoxParams} (P : PhysicalParams)
    {b : ℝ} (hb : 0 < b) (ψ : TorusState3D L)
    (hm : torusMass ψ = b * L.vol) (hd : DiamagneticTorus P ψ) :
    (b * L.vol) * (1 - (uBar1 ψ) ^ 2 / b) ≤
      (2 * P.mass * L.Lx ^ 2 / (2 * Real.pi * P.hbar) ^ 2) *
        torusKinetic P ψ := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 L.Lx)
  let ν := transverseMeasure3 L
  let K := (L.Lx / (2 * Real.pi)) ^ 2
  let f := fun p : ℝ × ℝ × ℝ => ‖ψ.psi (xyz3 p)‖ ^ 2
  let g := fun p : ℝ × ℝ × ℝ => ‖ψ.grad (xyz3 p) 0‖ ^ 2
  let G := ∫ r in L.domain, ‖ψ.grad r 0‖ ^ 2
  have hx := L.hLx
  have hh := P.hhbar
  have hmass := P.hmass
  obtain ⟨hfi, hfe⟩ := xyz_integral3 (box_product3 L) (norm_two3 ψ)
  obtain ⟨hgi, hge⟩ := xyz_integral3 (box_product3 L) (torus_grad_integrable3 ψ 0)
  have hf : Integrable f (μ.prod ν) := hfi
  have hg : Integrable g (μ.prod ν) := hgi
  have hF : Integrable (fun p => ∫ x, f (x, p) ∂μ) ν := by
    first
    | exact hf.integral_prod_right
    | exact hf.integral_prod_left
  have hG : Integrable (fun p => ∫ x, g (x, p) ∂μ) ν := by
    first
    | exact hg.integral_prod_right
    | exact hg.integral_prod_left
  have hfm : (∫ p, ∫ x, f (x, p) ∂μ ∂ν) = b * L.vol := by
    rw [← integral_prod_symm f hf]
    exact hfe.symm.trans hm
  have hgm : (∫ p, ∫ x, g (x, p) ∂μ ∂ν) = G := by
    rw [← integral_prod_symm g hg]
    exact hge.symm
  obtain ⟨hmi, hmb⟩ := projection_bound3 ψ
  have hi :
      (∫ p, L.Lx * (∫ x, f (x, p) ∂μ) ∂ν) ≤
      (∫ p, L.Lx * K * (∫ x, g (x, p) ∂μ) +
        (∫ x in Set.Ioc 0 L.Lx, ‖ψ.psi (xyz3 (x, p))‖) ^ 2 ∂ν) :=
    integral_mono_ae (hF.const_mul _) ((hG.const_mul _).add hmi)
      (longitudinal_slice3 ψ)
  rw [integral_const_mul, integral_add (hG.const_mul _) hmi,
    integral_const_mul, hfm, hgm] at hi
  have hlong : L.Lx * (b * L.vol) ≤
      L.Lx * K * G + L.Ly * L.Lz * (L.Lx * uBar1 ψ) ^ 2 :=
    hi.trans (add_le_add_right hmb _)
  have hkey : b * L.vol * (1 - uBar1 ψ ^ 2 / b) ≤ K * G := by
    apply (mul_le_mul_iff_right₀ hx).mp
    have he : L.Lx * (b * L.vol * (1 - uBar1 ψ ^ 2 / b)) =
        L.Lx * (b * L.vol) - L.Ly * L.Lz * (L.Lx * uBar1 ψ) ^ 2 := by
      unfold BoxParams.vol
      field_simp
      <;> ring
    rw [he]
    linarith only [hlong]
  refine hkey.trans ?_
  unfold torusKinetic
  have hcoef : (2 * P.mass * L.Lx ^ 2 / (2 * Real.pi * P.hbar) ^ 2) *
      (P.hbar ^ 2 / (2 * P.mass)) = K := by
    have hpi := Real.pi_pos
    dsimp [K]
    field_simp
    <;> ring
  rw [← mul_assoc, hcoef]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact le_trans (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _))
    (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _))

private lemma energetic_contrast3 {L : BoxParams} (P : PhysicalParams)
    (halpha : 0 < alphaEff P) (hgamma : 0 < P.gammaQF)
    (c0 : ℝ) {b : ℝ} (hb : 0 < b) (ψ : TorusState3D L)
    (hm : torusMass ψ = b * L.vol)
    (he : torusEnergy P c0 ψ ≤ torusUniformEnergy L P c0 b)
    (hd : DiamagneticTorus P ψ) :
    1 - (uBar1 ψ) ^ 2 / b ≤
      (2 * P.mass * L.Lx ^ 2 / (2 * Real.pi * P.hbar) ^ 2) *
        (eBulk P b - eEq P) := by
  let K := 2 * P.mass * L.Lx ^ 2 / (2 * Real.pi * P.hbar) ^ 2
  have hv := vol_pos3 L
  have hC := P.hCdd
  have hp := P.hmass
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hax : 0 ≤ P.Cdd / (2 * L.vol) * axialSum3 ψ :=
    mul_nonneg (by positivity) (axial_nonneg3 _)
  have hgap : 0 ≤ ∫ r in L.domain, bulkGap3 P ‖ψ.psi r‖ :=
    integral_nonneg fun _ => bulk_gap_nonneg3 P halpha hgamma _
  have heq := energy_cost3 P c0 hb.le ψ hm
  rw [bulk_integral3 P hb.le ψ hm] at heq
  have ht : torusKinetic P ψ ≤ (eBulk P b - eEq P) * (b * L.vol) := by
    linarith only [heq, hax, hgap, he]
  have hlong :
      b * L.vol * (1 - (uBar1 ψ) ^ 2 / b) ≤ K * torusKinetic P ψ :=
    longitudinal_poincare3 P hb ψ hm hd
  apply (mul_le_mul_iff_right₀ (mul_pos hb hv)).mp
  change b * L.vol * (1 - (uBar1 ψ) ^ 2 / b) ≤
    b * L.vol * (K * (eBulk P b - eEq P))
  calc
    _ ≤ K * torusKinetic P ψ := hlong
    _ ≤ K * ((eBulk P b - eEq P) * (b * L.vol)) :=
      mul_le_mul_of_nonneg_left ht hK
    _ = _ := by ring

theorem theorem_3_c_finite_period_and_leggett_proof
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
              (eBulk P rhoBar - eEq P))) := by
  refine ⟨fun _ hb hlt => period_pos3 P halpha hgamma hb hlt,
    period_top_limit3 P halpha hgamma,
    period_zero_limit3 P halpha hgamma, ?_, ?_⟩
  · intro L c0 b hb hlt hM ψ hm hd
    exact finite_uniform3 P halpha hgamma c0 hb hlt hM ψ hm hd
  · intro L c0 b fs hb ψ hm hfs hleg
    obtain ⟨h1, h2⟩ := leggett_bounds3 hb ψ hm hfs hleg
    exact ⟨h1, h2, energetic_contrast3 P halpha hgamma c0 hb ψ hm⟩

end DipolarFluid
