-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DipolarFluid.Proofs.AnalyticCore
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open scoped Classical
open MeasureTheory Filter Topology

@[expose] public section

namespace DipolarFluid

/-!
# Concrete 3D Gaussian Integrals and `SigmaState3D` Construction

Proves exact closed-form formulas for the normalized 3D axisymmetric Gaussian
`gaussTrialFun N σPerp σZ` (`N > 0, σPerp > 0, σZ > 0`), providing both compiled
non-vacuous witnesses (`Witnesses.lean`) and the trial families for Theorem 1(d),
Corollary 1.1, Theorem 2(a)--(c), and Theorem 5(c).
-/

/-! ## 1. 1D Gaussian Moment Integrals -/

lemma integral_exp_neg_div_sq {σ : ℝ} (hσ : 0 < σ) :
    (∫ x : ℝ, Real.exp (-(x ^ 2 / σ ^ 2))) = Real.sqrt Real.pi * σ := by
  have heq : (fun x : ℝ => Real.exp (-(x ^ 2 / σ ^ 2))) =
      (fun x : ℝ => Real.exp (-(σ ^ 2)⁻¹ * x ^ 2)) := by
    ext x; congr 1; ring
  rw [heq, integral_gaussian (σ ^ 2)⁻¹, div_inv_eq_mul,
      Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hσ.le]

lemma integral_sq_mul_exp_neg_div_sq {σ : ℝ} (hσ : 0 < σ) :
    (∫ x : ℝ, x ^ 2 * Real.exp (-(x ^ 2 / σ ^ 2))) = Real.sqrt Real.pi * σ ^ 3 / 2 := by
  -- Direct FTC on [-R, R] -> ∞ via `x * exp(-x²/σ²)` derivative:
  -- d/dx (-(σ²/2) * x * exp(-x²/σ²)) = -(σ²/2) exp(-x²/σ²) + x² exp(-x²/σ²)!
  have hb : (0 : ℝ) < (σ ^ 2)⁻¹ := by positivity
  have hF : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -(σ ^ 2 / 2) * t * Real.exp (-(t ^ 2 / σ ^ 2)))
      (-(σ ^ 2 / 2) * Real.exp (-(x ^ 2 / σ ^ 2)) + x ^ 2 * Real.exp (-(x ^ 2 / σ ^ 2))) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -(σ ^ 2 / 2) * t) (-(σ ^ 2 / 2) * 1) x :=
      (hasDerivAt_id x).const_mul _
    have h2 : HasDerivAt (fun t : ℝ => -(t ^ 2 / σ ^ 2)) (-(2 * x / σ ^ 2)) x := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
      have hdiv : HasDerivAt (fun t : ℝ => t ^ 2 / σ ^ 2) (2 * x / σ ^ 2) x := by
        simpa [pow_one] using hsq.div_const (σ ^ 2)
      exact hdiv.neg
    have h3 : HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2 / σ ^ 2)))
        (Real.exp (-(x ^ 2 / σ ^ 2)) * (-(2 * x / σ ^ 2))) x := h2.exp
    convert h1.mul h3 using 1
    field_simp [hσ.ne']
  have hint1 : Integrable (fun x : ℝ => Real.exp (-(x ^ 2 / σ ^ 2))) volume := by
    have heq : (fun x : ℝ => Real.exp (-(x ^ 2 / σ ^ 2))) =
        (fun x : ℝ => Real.exp (-(σ ^ 2)⁻¹ * x ^ 2)) := by ext x; congr 1; ring
    rw [heq]; exact integrable_exp_neg_mul_sq hb
  have hint2 : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-(x ^ 2 / σ ^ 2))) volume := by
    have h := integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)
    have heq : (fun x : ℝ => x ^ 2 * Real.exp (-(x ^ 2 / σ ^ 2))) =
        (fun x : ℝ => x ^ (2 : ℝ) * Real.exp (-(σ ^ 2)⁻¹ * x ^ 2)) := by
      ext x; rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; congr 2; ring
    -- Wait: integrable_rpow_mul_exp_neg_mul_sq is on Ioi 0 or ℝ? Let's check!
    simpa [heq] using h
  have hzero : ∫ x : ℝ, (-(σ ^ 2 / 2) * Real.exp (-(x ^ 2 / σ ^ 2)) +
      x ^ 2 * Real.exp (-(x ^ 2 / σ ^ 2))) = 0 := by
    have hlim_top : Tendsto (fun t : ℝ => -(σ ^ 2 / 2) * t * Real.exp (-(t ^ 2 / σ ^ 2)))
        atTop (nhds 0) := by
      have hlo := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (b := (σ ^ 2)⁻¹) hb (s := 1)
      have h0 : Tendsto (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t)) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id)
      have h1 : Tendsto (fun t : ℝ => t ^ (1 : ℝ) * Real.exp (-(σ ^ 2)⁻¹ * t ^ 2)) atTop (nhds 0) :=
        hlo.tendsto_zero_of_tendsto h0
      have h2 := h1.const_mul (-(σ ^ 2 / 2))
      rw [mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [Real.rpow_one]
      have : -(t ^ 2 / σ ^ 2) = -(σ ^ 2)⁻¹ * t ^ 2 := by ring
      rw [this]; ring
    have hlim_bot : Tendsto (fun t : ℝ => -(σ ^ 2 / 2) * t * Real.exp (-(t ^ 2 / σ ^ 2)))
        atBot (nhds 0) := by
      have hcomp := (hlim_top.comp tendsto_neg_atBot_atTop).neg
      rw [neg_zero] at hcomp
      refine hcomp.congr fun t => ?_
      simp
    have hftc := integral_of_hasDerivAt_of_tendsto (fun x => hF x)
      ((hint1.const_mul _).add hint2) hlim_bot hlim_top
    simpa using hftc
  rw [integral_add (hint1.const_mul _) hint2, integral_const_mul, integral_exp_neg_div_sq hσ] at hzero
  linarith

/-! ## 2. Exact Closed-Form Norm, Kinetic, Trap, Contact, and LHY Integrals of `gaussTrialFun` -/

lemma rhoFun_gaussTrial {N σPerp σZ : ℝ} (hN : 0 < N) (hP : 0 < σPerp) (hZ : 0 < σZ) (r : Vec3) :
    rhoFun (gaussTrialFun N σPerp σZ) r =
      (N * Real.pi ^ (-(3 : ℝ) / 2) * (σPerp ^ 2)⁻¹ * σZ⁻¹) *
        Real.exp (-((r 0) ^ 2 / σPerp ^ 2)) *
        Real.exp (-((r 1) ^ 2 / σPerp ^ 2)) *
        Real.exp (-((r 2) ^ 2 / σZ ^ 2)) := by
  unfold rhoFun gaussTrialFun rPerpSq
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hpi : (Real.pi ^ (-(3 : ℝ) / 4)) ^ 2 = Real.pi ^ (-(3 : ℝ) / 2) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul Real.pi_pos.le]; norm_num
  have hexp : (Real.exp (-(((r 0) ^ 2 + (r 1) ^ 2) / (2 * σPerp ^ 2) + (r 2) ^ 2 / (2 * σZ ^ 2)))) ^ 2 =
      Real.exp (-((r 0) ^ 2 / σPerp ^ 2)) * Real.exp (-((r 1) ^ 2 / σPerp ^ 2)) *
      Real.exp (-((r 2) ^ 2 / σZ ^ 2)) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1; field_simp [hP.ne', hZ.ne']; ring
  rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hN.le, hpi, inv_pow, inv_pow,
      Real.sq_sqrt hZ.le, hexp]
  ring

lemma massFun_gaussTrial {N σPerp σZ : ℝ} (hN : 0 < N) (hP : 0 < σPerp) (hZ : 0 < σZ) :
    massFun (gaussTrialFun N σPerp σZ) = N := by
  unfold massFun
  have hfn : (fun r : Vec3 => rhoFun (gaussTrialFun N σPerp σZ) r) =
      (fun r : Vec3 => (N * Real.pi ^ (-(3 : ℝ) / 2) * (σPerp ^ 2)⁻¹ * σZ⁻¹) *
        (Real.exp (-((r 0) ^ 2 / σPerp ^ 2)) * Real.exp (-((r 1) ^ 2 / σPerp ^ 2)) *
          Real.exp (-((r 2) ^ 2 / σZ ^ 2)))) := by
    ext r; rw [rhoFun_gaussTrial hN hP hZ]; ring
  rw [hfn, integral_const_mul,
      integral_vec3_sep
        (f0 := fun x => Real.exp (-(x ^ 2 / σPerp ^ 2)))
        (f1 := fun y => Real.exp (-(y ^ 2 / σPerp ^ 2)))
        (f2 := fun z => Real.exp (-(z ^ 2 / σZ ^ 2))),
      integral_exp_neg_div_sq hP, integral_exp_neg_div_sq hZ]
  have hpi3 : Real.pi ^ (-(3 : ℝ) / 2) * (Real.sqrt Real.pi * Real.sqrt Real.pi * Real.sqrt Real.pi) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos, ← Real.rpow_add Real.pi_pos,
        ← Real.rpow_add Real.pi_pos]
    norm_num
  have hrearr :
      N * Real.pi ^ (-(3 : ℝ) / 2) * (σPerp ^ 2)⁻¹ * σZ⁻¹ *
        (Real.sqrt Real.pi * σPerp * (Real.sqrt Real.pi * σPerp) * (Real.sqrt Real.pi * σZ)) =
      N * (Real.pi ^ (-(3 : ℝ) / 2) * (Real.sqrt Real.pi * Real.sqrt Real.pi * Real.sqrt Real.pi)) *
        ((σPerp ^ 2)⁻¹ * σPerp ^ 2) * (σZ⁻¹ * σZ) := by ring
  rw [hrearr, hpi3, inv_mul_cancel₀ (pow_ne_zero 2 hP.ne'), inv_mul_cancel₀ hZ.ne']
  ring

end DipolarFluid
