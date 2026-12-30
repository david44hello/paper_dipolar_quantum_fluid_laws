-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DipolarFluid.Proofs.Gaussian
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp

open scoped Classical
open scoped ENNReal
open MeasureTheory Filter Topology

@[expose] public section

namespace DipolarFluid

/-!
# Shared Gaussian `SigmaState3D`, Dipolar Shape Factor, and Periodic Torus Core (Part B)
-/

private noncomputable def gaussianVolume (a b : ℝ) : ℝ :=
  Real.pi ^ ((3 : ℝ) / 2) * a ^ 2 * b

private lemma gaussianVolume_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < gaussianVolume a b := by
  unfold gaussianVolume
  positivity

private lemma sqrt_cube_eq_rpow {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x) ^ 3 = x ^ ((3 : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma gaussian_amplitude {N a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    N * Real.pi ^ (-(3 : ℝ) / 2) * (a ^ 2)⁻¹ * b⁻¹ =
      N / gaussianVolume a b := by
  unfold gaussianVolume
  rw [show -(3 : ℝ) / 2 = -(3 / 2 : ℝ) by ring,
    Real.rpow_neg Real.pi_pos.le]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private lemma gaussian_kernel_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ r : Vec3,
      Real.exp (-(r 0 ^ 2 / a ^ 2)) *
      Real.exp (-(r 1 ^ 2 / a ^ 2)) *
      Real.exp (-(r 2 ^ 2 / b ^ 2))) = gaussianVolume a b := by
  rw [integral_vec3_sep
    (f0 := fun x => Real.exp (-(x ^ 2 / a ^ 2)))
    (f1 := fun x => Real.exp (-(x ^ 2 / a ^ 2)))
    (f2 := fun x => Real.exp (-(x ^ 2 / b ^ 2))),
    integral_exp_neg_div_sq ha, integral_exp_neg_div_sq hb]
  unfold gaussianVolume
  rw [← sqrt_cube_eq_rpow Real.pi_pos.le]
  ring

private lemma gaussian_scaled_exp {a q : ℝ} (ha : 0 < a) (hq : 0 < q) (x : ℝ) :
    Real.exp (-(x ^ 2 / a ^ 2)) ^ q =
      Real.exp (-(x ^ 2 / (a * Real.sqrt q⁻¹) ^ 2)) := by
  rw [← Real.exp_mul, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ q⁻¹)]
  congr 1
  field_simp
  <;> ring

private lemma gaussian_power_integral {N a b q : ℝ}
    (hN : 0 < N) (ha : 0 < a) (hb : 0 < b) (hq : 0 < q) :
    (∫ r : Vec3, rhoFun (gaussTrialFun N a b) r ^ q) =
      (N / gaussianVolume a b) ^ q * gaussianVolume a b *
        (q⁻¹) ^ ((3 : ℝ) / 2) := by
  have hd := gaussianVolume_pos ha hb
  have hs : 0 < Real.sqrt q⁻¹ := by positivity
  calc
    _ = ∫ r : Vec3, (N / gaussianVolume a b) ^ q *
          (Real.exp (-(r 0 ^ 2 / (a * Real.sqrt q⁻¹) ^ 2)) *
           Real.exp (-(r 1 ^ 2 / (a * Real.sqrt q⁻¹) ^ 2)) *
           Real.exp (-(r 2 ^ 2 / (b * Real.sqrt q⁻¹) ^ 2))) := by
      apply integral_congr_ae
      filter_upwards with r
      rw [rhoFun_gaussTrial hN ha hb r, gaussian_amplitude ha hb]
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        gaussian_scaled_exp ha hq, gaussian_scaled_exp ha hq,
        gaussian_scaled_exp hb hq]
      ring
    _ = _ := by
      rw [integral_const_mul,
        gaussian_kernel_integral (mul_pos ha hs) (mul_pos hb hs)]
      unfold gaussianVolume
      rw [← sqrt_cube_eq_rpow (by positivity : 0 ≤ q⁻¹)]
      ring

private lemma gaussian_power_integrable {N a b q : ℝ}
    (hN : 0 < N) (ha : 0 < a) (hb : 0 < b) (hq : 0 < q) :
    Integrable (fun r : Vec3 => rhoFun (gaussTrialFun N a b) r ^ q) volume := by
  by_contra h
  have he := gaussian_power_integral hN ha hb hq
  rw [integral_undef h] at he
  have hd := gaussianVolume_pos ha hb
  exact (ne_of_gt (by positivity :
    0 < (N / gaussianVolume a b) ^ q * gaussianVolume a b *
      (q⁻¹) ^ ((3 : ℝ) / 2))) he.symm

private lemma gaussian_contact_eval {N a b : ℝ}
    (hN : 0 < N) (ha : 0 < a) (hb : 0 < b) :
    rhoL2SqFun (gaussTrialFun N a b) =
      N ^ 2 / ((2 * Real.pi) ^ ((3 : ℝ) / 2) * a ^ 2 * b) := by
  have hd := gaussianVolume_pos ha hb
  have he := gaussian_power_integral hN ha hb (show (0 : ℝ) < 2 by norm_num)
  simp only [Real.rpow_two] at he
  unfold rhoL2SqFun
  rw [he, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le]
  have hp : 0 < Real.pi ^ ((3 : ℝ) / 2) := by positivity
  have ht : 0 < (2 : ℝ) ^ ((3 : ℝ) / 2) := by positivity
  unfold gaussianVolume at *
  field_simp
  <;> ring

private lemma gaussian_lhy_eval (P : PhysicalParams) {N a b : ℝ}
    (hN : 0 < N) (ha : 0 < a) (hb : 0 < b) :
    lhyEnergyFun P (gaussTrialFun N a b) =
      P.gammaQF * ((2 : ℝ) / 5) ^ ((5 : ℝ) / 2) * Real.pi ^ (-(9 : ℝ) / 4) *
        N ^ ((5 : ℝ) / 2) * a ^ (-(3 : ℝ)) * b ^ (-(3 : ℝ) / 2) := by
  have hd := gaussianVolume_pos ha hb
  have hratio :
      gaussianVolume a b / gaussianVolume a b ^ ((5 : ℝ) / 2) =
        gaussianVolume a b ^ (-(3 : ℝ) / 2) := by
    rw [show -(3 : ℝ) / 2 = 1 - 5 / 2 by norm_num,
      Real.rpow_sub hd, Real.rpow_one]
  have hvol :
      gaussianVolume a b ^ (-(3 : ℝ) / 2) =
        Real.pi ^ (-(9 : ℝ) / 4) * a ^ (-(3 : ℝ)) *
          b ^ (-(3 : ℝ) / 2) := by
    unfold gaussianVolume
    rw [Real.mul_rpow (by positivity) hb.le,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul Real.pi_pos.le,
      show a ^ 2 = a ^ (2 : ℝ) by rw [Real.rpow_two],
      ← Real.rpow_mul ha.le]
    norm_num
  have hfactor :
      (2 / 5 : ℝ) ^ ((5 : ℝ) / 2) =
        (2 / 5 : ℝ) * ((5 / 2 : ℝ)⁻¹) ^ ((3 : ℝ) / 2) := by
    rw [show (5 : ℝ) / 2 = 1 + 3 / 2 by norm_num,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2 / 5), Real.rpow_one]
    norm_num
  unfold lhyEnergyFun lhyIntegralFun
  rw [gaussian_power_integral hN ha hb (by norm_num : (0 : ℝ) < 5 / 2),
    Real.div_rpow hN.le hd.le, hfactor]
  calc
    _ = P.gammaQF * (2 / 5 : ℝ) * ((5 / 2 : ℝ)⁻¹) ^ ((3 : ℝ) / 2) *
        N ^ ((5 : ℝ) / 2) *
        (gaussianVolume a b / gaussianVolume a b ^ ((5 : ℝ) / 2)) := by ring
    _ = _ := by
      rw [hratio, hvol]
      ring

private noncomputable def gaussianWidth (a b : ℝ) (j : Fin 3) : ℝ :=
  if j = 2 then b else a

private lemma gaussianWidth_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (j : Fin 3) :
    0 < gaussianWidth a b j := by
  unfold gaussianWidth
  split <;> assumption

private lemma gaussian_second_moment {N a b : ℝ}
    (hN : 0 < N) (ha : 0 < a) (hb : 0 < b) (j : Fin 3) :
    (∫ r : Vec3, r j ^ 2 * rhoFun (gaussTrialFun N a b) r) =
      N * gaussianWidth a b j ^ 2 / 2 := by
  let A := N / gaussianVolume a b
  let f : ℝ → ℝ := fun x => Real.exp (-(x ^ 2 / a ^ 2))
  let g : ℝ → ℝ := fun x => Real.exp (-(x ^ 2 / b ^ 2))
  have hr (r : Vec3) :
      rhoFun (gaussTrialFun N a b) r = A * f (r 0) * f (r 1) * g (r 2) := by
    rw [rhoFun_gaussTrial hN ha hb r, gaussian_amplitude ha hb]
  have hbase :
      A * (Real.sqrt Real.pi * a) * (Real.sqrt Real.pi * a) *
        (Real.sqrt Real.pi * b) = N := by
    have hd := gaussianVolume_pos ha hb
    calc
      _ = A * gaussianVolume a b := by
        unfold gaussianVolume
        rw [← sqrt_cube_eq_rpow Real.pi_pos.le]
        ring
      _ = N := div_mul_cancel₀ N hd.ne'
  have hf : (∫ x : ℝ, f x) = Real.sqrt Real.pi * a :=
    integral_exp_neg_div_sq ha
  have hg : (∫ x : ℝ, g x) = Real.sqrt Real.pi * b :=
    integral_exp_neg_div_sq hb
  have hf₂ : (∫ x : ℝ, x ^ 2 * f x) = Real.sqrt Real.pi * a ^ 3 / 2 :=
    integral_sq_mul_exp_neg_div_sq ha
  have hg₂ : (∫ x : ℝ, x ^ 2 * g x) = Real.sqrt Real.pi * b ^ 3 / 2 :=
    integral_sq_mul_exp_neg_div_sq hb
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl | rfl
  · calc
      _ = ∫ r : Vec3, A * ((r 0 ^ 2 * f (r 0)) * f (r 1) * g (r 2)) := by
        apply integral_congr_ae
        filter_upwards with r
        rw [hr]
        ring
      _ = _ := by
        rw [integral_const_mul, integral_vec3_sep
          (f0 := fun x => x ^ 2 * f x) (f1 := f) (f2 := g), hf₂, hf, hg]
        simp only [gaussianWidth, show (0 : Fin 3) ≠ 2 by decide, if_false]
        linear_combination (a ^ 2 / 2) * hbase
  · calc
      _ = ∫ r : Vec3, A * (f (r 0) * (r 1 ^ 2 * f (r 1)) * g (r 2)) := by
        apply integral_congr_ae
        filter_upwards with r
        rw [hr]
        ring
      _ = _ := by
        rw [integral_const_mul, integral_vec3_sep
          (f0 := f) (f1 := fun x => x ^ 2 * f x) (f2 := g), hf, hf₂, hg]
        simp only [gaussianWidth, show (1 : Fin 3) ≠ 2 by decide, if_false]
        linear_combination (a ^ 2 / 2) * hbase
  · calc
      _ = ∫ r : Vec3, A * (f (r 0) * f (r 1) * (r 2 ^ 2 * g (r 2))) := by
        apply integral_congr_ae
        filter_upwards with r
        rw [hr]
        ring
      _ = _ := by
        rw [integral_const_mul, integral_vec3_sep
          (f0 := f) (f1 := f) (f2 := fun x => x ^ 2 * g x), hf, hg₂]
        simp only [gaussianWidth, if_true]
        linear_combination (b ^ 2 / 2) * hbase

private lemma gaussian_second_moment_integrable {N a b : ℝ}
    (hN : 0 < N) (ha : 0 < a) (hb : 0 < b) (j : Fin 3) :
    Integrable (fun r : Vec3 => r j ^ 2 * rhoFun (gaussTrialFun N a b) r) volume := by
  by_contra h
  have he := gaussian_second_moment hN ha hb j
  rw [integral_undef h] at he
  have hw := gaussianWidth_pos ha hb j
  exact (ne_of_gt (by positivity : 0 < N * gaussianWidth a b j ^ 2 / 2)) he.symm

private lemma gaussian_grad_sq (N a b : ℝ) (r : Vec3) (j : Fin 3) :
    ‖gaussTrialGrad N a b r j‖ ^ 2 =
      (gaussianWidth a b j ^ 4)⁻¹ *
        (r j ^ 2 * rhoFun (gaussTrialFun N a b) r) := by
  unfold gaussTrialGrad gaussianWidth rhoFun
  dsimp only
  by_cases h : j = 2
  · subst j
    simp only [if_true, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, neg_sq, div_pow]
    simp only [div_eq_mul_inv, ← pow_mul]
    ring
  · simp only [h, if_false, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, neg_sq, div_pow]
    simp only [div_eq_mul_inv, ← pow_mul]
    ring

private lemma gaussian_grad_eval {N a b : ℝ}
    (hN : 0 < N) (ha : 0 < a) (hb : 0 < b) (j : Fin 3) :
    gradNormSqFun (gaussTrialGrad N a b) j =
      N / (2 * gaussianWidth a b j ^ 2) := by
  unfold gradNormSqFun
  simp_rw [gaussian_grad_sq]
  rw [integral_const_mul, gaussian_second_moment hN ha hb j]
  have hw := gaussianWidth_pos ha hb j
  field_simp
  <;> ring

private lemma gaussian_trap_perp_eval (P : PhysicalParams) (V : TrapParams)
    (haxi : V.IsAxisym) {N a b : ℝ}
    (hN : 0 < N) (ha : 0 < a) (hb : 0 < b) :
    trapPerpFun P V (gaussTrialFun N a b) =
      P.mass / 2 * V.omegaX ^ 2 * N * a ^ 2 := by
  have hx := (gaussian_second_moment_integrable hN ha hb 0).const_mul (V.omegaX ^ 2)
  have hy := (gaussian_second_moment_integrable hN ha hb 1).const_mul (V.omegaY ^ 2)
  unfold trapPerpFun
  have he (r : Vec3) :
      (V.omegaX ^ 2 * r 0 ^ 2 + V.omegaY ^ 2 * r 1 ^ 2) *
          rhoFun (gaussTrialFun N a b) r =
        V.omegaX ^ 2 * (r 0 ^ 2 * rhoFun (gaussTrialFun N a b) r) +
        V.omegaY ^ 2 * (r 1 ^ 2 * rhoFun (gaussTrialFun N a b) r) := by ring
  simp_rw [he]
  rw [integral_add hx hy, integral_const_mul, integral_const_mul,
    gaussian_second_moment hN ha hb 0, gaussian_second_moment hN ha hb 1]
  unfold TrapParams.IsAxisym at haxi
  rw [← haxi]
  norm_num [gaussianWidth]
  <;> ring

private lemma gaussian_contDiff (N a b : ℝ) :
    ContDiff ℝ 1 (gaussTrialFun N a b) := by
  have hc (i : Fin 3) : ContDiff ℝ 1 (fun r : Vec3 => r i) :=
    (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff
  have h : ContDiff ℝ 1 (fun r : Vec3 =>
      Real.sqrt N * Real.pi ^ (-(3 : ℝ) / 4) * a⁻¹ * (Real.sqrt b)⁻¹ *
        Real.exp (-(rPerpSq r / (2 * a ^ 2) + (r 2) ^ 2 / (2 * b ^ 2)))) := by
    unfold rPerpSq
    fun_prop
  exact Complex.ofRealCLM.contDiff.comp h

private lemma gaussian_memLp {N a b : ℝ}
    (hN : 0 < N) (ha : 0 < a) (hb : 0 < b)
    (p : ℝ≥0∞) (hp : p ≠ 0) (hp' : p ≠ ∞) :
    MemLp (gaussTrialFun N a b) p volume := by
  have hm : AEStronglyMeasurable (gaussTrialFun N a b) volume :=
    (gaussian_contDiff N a b).continuous.aestronglyMeasurable
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  have hi := gaussian_power_integrable hN ha hb (half_pos hpr)
  have he (r : Vec3) :
      rhoFun (gaussTrialFun N a b) r ^ (p.toReal / 2) =
        ‖gaussTrialFun N a b r‖ ^ p.toReal := by
    unfold rhoFun
    rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    ring
  simp_rw [he] at hi
  exact (integrable_norm_rpow_iff hm hp hp').mp hi

private lemma gaussian_grad_memLp {N a b : ℝ}
    (hN : 0 < N) (ha : 0 < a) (hb : 0 < b) (j : Fin 3) :
    MemLp (fun r => gaussTrialGrad N a b r j) 2 volume := by
  have hc : Continuous (fun r => gaussTrialGrad N a b r j) := by
    have hf := (gaussian_contDiff N a b).continuous
    have hj (i : Fin 3) : Continuous (fun r : Vec3 => r i) :=
      (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous
    unfold gaussTrialGrad
    dsimp only
    by_cases h : j = 2
    · simp only [h, if_true]
      fun_prop
    · simp only [h, if_false]
      fun_prop
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  simp_rw [gaussian_grad_sq]
  exact (gaussian_second_moment_integrable hN ha hb j).const_mul _

private lemma vec3_norm_sq (r : Vec3) :
    ‖r‖ ^ 2 = r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs, add_assoc]

private lemma gaussian_weight_memLp {N a b : ℝ}
    (hN : 0 < N) (ha : 0 < a) (hb : 0 < b) :
    MemLp (fun r : Vec3 => (‖r‖ : ℂ) * gaussTrialFun N a b r) 2 volume := by
  have hc : Continuous (fun r : Vec3 => (‖r‖ : ℂ) * gaussTrialFun N a b r) := by
    have hf := (gaussian_contDiff N a b).continuous
    fun_prop
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  have hi := ((gaussian_second_moment_integrable hN ha hb 0).add
    (gaussian_second_moment_integrable hN ha hb 1)).add
    (gaussian_second_moment_integrable hN ha hb 2)
  apply hi.congr
  filter_upwards with r
  simp only [Pi.add_apply, rhoFun, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_norm, mul_pow, vec3_norm_sq]
  ring

private lemma line_hasDerivAt {f : Vec3 → ℂ} (hf : Differentiable ℝ f)
    (r v : Vec3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (r + s • v))
      (fderiv ℝ f (r + t • v) v) t := by
  have hline : HasDerivAt (fun s : ℝ => r + s • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add r
  exact (hf _).hasFDerivAt.comp_hasDerivAt t hline

private lemma gaussian_fderiv (N a b : ℝ) (r : Vec3) (j : Fin 3) :
    fderiv ℝ (gaussTrialFun N a b) r (EuclideanSpace.single j 1) =
      gaussTrialGrad N a b r j := by
  let v : Vec3 := EuclideanSpace.single j 1
  let C := Real.sqrt N * Real.pi ^ (-(3 : ℝ) / 4) * a⁻¹ * (Real.sqrt b)⁻¹
  have hc (i : Fin 3) :
      HasDerivAt (fun t : ℝ => (r + t • v) i) (v i) 0 := by
    change HasDerivAt (fun t : ℝ => r i + t * v i) (v i) 0
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (r i)
  have hxy := (((hc 0).pow 2).add ((hc 1).pow 2)).div_const (2 * a ^ 2)
  have hz := ((hc 2).pow 2).div_const (2 * b ^ 2)
  have hreal := (hxy.add hz).neg.exp.const_mul C
  have hcomplex := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hreal
  have hd := line_hasDerivAt
    ((gaussian_contDiff N a b).differentiable (by norm_num)) r v 0
  have he := hd.unique hcomplex
  simp only [zero_smul, add_zero] at he
  change fderiv ℝ (gaussTrialFun N a b) r v = _
  rw [he]
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl | rfl <;>
    simp [v, C, gaussTrialGrad, gaussTrialFun, rPerpSq,
      Pi.single_apply, div_eq_mul_inv, mul_inv_rev] <;>
    ring

private lemma integral_zero_of_zero_lines (F : Vec3 → ℂ) (hF : Measurable F)
    (j : Fin 3)
    (hz : ∀ r : Vec3,
      (∫ t : ℝ, F (r + t • EuclideanSpace.single j 1)) = 0) :
    (∫ r : Vec3, F r) = 0 := by
  by_contra hn
  have hi : Integrable F volume := by
    by_contra h
    exact hn (integral_undef h)
  let v : Vec3 := EuclideanSpace.single j 1
  let s : Set Vec3 := {r | r j ∈ Set.Ico (0 : ℝ) 1}
  have hs : MeasurableSet s :=
    (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).continuous.measurable measurableSet_Ico
  let G (r : Vec3) (t : ℝ) : ℂ := if r - t • v ∈ s then F r else 0
  have hgm : Measurable (Function.uncurry G) := by
    have hm : Measurable (fun p : Vec3 × ℝ => p.1 - p.2 • v) := by fun_prop
    exact Measurable.ite (hs.preimage hm) (hF.comp measurable_fst) measurable_const
  have hgt (r : Vec3) :
      G r = (Set.Ioc (r j - 1) (r j)).indicator (fun _ : ℝ => F r) := by
    funext t
    have he : r - t • v ∈ s ↔ t ∈ Set.Ioc (r j - 1) (r j) := by
      change (r - t • v) j ∈ Set.Ico (0 : ℝ) 1 ↔ _
      have hv : (r - t • v) j = r j - t := by simp [v]
      rw [hv, Set.mem_Ico, Set.mem_Ioc]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    simp only [G, Set.indicator, he]
  have hgint (r : Vec3) : (∫ t : ℝ, G r t) = F r := by
    rw [hgt, integral_indicator measurableSet_Ioc, setIntegral_const]
    simp [Measure.real, Real.volume_Ioc, show r j - (r j - 1) = 1 by ring]
  have hgnorm (r : Vec3) : (∫ t : ℝ, ‖G r t‖) = ‖F r‖ := by
    have he : (fun t : ℝ => ‖G r t‖) =
        (Set.Ioc (r j - 1) (r j)).indicator (fun _ : ℝ => ‖F r‖) := by
      rw [hgt]
      funext t
      by_cases ht : t ∈ Set.Ioc (r j - 1) (r j) <;> simp [ht]
    rw [he, integral_indicator measurableSet_Ioc, setIntegral_const]
    simp [Measure.real, Real.volume_Ioc, show r j - (r j - 1) = 1 by ring]
  have hgi : Integrable (Function.uncurry G) (volume.prod volume) := by
    apply (integrable_prod_iff hgm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards with r
      change Integrable (G r) volume
      rw [hgt]
      rw [integrable_indicator_iff measurableSet_Ioc]
      exact (continuous_const.intervalIntegrable (μ := volume) (r j - 1) (r j)).1
    · change Integrable (fun r : Vec3 => ∫ t : ℝ, ‖G r t‖) volume
      simp_rw [hgnorm]
      exact hi.norm
  let H (t : ℝ) (r : Vec3) := G (r + t • v) t
  have hhm : Measurable (Function.uncurry H) := by
    have hm : Measurable (fun p : ℝ × Vec3 => (p.2 + p.1 • v, p.1)) := by
      fun_prop
    exact hgm.comp hm
  have hhe (t : ℝ) :
      H t = s.indicator (fun r : Vec3 => F (r + t • v)) := by
    funext r
    simp [H, G, Set.indicator]
  have hhi : Integrable (Function.uncurry H) (volume.prod volume) := by
    apply (integrable_prod_iff hhm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards with t
      change Integrable (H t) volume
      rw [hhe]
      apply Integrable.indicator _ hs
      by_contra h
      have he : (∫ r : Vec3, F (r + t • v)) = ∫ r : Vec3, F r :=
        integral_add_right_eq_self F (t • v)
      exact hn (he.symm.trans (integral_undef h))
    · change Integrable (fun t : ℝ => ∫ r : Vec3, ‖H t r‖) volume
      have he (t : ℝ) :
          (∫ r : Vec3, ‖H t r‖) = ∫ r : Vec3, ‖G r t‖ :=
        integral_add_right_eq_self (fun r : Vec3 => ‖G r t‖) (t • v)
      simp_rw [he]
      exact ((integrable_prod_iff' hgm.aestronglyMeasurable).mp hgi).2
  have hzero (r : Vec3) : (∫ t : ℝ, H t r) = 0 := by
    by_cases hr : r ∈ s
    · simp_rw [hhe, Set.indicator_of_mem hr]
      exact hz r
    · simp_rw [hhe, Set.indicator_of_notMem hr]
      simp
  apply hn
  calc
    _ = ∫ r : Vec3, ∫ t : ℝ, G r t := by simp_rw [hgint]
    _ = ∫ t : ℝ, ∫ r : Vec3, G r t := integral_integral_swap hgi
    _ = ∫ t : ℝ, ∫ r : Vec3, H t r := by
      apply integral_congr_ae
      filter_upwards with t
      exact (integral_add_right_eq_self (fun r : Vec3 => G r t) (t • v)).symm
    _ = ∫ r : Vec3, ∫ t : ℝ, H t r := integral_integral_swap hhi
    _ = 0 := by simp [hzero]

private lemma compact_directional_integral {f : Vec3 → ℂ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (j : Fin 3) :
    (∫ r : Vec3, fderiv ℝ f r (EuclideanSpace.single j 1)) = 0 := by
  let v : Vec3 := EuclideanSpace.single j 1
  let D : Vec3 → ℂ := fun r => fderiv ℝ f r v
  have hd : Continuous D :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  apply integral_zero_of_zero_lines D hd.measurable j
  intro r
  have hcoord : Continuous (fun x : Vec3 => x j) :=
    (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).continuous
  have hk : IsCompact ((fun x : Vec3 => x j) '' tsupport f) :=
    hc.image hcoord
  obtain ⟨l, hl⟩ := hk.bddBelow
  obtain ⟨u, hu⟩ := hk.bddAbove
  let a := l - r j - 1
  let b := max (a + 1) (u - r j + 1)
  have hab : a ≤ b := by
    have h := le_max_left (a + 1) (u - r j + 1)
    unfold b
    linarith
  have hout (t : ℝ) (ht : t ≤ a ∨ b ≤ t) :
      r + t • v ∉ tsupport f := by
    intro hmem
    have hlow := hl (Set.mem_image_of_mem (fun x : Vec3 => x j) hmem)
    have hupp := hu (Set.mem_image_of_mem (fun x : Vec3 => x j) hmem)
    have he : (r + t • v) j = r j + t := by
      simp [v]
    change l ≤ (r + t • v) j at hlow
    change (r + t • v) j ≤ u at hupp
    rw [he] at hlow hupp
    rcases ht with ht | ht
    · unfold a at ht
      linarith
    · have hb : u - r j + 1 ≤ b := le_max_right _ _
      linarith
  have hzero (x : Vec3) (hx : x ∉ tsupport f) : f x = 0 := by
    by_contra h
    exact hx (subset_closure h)
  have hd0 (x : Vec3) (hx : x ∉ tsupport f) : D x = 0 := by
    have he : f =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      exact hzero y hy
    unfold D
    rw [he.fderiv_eq]
    simp
  have hline : Continuous (fun t : ℝ => D (r + t • v)) := by
    fun_prop
  have hcalc :
      (∫ t in a..b, D (r + t • v)) = f (r + b • v) - f (r + a • v) := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => line_hasDerivAt (hf.differentiable (by norm_num)) r v t)
      (hline.intervalIntegrable a b)
  rw [hzero _ (hout b (Or.inr le_rfl)), hzero _ (hout a (Or.inl le_rfl)),
    sub_zero, intervalIntegral.integral_of_le hab] at hcalc
  change (∫ t : ℝ, D (r + t • v)) = 0
  calc
    _ = ∫ t : ℝ, (Set.Ioc a b).indicator (fun s => D (r + s • v)) t := by
      apply integral_congr_ae
      filter_upwards with t
      by_cases ht : t ∈ Set.Ioc a b
      · simp [ht]
      · rw [Set.indicator_of_notMem ht]
        apply hd0
        apply hout
        simp only [Set.mem_Ioc, not_and, not_le] at ht
        exact or_iff_not_imp_left.mpr fun h => (ht (lt_of_not_ge h)).le
    _ = 0 := by
      rw [integral_indicator measurableSet_Ioc]
      exact hcalc

private lemma compact_mul_integrable {f g : Vec3 → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun r => f r * g r) volume := by
  exact (hf.mul hg).integrable_of_hasCompactSupport (hc.mul_left)

private lemma gaussian_weak_deriv (N a b : ℝ) (j : Fin 3) :
    IsWeakPartialDeriv (gaussTrialFun N a b)
      (fun r => gaussTrialGrad N a b r j) j := by
  intro φ hφ hc
  let v : Vec3 := EuclideanSpace.single j 1
  let f := gaussTrialFun N a b
  have hf : ContDiff ℝ 1 f := gaussian_contDiff N a b
  have hdc : Continuous (fun r => fderiv ℝ φ r v) :=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdf : Continuous (fun r => fderiv ℝ f r v) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hsc : HasCompactSupport (fun r => fderiv ℝ φ r v) := by
    change IsCompact (closure (Function.support (fun r => fderiv ℝ φ r v)))
    apply (show IsCompact (tsupport φ) from hc).of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closure
    intro x hx
    by_contra hn
    have he : φ =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy
      by_contra h
      exact hy (subset_closure h)
    change fderiv ℝ φ x v ≠ 0 at hx
    rw [he.fderiv_eq] at hx
    simp at hx
  have hi := compact_mul_integrable hf.continuous hdc hsc
  have hi' := compact_mul_integrable hdf hφ.continuous hc
  have hprod : HasCompactSupport (fun r => f r * φ r) := hc.mul_left
  have hz := compact_directional_integral (hf.mul hφ) hprod j
  have he (r : Vec3) :
      fderiv ℝ (fun x => f x * φ x) r v =
        f r * fderiv ℝ φ r v + fderiv ℝ f r v * φ r := by
    have h := ((hf.differentiable (by norm_num) r).hasFDerivAt.mul
      (hφ.differentiable (by norm_num) r).hasFDerivAt).fderiv
    change fderiv ℝ (f * φ) r v = _
    rw [h]
    simp [mul_comm, add_comm]
  change (∫ r : Vec3, fderiv ℝ (fun x => f x * φ x) r v) = 0 at hz
  simp_rw [he] at hz
  rw [integral_add hi hi'] at hz
  have hd (r : Vec3) : fderiv ℝ f r v = gaussTrialGrad N a b r j :=
    gaussian_fderiv N a b r j
  simp_rw [hd] at hz
  exact eq_neg_of_add_eq_zero_left hz

/-- Every normalized 3D axisymmetric Gaussian `gaussTrialFun N σPerp σZ` (`N, σPerp, σZ > 0`)
is a concrete `SigmaState3D` with exact `psi` and `grad`. -/
theorem gaussTrial_exists_sigmaState {N σPerp σZ : ℝ} (hN : 0 < N) (hP : 0 < σPerp) (hZ : 0 < σZ) :
    ∃ ψ : SigmaState3D,
      ψ.psi = gaussTrialFun N σPerp σZ ∧
      ψ.grad = gaussTrialGrad N σPerp σZ := by
  refine ⟨{
    psi := gaussTrialFun N σPerp σZ
    grad := gaussTrialGrad N σPerp σZ
    memLp_psi := gaussian_memLp hN hP hZ 2 (by norm_num) (by norm_num)
    memLp_grad := gaussian_grad_memLp hN hP hZ
    weakDeriv := gaussian_weak_deriv N σPerp σZ
    memLp_four := gaussian_memLp hN hP hZ 4 (by norm_num) (by norm_num)
    memLp_five := gaussian_memLp hN hP hZ 5 (by norm_num) (by norm_num)
    memLp_r := gaussian_weight_memLp hN hP hZ
  }, rfl, rfl⟩

private noncomputable def gaussianSpectrum (a b : ℝ) (k : Vec3) : ℝ :=
  Real.exp (-(a ^ 2 * (k 0 ^ 2 + k 1 ^ 2) + b ^ 2 * k 2 ^ 2) / 2)

private lemma gaussian_fourier_norm_sq {N a b : ℝ}
    (hN : 0 < N) (ha : 0 < a) (hb : 0 < b) (k : Vec3) :
    ‖rhoHatFun (gaussTrialFun N a b) k‖ ^ 2 =
      N ^ 2 * gaussianSpectrum a b k := by
  let B (j : Fin 3) : ℂ := (((gaussianWidth a b j ^ 2)⁻¹ : ℝ) : ℂ)
  let C (p : Vec3) (j : Fin 3) : ℂ := -Complex.I * (p j : ℂ)
  let A : ℂ := ((N / gaussianVolume a b : ℝ) : ℂ)
  let D : ℂ := ∏ j : Fin 3, ((Real.pi : ℂ) / B j) ^ (1 / 2 : ℂ)
  let E (p : Vec3) : ℝ :=
    -(a ^ 2 * (p 0 ^ 2 + p 1 ^ 2) + b ^ 2 * p 2 ^ 2) / 4
  have hB (j : Fin 3) : 0 < (B j).re := by
    have hw := gaussianWidth_pos ha hb j
    simp only [B, Complex.ofReal_re]
    positivity
  have hquad (r : Vec3) :
      (rhoFun (gaussTrialFun N a b) r : ℂ) =
        A * Complex.exp (-(∑ j, B j * (r j : ℂ) ^ 2)) := by
    rw [rhoFun_gaussTrial hN ha hb r, gaussian_amplitude ha hb,
      mul_assoc (N / gaussianVolume a b) _ _,
      mul_assoc (N / gaussianVolume a b) _ _,
      ← Real.exp_add, ← Real.exp_add, Complex.ofReal_mul, Complex.ofReal_exp]
    unfold A
    congr 2
    simp [B, gaussianWidth, Fin.sum_univ_three, div_eq_mul_inv]
    <;> ring
  have hlin (p r : Vec3) :
      -Complex.I * ((inner ℝ p r : ℝ) : ℂ) =
        ∑ j, C p j * (r j : ℂ) := by
    simp only [C, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hE (p : Vec3) :
      (∑ j, C p j ^ 2 / (4 * B j)) = (E p : ℂ) := by
    simp only [C, mul_pow, neg_sq, Complex.I_sq]
    simp [B, E, gaussianWidth, Fin.sum_univ_three, div_eq_mul_inv, mul_inv_rev]
    <;> ring
  have hFT (p : Vec3) :
      rhoHatFun (gaussTrialFun N a b) p =
        A * (D * Complex.exp (E p : ℂ)) := by
    unfold rhoHatFun fourier3
    rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding]
    calc
      _ = ∫ x : Fin 3 → ℝ, A *
          Complex.exp (-(∑ j, B j * (x j : ℂ) ^ 2) +
            ∑ j, C p j * (x j : ℂ)) := by
        apply integral_congr_ae
        filter_upwards with x
        let r : Vec3 := WithLp.toLp 2 x
        change Complex.exp (-Complex.I * ((inner ℝ p r : ℝ) : ℂ)) *
          (rhoFun (gaussTrialFun N a b) r : ℂ) =
          A * Complex.exp (-(∑ j, B j * (r j : ℂ) ^ 2) +
            ∑ j, C p j * (r j : ℂ))
        rw [hquad, hlin, Complex.exp_add]
        ring
      _ = _ := by
        rw [integral_const_mul]
        apply congrArg (fun z : ℂ => A * z)
        simpa only [D, Finset.sum_add_distrib, neg_mul,
          Finset.sum_neg_distrib, Finset.prod_mul_distrib,
          ← Complex.exp_sum, hE, one_div] using
          GaussianFourier.integral_cexp_neg_sum_mul_add hB (C p)
  have hzero : rhoHatFun (gaussTrialFun N a b) 0 = (N : ℂ) := by
    unfold rhoHatFun fourier3
    simp only [inner_zero_left, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_mul, integral_complex_ofReal]
    exact congrArg Complex.ofReal (massFun_gaussTrial hN ha hb)
  have hE0 : E 0 = 0 := by simp [E]
  rw [hFT, hE0, Complex.ofReal_zero, Complex.exp_zero, mul_one] at hzero
  rw [hFT, ← mul_assoc, hzero, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Complex.norm_exp, Complex.ofReal_re,
    sq (Real.exp (E k)), ← Real.exp_add]
  unfold gaussianSpectrum E
  congr 2
  ring

private noncomputable def spectralVolume (a b : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi) ^ 3 / (a ^ 2 * b)

private lemma spectralVolume_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < spectralVolume a b := by
  unfold spectralVolume
  positivity

private lemma gaussian_spectrum_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ k : Vec3, gaussianSpectrum a b k) = spectralVolume a b := by
  let x := Real.sqrt 2 / a
  let y := Real.sqrt 2 / b
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have hx2 : x ^ 2 = 2 / a ^ 2 := by
    unfold x
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hy2 : y ^ 2 = 2 / b ^ 2 := by
    unfold y
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have he (k : Vec3) :
      gaussianSpectrum a b k =
        Real.exp (-(k 0 ^ 2 / x ^ 2)) *
        Real.exp (-(k 1 ^ 2 / x ^ 2)) *
        Real.exp (-(k 2 ^ 2 / y ^ 2)) := by
    unfold gaussianSpectrum
    rw [← Real.exp_add, ← Real.exp_add, hx2, hy2]
    congr 1
    field_simp
    <;> ring
  simp_rw [he]
  rw [gaussian_kernel_integral hx hy]
  unfold spectralVolume gaussianVolume x y
  rw [← sqrt_cube_eq_rpow Real.pi_pos.le,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp
  <;> ring

private noncomputable def spectralRatio (a b u : ℝ) : ℝ :=
  (a / b) ^ 2 * u ^ 2 / (1 + ((a / b) ^ 2 - 1) * u ^ 2)

private noncomputable def spectralKernel (a b u : ℝ) (k : Vec3) : ℝ :=
  b ^ 2 / u ^ 3 * (k 2 ^ 2 *
    (gaussianSpectrum a b k *
      (Real.exp (b ^ 2 / 2 * rSq k) * Real.exp (-(b ^ 2 / 2 * rSq k / u ^ 2)))))

private lemma spectral_denominator_pos {a b u : ℝ} (ha : 0 < a)
    (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    0 < a ^ 2 * u ^ 2 + b ^ 2 * (1 - u ^ 2) := by
  have hu0 := hu.1
  have hu1 : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.2]
  positivity

private lemma spectral_ratio_eq {a b u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    spectralRatio a b u =
      a ^ 2 * u ^ 2 / (a ^ 2 * u ^ 2 + b ^ 2 * (1 - u ^ 2)) := by
  have hd := spectral_denominator_pos (b := b) ha hu
  have he : 1 + ((a / b) ^ 2 - 1) * u ^ 2 =
      (a ^ 2 * u ^ 2 + b ^ 2 * (1 - u ^ 2)) / b ^ 2 := by
    field_simp
    <;> ring
  unfold spectralRatio
  rw [he]
  field_simp
  <;> ring

private lemma spectral_ratio_bounds {a b u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    0 < spectralRatio a b u ∧ spectralRatio a b u ≤ 1 := by
  rw [spectral_ratio_eq ha hb hu]
  have hd := spectral_denominator_pos (b := b) ha hu
  have hu0 := hu.1
  have hu1 : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.2]
  constructor
  · positivity
  · apply (div_le_iff₀ hd).mpr
    rw [one_mul]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hu1)

private lemma spectral_kernel_integral_k {a b u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    (∫ k : Vec3, spectralKernel a b u k) =
      spectralVolume a b * spectralRatio a b u := by
  let d := a ^ 2 * u ^ 2 + b ^ 2 * (1 - u ^ 2)
  have hd : 0 < d := spectral_denominator_pos ha hu
  have hu0 := hu.1
  let x := Real.sqrt 2 * u / Real.sqrt d
  let y := Real.sqrt 2 * u / b
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have hx2 : x ^ 2 = 2 * u ^ 2 / d := by
    unfold x
    rw [div_pow, mul_pow, Real.sq_sqrt hd.le,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hy2 : y ^ 2 = 2 * u ^ 2 / b ^ 2 := by
    unfold y
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have he (k : Vec3) :
      gaussianSpectrum a b k *
          (Real.exp (b ^ 2 / 2 * rSq k) *
           Real.exp (-(b ^ 2 / 2 * rSq k / u ^ 2))) =
        Real.exp (-(k 0 ^ 2 / x ^ 2)) *
        Real.exp (-(k 1 ^ 2 / x ^ 2)) *
        Real.exp (-(k 2 ^ 2 / y ^ 2)) := by
    unfold gaussianSpectrum
    simp only [← Real.exp_add, hx2, hy2]
    congr 1
    field_simp
    <;> unfold d rSq
    <;> ring
  calc
    _ = ∫ k : Vec3, b ^ 2 / u ^ 3 *
        (Real.exp (-(k 0 ^ 2 / x ^ 2)) *
         Real.exp (-(k 1 ^ 2 / x ^ 2)) *
         (k 2 ^ 2 * Real.exp (-(k 2 ^ 2 / y ^ 2)))) := by
      apply integral_congr_ae
      filter_upwards with k
      unfold spectralKernel
      rw [he]
      ring
    _ = Real.sqrt Real.pi ^ 3 * (b ^ 2 / u ^ 3) * x ^ 2 * y ^ 3 / 2 := by
      rw [integral_const_mul, integral_vec3_sep
        (f0 := fun t => Real.exp (-(t ^ 2 / x ^ 2)))
        (f1 := fun t => Real.exp (-(t ^ 2 / x ^ 2)))
        (f2 := fun t => t ^ 2 * Real.exp (-(t ^ 2 / y ^ 2))),
        integral_exp_neg_div_sq hx, integral_sq_mul_exp_neg_div_sq hy]
      ring
    _ = _ := by
      rw [hx2, spectral_ratio_eq ha hb hu]
      change _ = spectralVolume a b * (a ^ 2 * u ^ 2 / d)
      unfold spectralVolume y
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp
      <;> ring

private lemma spectral_kernel_integral_u {a b : ℝ} (hb : 0 < b) (k : Vec3)
    (hi : IntegrableOn (fun u => spectralKernel a b u k) (Set.Ioc (0 : ℝ) 1)) :
    (∫ u in Set.Ioc (0 : ℝ) 1, spectralKernel a b u k) =
      kHatZSq k * gaussianSpectrum a b k := by
  by_cases hk : k = 0
  · subst k
    simp [spectralKernel, kHatZSq, rSq]
  have hr := rSq_pos_of_ne_zero hk
  let c := b ^ 2 / 2 * rSq k
  have hc : 0 < c := by unfold c; positivity
  let f (u : ℝ) := if u = 0 then 0 else Real.exp (-(c / u ^ 2))
  have hd (x : ℝ) (hx : x ≠ 0) :
      HasDerivAt f (Real.exp (-(c / x ^ 2)) * (2 * c / x ^ 3)) x := by
    have h := ((hasDerivAt_const x c).div ((hasDerivAt_id' x).pow 2)
      (show x ^ 2 ≠ 0 from pow_ne_zero 2 hx)).neg.exp
    have he : f =ᶠ[𝓝 x] (fun u : ℝ => Real.exp (-(c / u ^ 2))) := by
      filter_upwards [eventually_ne_nhds hx] with u hu
      simp [f, hu]
    have hd' : HasDerivAt (fun u : ℝ => Real.exp (-(c / u ^ 2)))
        (Real.exp (-(c / x ^ 2)) * (2 * c / x ^ 3)) x := by
      convert h using 1 <;> norm_num <;> field_simp <;> ring
    exact hd'.congr_of_eventuallyEq he
  have hf : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst x
      change Tendsto f (𝓝 0) (𝓝 (f 0))
      rw [show f 0 = 0 by simp [f]]
      have hlim : Tendsto (fun u : ℝ => u ^ 2 / c) (𝓝 0) (𝓝 0) := by
        have hcont : Continuous (fun u : ℝ => u ^ 2 / c) := by fun_prop
        simpa [ContinuousAt] using hcont.continuousAt (x := 0)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim ?_ ?_
      · intro u
        unfold f
        split <;> positivity
      · intro u
        by_cases hu : u = 0
        · simp [f, hu]
        · rw [show f u = Real.exp (-(c / u ^ 2)) by simp [f, hu],
            Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
          calc
            (1 : ℝ) = u ^ 2 / c * (c / u ^ 2) := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left
              (by linarith [Real.add_one_le_exp (c / u ^ 2)]) (by positivity)
    · exact (hd x hx).continuousAt
  let A := (k 2 ^ 2 / rSq k * gaussianSpectrum a b k) * Real.exp c
  have hder (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
      HasDerivAt (fun u => A * f u) (spectralKernel a b x k) x := by
    have hx0 := hx.1
    have he : spectralKernel a b x k =
        A * (Real.exp (-(c / x ^ 2)) * (2 * c / x ^ 3)) := by
      unfold spectralKernel A c
      field_simp
      <;> ring
    rw [he]
    exact (hd x hx0.ne').const_mul A
  have hcalc : (∫ u in (0 : ℝ)..1, spectralKernel a b u k) =
      A * f 1 - A * f 0 := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (show ContinuousOn (fun u => A * f u) (Set.Icc (0 : ℝ) 1) from
        (continuous_const.mul hf).continuousOn)
      hder ⟨hi, by simp⟩
  rw [intervalIntegral.integral_of_le zero_le_one] at hcalc
  rw [hcalc, show f 0 = 0 by simp [f],
    show f 1 = Real.exp (-c) by simp [f], mul_zero, sub_zero]
  unfold A kHatZSq
  rw [if_neg hr.ne', mul_assoc, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, mul_one]

private lemma spectral_kernel_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (Function.uncurry (spectralKernel a b))
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod volume) := by
  have hm : Measurable (Function.uncurry (spectralKernel a b)) := by
    have hcoord (i : Fin 3) : Measurable (fun p : ℝ × Vec3 => p.2 i) :=
      (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous.measurable.comp measurable_snd
    unfold Function.uncurry spectralKernel gaussianSpectrum rSq
    fun_prop
  have hv := spectralVolume_pos ha hb
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    change Integrable (spectralKernel a b u) volume
    by_contra h
    have he := spectral_kernel_integral_k ha hb hu
    rw [integral_undef h] at he
    exact (mul_pos hv (spectral_ratio_bounds ha hb hu).1).ne' he.symm
  · have hc : IntegrableOn (fun _ : ℝ => spectralVolume a b) (Set.Ioc (0 : ℝ) 1) :=
      (continuous_const.intervalIntegrable (0 : ℝ) 1).1
    have hrat : Integrable (fun u => spectralVolume a b * spectralRatio a b u)
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      have hm' : Measurable (fun u => spectralVolume a b * spectralRatio a b u) := by
        unfold spectralRatio
        fun_prop
      apply Integrable.mono' hc hm'.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      obtain ⟨hp, hle⟩ := spectral_ratio_bounds ha hb hu
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos hv hp)]
      exact mul_le_of_le_one_right hv.le hle
    apply hrat.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    change spectralVolume a b * spectralRatio a b u =
      ∫ k : Vec3, ‖spectralKernel a b u k‖
    have hn (k : Vec3) : ‖spectralKernel a b u k‖ = spectralKernel a b u k := by
      have hu0 := hu.1
      rw [Real.norm_eq_abs, abs_of_nonneg]
      unfold spectralKernel gaussianSpectrum
      positivity
    simp_rw [hn]
    exact (spectral_kernel_integral_k ha hb hu).symm

private lemma gaussian_spectral_axial {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ k : Vec3, kHatZSq k * gaussianSpectrum a b k) =
      spectralVolume a b * (∫ u in (0 : ℝ)..1, spectralRatio a b u) := by
  have hi := spectral_kernel_integrable ha hb
  have hsections := ((integrable_prod_iff' hi.aestronglyMeasurable).mp hi).1
  calc
    _ = ∫ k : Vec3, ∫ u in Set.Ioc (0 : ℝ) 1, spectralKernel a b u k := by
      apply integral_congr_ae
      filter_upwards [hsections] with k hk
      exact (spectral_kernel_integral_u hb k hk).symm
    _ = ∫ u in Set.Ioc (0 : ℝ) 1, ∫ k : Vec3, spectralKernel a b u k :=
      (integral_integral_swap hi).symm
    _ = _ := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact spectral_kernel_integral_k ha hb hu

private lemma gaussian_spectral_shape {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ k : Vec3, (kHatZSq k - 1 / 3) * gaussianSpectrum a b k) =
      -((2 * Real.pi) ^ 3 /
        (3 * ((2 * Real.pi) ^ ((3 : ℝ) / 2) * a ^ 2 * b))) * fDip (a / b) := by
  have hi : Integrable (gaussianSpectrum a b) volume := by
    by_contra h
    have he := gaussian_spectrum_integral ha hb
    rw [integral_undef h] at he
    exact (spectralVolume_pos ha hb).ne' he.symm
  have hh : Integrable (fun k => kHatZSq k * gaussianSpectrum a b k) volume := by
    have hm : Measurable (fun k => kHatZSq k * gaussianSpectrum a b k) := by
      have hcoord (i : Fin 3) : Measurable (fun k : Vec3 => k i) :=
        (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous.measurable
      have he (k : Vec3) : kHatZSq k = k 2 ^ 2 / rSq k := by
        unfold kHatZSq
        split
        · rename_i h
          rw [h, div_zero]
        · rfl
      simp_rw [he]
      unfold gaussianSpectrum rSq
      fun_prop
    apply hi.mono' hm.aestronglyMeasurable
    filter_upwards with k
    have hp : 0 < gaussianSpectrum a b k := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (kHatZSq_nonneg k) hp.le)]
    exact mul_le_of_le_one_left hp.le (kHatZSq_le_one k)
  have hv : spectralVolume a b =
      (2 * Real.pi) ^ 3 / ((2 * Real.pi) ^ ((3 : ℝ) / 2) * a ^ 2 * b) := by
    have hp : 0 < 2 * Real.pi := by positivity
    have he : (2 * Real.pi) ^ 3 = (Real.sqrt (2 * Real.pi) ^ 3) ^ 2 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt hp.le]
    unfold spectralVolume
    rw [← sqrt_cube_eq_rpow hp.le, he]
    field_simp
    <;> ring
  simp_rw [sub_mul]
  rw [integral_sub hh (hi.const_mul (1 / 3 : ℝ)),
    integral_const_mul, gaussian_spectral_axial ha hb,
    gaussian_spectrum_integral ha hb, hv]
  unfold fDip spectralRatio
  ring

private lemma gaussian_dipolar_eval (P : PhysicalParams) {N a b : ℝ}
    (hN : 0 < N) (ha : 0 < a) (hb : 0 < b) :
    dipolarEnergyFun P (gaussTrialFun N a b) =
      -(P.Cdd / 6) * rhoL2SqFun (gaussTrialFun N a b) * fDip (a / b) := by
  unfold dipolarEnergyFun
  have he (k : Vec3) :
      (kHatZSq k - 1 / 3) * ‖rhoHatFun (gaussTrialFun N a b) k‖ ^ 2 =
        N ^ 2 * ((kHatZSq k - 1 / 3) * gaussianSpectrum a b k) := by
    rw [gaussian_fourier_norm_sq hN ha hb k]
    ring
  simp_rw [he]
  rw [integral_const_mul, gaussian_spectral_shape ha hb,
    gaussian_contact_eval hN ha hb]
  have hp := Real.pi_pos
  have hpow : 0 < (2 * Real.pi) ^ ((3 : ℝ) / 2) := by positivity
  field_simp
  <;> ring

/-- Exact closed-form evaluations of mass, kinetic, trap, contact, LHY, and dipolar energies
on `gaussTrialFun N σPerp σZ` (`N, σPerp, σZ > 0`). -/
theorem gaussTrial_energy_evals (P : PhysicalParams) (V : TrapParams) (haxi : V.IsAxisym)
    {N σPerp σZ : ℝ} (hN : 0 < N) (hP : 0 < σPerp) (hZ : 0 < σZ) :
    massFun (gaussTrialFun N σPerp σZ) = N ∧
    kineticPerpFun P (gaussTrialGrad N σPerp σZ) = (P.hbar ^ 2 / (2 * P.mass)) * N / σPerp ^ 2 ∧
    kineticZFun P (gaussTrialGrad N σPerp σZ) = (P.hbar ^ 2 / (2 * P.mass)) * N / (2 * σZ ^ 2) ∧
    trapPerpFun P V (gaussTrialFun N σPerp σZ) = (P.mass / 2) * V.omegaX ^ 2 * N * σPerp ^ 2 ∧
    trapZFun P V (gaussTrialFun N σPerp σZ) = (P.mass / 2) * V.omegaZ ^ 2 * N * (σZ ^ 2 / 2) ∧
    rhoL2SqFun (gaussTrialFun N σPerp σZ) =
      N ^ 2 / ((2 * Real.pi) ^ ((3 : ℝ) / 2) * σPerp ^ 2 * σZ) ∧
    lhyEnergyFun P (gaussTrialFun N σPerp σZ) =
      P.gammaQF * ((2 : ℝ) / 5) ^ ((5 : ℝ) / 2) * Real.pi ^ (-(9 : ℝ) / 4) *
        N ^ ((5 : ℝ) / 2) * σPerp ^ (-(3 : ℝ)) * σZ ^ (-(3 : ℝ) / 2) ∧
    dipolarEnergyFun P (gaussTrialFun N σPerp σZ) =
      -(P.Cdd / 6) * rhoL2SqFun (gaussTrialFun N σPerp σZ) * fDip (σPerp / σZ) := by
  refine ⟨massFun_gaussTrial hN hP hZ, ?_, ?_,
    gaussian_trap_perp_eval P V haxi hN hP hZ, ?_,
    gaussian_contact_eval hN hP hZ, gaussian_lhy_eval P hN hP hZ,
    gaussian_dipolar_eval P hN hP hZ⟩
  · unfold kineticPerpFun kineticJFun
    rw [gaussian_grad_eval hN hP hZ 0, gaussian_grad_eval hN hP hZ 1]
    norm_num [gaussianWidth]
    <;> ring
  · unfold kineticZFun kineticJFun
    rw [gaussian_grad_eval hN hP hZ 2]
    simp only [gaussianWidth, if_true]
    ring
  · unfold trapZFun
    rw [gaussian_second_moment hN hP hZ 2]
    simp only [gaussianWidth, if_true]
    ring

private lemma box_vol_pos (L : BoxParams) : 0 < L.vol :=
  mul_pos (mul_pos L.hLx L.hLy) L.hLz

private noncomputable def boxSide (L : BoxParams) (j : Fin 3) : ℝ :=
  ![L.Lx, L.Ly, L.Lz] j

private lemma boxSide_pos (L : BoxParams) (j : Fin 3) : 0 < boxSide L j := by
  fin_cases j
  · exact L.hLx
  · exact L.hLy
  · exact L.hLz

private lemma box_domain_iff (L : BoxParams) (r : Vec3) :
    r ∈ L.domain ↔ ∀ j : Fin 3, r j ∈ Set.Ico 0 (boxSide L j) := by
  simp [BoxParams.domain, boxSide, Fin.forall_fin_succ, Set.mem_Ico, and_assoc]

private lemma box_domain_measurable (L : BoxParams) : MeasurableSet L.domain := by
  have he : L.domain = ⋂ j : Fin 3,
      (fun x : Vec3 => x j) ⁻¹' Set.Ico 0 (boxSide L j) := by
    ext r
    simp only [box_domain_iff, Set.mem_iInter, Set.mem_preimage]
  rw [he]
  apply MeasurableSet.iInter
  intro j
  exact (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).continuous.measurable measurableSet_Ico

private lemma box_volume_real (L : BoxParams) :
    (volume L.domain).toReal = L.vol := by
  let f (a : ℝ) := (Set.Ico 0 a).indicator (fun _ : ℝ => (1 : ℝ))
  have hf (a : ℝ) (ha : 0 < a) : (∫ x : ℝ, f a x) = a := by
    unfold f
    rw [integral_indicator measurableSet_Ico, setIntegral_const]
    simp [Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal ha.le]
  have he (r : Vec3) :
      L.domain.indicator (fun _ => (1 : ℝ)) r =
        f L.Lx (r 0) * f L.Ly (r 1) * f L.Lz (r 2) := by
    by_cases hx : r 0 ∈ Set.Ico 0 L.Lx
    · by_cases hy : r 1 ∈ Set.Ico 0 L.Ly
      · by_cases hz : r 2 ∈ Set.Ico 0 L.Lz
        · have hr : r ∈ L.domain :=
            ⟨hx.1, hx.2, hy.1, hy.2, hz.1, hz.2⟩
          simp [f, hr, hx, hy, hz]
        · have hr : r ∉ L.domain := fun h => hz ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
          simp [f, hr, hz]
      · have hr : r ∉ L.domain := fun h => hy ⟨h.2.2.1, h.2.2.2.1⟩
        simp [f, hr, hy]
    · have hr : r ∉ L.domain := fun h => hx ⟨h.1, h.2.1⟩
      simp [f, hr, hx]
  calc
    _ = ∫ r : Vec3, L.domain.indicator (fun _ => (1 : ℝ)) r := by
      rw [integral_indicator (box_domain_measurable L), setIntegral_const]
      simp [Measure.real]
    _ = ∫ r : Vec3, f L.Lx (r 0) * f L.Ly (r 1) * f L.Lz (r 2) := by
      exact integral_congr_ae (Eventually.of_forall he)
    _ = L.vol := by
      rw [integral_vec3_sep (f0 := f L.Lx) (f1 := f L.Ly) (f2 := f L.Lz),
        hf _ L.hLx, hf _ L.hLy, hf _ L.hLz]
      rfl

private lemma box_finite (L : BoxParams) :
    IsFiniteMeasure (volume.restrict L.domain) := by
  constructor
  rw [Measure.restrict_apply_univ]
  apply lt_top_iff_ne_top.mpr
  intro h
  have he := box_volume_real L
  rw [h, ENNReal.toReal_top] at he
  exact (box_vol_pos L).ne' he.symm

private lemma box_integral_const (L : BoxParams) (c : ℂ) :
    (∫ _r in L.domain, c) = (L.vol : ℂ) * c := by
  rw [setIntegral_const]
  simp [Measure.real, box_volume_real, Complex.real_smul]

private lemma box_integral_const_real (L : BoxParams) (c : ℝ) :
    (∫ _r in L.domain, c) = L.vol * c := by
  rw [setIntegral_const]
  simp [Measure.real, box_volume_real]

private lemma box_periodic_directional_integral (L : BoxParams) (j : Fin 3)
    (φ : Vec3 → ℂ) (hφ : ContDiff ℝ 1 φ)
    (hp : ∀ r : Vec3, φ (r + boxSide L j • EuclideanSpace.single j 1) = φ r) :
    (∫ r in L.domain, fderiv ℝ φ r (EuclideanSpace.single j 1)) = 0 := by
  let v : Vec3 := EuclideanSpace.single j 1
  let D : Vec3 → ℂ := fun r => fderiv ℝ φ r v
  have hd : Continuous D :=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  rw [← integral_indicator (box_domain_measurable L)]
  apply integral_zero_of_zero_lines (L.domain.indicator D)
    (hd.measurable.indicator (box_domain_measurable L)) j
  intro r
  let a := -(r j)
  let b := boxSide L j - r j
  have hab : a ≤ b := by
    unfold a b
    linarith [boxSide_pos L j]
  have hcoord (i : Fin 3) (hi : i ≠ j) (t : ℝ) :
      (r + t • v) i = r i := by
    simp [v, hi, Ne.symm hi]
  have hj (t : ℝ) : (r + t • v) j = r j + t := by
    simp [v]
  by_cases hrest : ∀ i : Fin 3, i ≠ j → r i ∈ Set.Ico 0 (boxSide L i)
  · have hmem (t : ℝ) : r + t • v ∈ L.domain ↔ t ∈ Set.Ico a b := by
      rw [box_domain_iff]
      constructor
      · intro h
        have h' := h j
        rw [hj] at h'
        unfold a b
        exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
      · intro h i
        by_cases hi : i = j
        · subst i
          rw [hj]
          unfold a b at h
          exact ⟨by linarith [h.1], by linarith [h.2]⟩
        · rw [hcoord i hi]
          exact hrest i hi
    have he (t : ℝ) :
        L.domain.indicator D (r + t • v) =
          (Set.Ico a b).indicator (fun s => D (r + s • v)) t := by
      by_cases ht : t ∈ Set.Ico a b
      · simp [ht, (hmem t).mpr ht]
      · simp [ht, mt (hmem t).mp ht]
    have hline : Continuous (fun t : ℝ => D (r + t • v)) := by fun_prop
    have hcalc :
        (∫ t in a..b, D (r + t • v)) =
          φ (r + b • v) - φ (r + a • v) := by
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => line_hasDerivAt (hφ.differentiable (by norm_num)) r v t)
        (hline.intervalIntegrable a b)
    have hv : r + b • v = r + a • v + boxSide L j • v := by
      rw [add_assoc, ← add_smul]
      have hab' : b = a + boxSide L j := by unfold a b; ring
      rw [hab']
    change (∫ t : ℝ, L.domain.indicator D (r + t • v)) = 0
    simp_rw [he]
    rw [integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab, hcalc, hv]
    exact sub_eq_zero.mpr (hp _)
  · have he (t : ℝ) : r + t • v ∉ L.domain := by
      intro h
      apply hrest
      intro i hi
      have hi' := (box_domain_iff L _).mp h i
      rw [hcoord i hi] at hi'
      exact hi'
    change (∫ t : ℝ, L.domain.indicator D (r + t • v)) = 0
    simp [he]

private lemma box_constant_weak (L : BoxParams) (c : ℂ) (j : Fin 3)
    (φ : Vec3 → ℂ) (hφ : ContDiff ℝ 1 φ)
    (hx : ∀ r : Vec3, φ (r + L.Lx • EuclideanSpace.single 0 1) = φ r)
    (hy : ∀ r : Vec3, φ (r + L.Ly • EuclideanSpace.single 1 1) = φ r)
    (hz : ∀ r : Vec3, φ (r + L.Lz • EuclideanSpace.single 2 1) = φ r) :
    (∫ r in L.domain, c * fderiv ℝ φ r (EuclideanSpace.single j 1)) =
      -(∫ r in L.domain, (0 : ℂ) * φ r) := by
  have hp : ∀ r : Vec3, φ (r + boxSide L j • EuclideanSpace.single j 1) = φ r := by
    fin_cases j
    · exact hx
    · exact hy
    · exact hz
  rw [integral_const_mul, box_periodic_directional_integral L j φ hφ hp]
  simp

private noncomputable def boxConstant (L : BoxParams) (c : ℂ) : TorusState3D L := by
  letI := box_finite L
  exact {
    psi := fun _ => c
    grad := fun _ _ => 0
    periodic_x := fun _ => rfl
    periodic_y := fun _ => rfl
    periodic_z := fun _ => rfl
    memLp_psi := memLp_const c
    memLp_grad := fun _ => memLp_const 0
    weakDeriv := box_constant_weak L c
    memLp_four := memLp_const c
    memLp_five := memLp_const c
  }

private noncomputable def boxWave (L : BoxParams) (n : Fin 3 → ℤ) (r : Vec3) : ℂ :=
  Complex.exp (-Complex.I * ((inner ℝ (L.kVec n) r : ℝ) : ℂ))

private noncomputable def boxCoeff (L : BoxParams) (f : Vec3 → ℂ) (n : Fin 3 → ℤ) : ℂ :=
  ∫ r in L.domain, boxWave L n r * f r

private lemma box_kvec_zero (L : BoxParams) : L.kVec 0 = 0 := by
  ext i
  fin_cases i <;> simp [BoxParams.kVec]

private lemma box_coeff_zero (L : BoxParams) (f : Vec3 → ℂ) :
    boxCoeff L f 0 = ∫ r in L.domain, f r := by
  simp [boxCoeff, boxWave, box_kvec_zero]

private lemma box_density_zero {L : BoxParams} (ψ : TorusState3D L) :
    torusRhoHat L ψ.psi 0 = (torusMass ψ : ℂ) := by
  change boxCoeff L (fun r => ((‖ψ.psi r‖ ^ 2 : ℝ) : ℂ)) 0 = _
  rw [box_coeff_zero, torusMass, integral_complex_ofReal]

private noncomputable def boxDiagonal (w : Fin 3 → ℝ) : Vec3 →ₗ[ℝ] Vec3 where
  toFun r := WithLp.toLp 2 (fun i => w i * r i)
  map_add' r s := by
    ext i
    exact mul_add (w i) (r i) (s i)
  map_smul' c r := by
    ext i
    change w i * (c * r i) = c * (w i * r i)
    ring

private noncomputable def boxScaleMap (L : BoxParams) : Vec3 →ₗ[ℝ] Vec3 :=
  boxDiagonal (fun i => -boxSide L i)

private lemma box_scale_det_ne (L : BoxParams) :
    LinearMap.det (boxScaleMap L) ≠ 0 := by
  let T := boxDiagonal (fun i => (-boxSide L i)⁻¹)
  have ht : T * boxScaleMap L = 1 := by
    apply LinearMap.ext
    intro r
    ext i
    change (-boxSide L i)⁻¹ * (-boxSide L i * r i) = r i
    rw [← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr (boxSide_pos L i).ne'),
      one_mul]
  have he : LinearMap.det (T * boxScaleMap L) = 1 := by
    rw [ht, map_one]
  intro h
  rw [map_mul, h, mul_zero] at he
  exact zero_ne_one he

section UnitTorusMeasure

attribute [local instance 2000] instMeasureSpaceUnitAddCircle

private noncomputable def boxRep (t : UnitAddTorus (Fin 3)) : Fin 3 → ℝ :=
  (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 : ℝ)) t).1

private noncomputable def boxPull (L : BoxParams) (t : UnitAddTorus (Fin 3)) : Vec3 :=
  boxScaleMap L (WithLp.toLp 2 (boxRep t))

private lemma box_rep_coe (t : UnitAddTorus (Fin 3)) :
    (fun i => (boxRep t i : UnitAddCircle)) = t := by
  exact (UnitAddTorus.measurableEquivPiIoc
    (fun _ : Fin 3 => (-1 : ℝ))).symm_apply_apply t

private lemma box_pull_integral_det (L : BoxParams)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Vec3 → E) :
    (∫ t : UnitAddTorus (Fin 3), f (boxPull L t)) =
      |LinearMap.det (boxScaleMap L)|⁻¹ • (∫ r in L.domain, f r) := by
  let a : Fin 3 → ℝ := fun _ => -1
  let U := {x : Fin 3 → ℝ | ∀ i, x i ∈ Set.Ioc (a i) (a i + 1)}
  have hU : MeasurableSet U :=
    MeasurableSet.univ_pi' (fun i =>
      measurableSet_Ioc (a := a i) (b := a i + 1))
  have hrep (x : Fin 3 → ℝ) (hx : x ∈ U) :
      boxRep (fun i => (x i : UnitAddCircle)) = x := by
    let y : U := ⟨x, hx⟩
    have hy := (UnitAddTorus.measurableEquivPiIoc a).apply_symm_apply y
    exact congrArg (fun z : U => z.val) hy
  have hmem (x : Fin 3 → ℝ) :
      boxScaleMap L (WithLp.toLp 2 x) ∈ L.domain ↔ x ∈ U := by
    rw [box_domain_iff]
    change (∀ i, _ ) ↔ ∀ i, x i ∈ Set.Ioc (a i) (a i + 1)
    apply forall_congr'
    intro i
    change 0 ≤ -boxSide L i * x i ∧ -boxSide L i * x i < boxSide L i ↔
      -1 < x i ∧ x i ≤ -1 + 1
    have hp := boxSide_pos L i
    constructor <;> rintro ⟨h₀, h₁⟩ <;> constructor <;> nlinarith
  calc
    _ = ∫ x in U, f (boxPull L (fun i => (x i : UnitAddCircle))) :=
      UnitAddTorus.integral_preimage (fun t => f (boxPull L t)) a
    _ = ∫ x : Fin 3 → ℝ,
        L.domain.indicator f (boxScaleMap L (WithLp.toLp 2 x)) := by
      rw [← integral_indicator hU]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ U
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((hmem x).mpr hx)]
        unfold boxPull
        rw [hrep x hx]
      · rw [Set.indicator_of_notMem hx,
          Set.indicator_of_notMem (mt (hmem x).mp hx)]
    _ = ∫ r : Vec3, L.domain.indicator f (boxScaleMap L r) := by
      rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
        (MeasurableEquiv.toLp 2 _).measurableEmbedding
        (fun r : Vec3 => L.domain.indicator f (boxScaleMap L r))]
    _ = _ := by
      rw [integral_comp_linearMap_vec3 (boxScaleMap L) (box_scale_det_ne L)
        (L.domain.indicator f), integral_indicator (box_domain_measurable L)]

private lemma box_pull_integral (L : BoxParams)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Vec3 → E) :
    (∫ t : UnitAddTorus (Fin 3), f (boxPull L t)) =
      L.vol⁻¹ • (∫ r in L.domain, f r) := by
  have hu : (∫ _t : UnitAddTorus (Fin 3), (1 : ℝ)) = 1 := by
    rw [UnitAddTorus.integral_preimage (fun _ => (1 : ℝ))
      (fun _ : Fin 3 => (0 : ℝ))]
    change (∫ _x in {x : Fin 3 → ℝ | ∀ i, x i ∈ Set.Ioc 0 (0 + 1)},
      (1 : ℝ)) = 1
    have he : {x : Fin 3 → ℝ | ∀ i, x i ∈ Set.Ioc 0 (0 + 1)} =
        Set.univ.pi (fun _ : Fin 3 => Set.Ioc (0 : ℝ) 1) := by
      ext x
      simp [Set.mem_pi]
    rw [he, setIntegral_const]
    change ((Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)))
      (Set.univ.pi (fun _ : Fin 3 => Set.Ioc (0 : ℝ) 1))).toReal • (1 : ℝ) = 1
    rw [Measure.pi_pi]
    simp [Real.volume_Ioc]
  have hv := box_pull_integral_det L (fun _ => (1 : ℝ))
  rw [hu, box_integral_const_real, mul_one, smul_eq_mul] at hv
  have hd : |LinearMap.det (boxScaleMap L)|⁻¹ = L.vol⁻¹ := by
    rw [← one_div L.vol]
    exact (eq_div_iff (box_vol_pos L).ne').mpr hv.symm
  rw [box_pull_integral_det, hd]

private lemma box_pull_integrable (L : BoxParams)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Vec3 → E} (hf : Integrable f (volume.restrict L.domain))
    (c : E) (hc : c ≠ 0) :
    Integrable (fun t : UnitAddTorus (Fin 3) => f (boxPull L t)) volume := by
  letI := box_finite L
  have haux (g : Vec3 → E) (hg : (∫ r in L.domain, g r) ≠ 0) :
      Integrable (fun t : UnitAddTorus (Fin 3) => g (boxPull L t)) volume := by
    by_contra h
    have he := box_pull_integral L g
    rw [integral_undef h] at he
    exact (smul_ne_zero (inv_ne_zero (box_vol_pos L).ne') hg) he.symm
  have hconst : (∫ _r in L.domain, c) ≠ 0 := by
    rw [setIntegral_const]
    change (volume L.domain).toReal • c ≠ 0
    rw [box_volume_real]
    exact smul_ne_zero (box_vol_pos L).ne' hc
  by_cases hz : (∫ r in L.domain, f r) = 0
  · have hgi := haux (fun r => f r + c) (by
      rw [integral_add hf (integrable_const _), hz, zero_add]
      exact hconst)
    have hci := haux (fun _ => c) hconst
    apply (hgi.sub hci).congr
    filter_upwards with t
    exact add_sub_cancel_right _ _
  · exact haux f hz

open AddCircle in
private lemma box_pull_wave (L : BoxParams) (n : Fin 3 → ℤ)
    (t : UnitAddTorus (Fin 3)) :
    UnitAddTorus.mFourier n t = boxWave L n (boxPull L t) := by
  have hi : inner ℝ (L.kVec n) (boxPull L t) =
      ∑ j : Fin 3, -(2 * Real.pi * (n j : ℝ) * boxRep t j) := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro j _
    have hs := boxSide_pos L j
    have hj : boxPull L t j = -boxSide L j * boxRep t j := rfl
    have hk : L.kVec n j = 2 * Real.pi * (n j : ℝ) / boxSide L j := by
      fin_cases j <;> rfl
    simp only [RCLike.inner_apply, conj_trivial, hj, hk]
    field_simp
    <;> ring
  calc
    _ = UnitAddTorus.mFourier n (fun i => (boxRep t i : UnitAddCircle)) :=
      congrArg (fun s => UnitAddTorus.mFourier n s) (box_rep_coe t).symm
    _ = _ := by
      unfold boxWave
      rw [hi, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
      simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
      apply Finset.prod_congr rfl
      intro j _
      rw [AddCircle.fourier_coe_apply]
      congr 1
      push_cast
      ring

private lemma unit_torus_parseval (g : UnitAddTorus (Fin 3) → ℂ)
    (hg : MemLp g 2 volume) :
    HasSum (fun n : Fin 3 → ℤ => ‖UnitAddTorus.mFourierCoeff g (-n)‖ ^ 2)
      (∫ t, ‖g t‖ ^ 2) := by
  let G := hg.toLp g
  have he : ⇑G =ᵐ[volume] g := hg.coeFn_toLp
  have hc (n : Fin 3 → ℤ) :
      UnitAddTorus.mFourierCoeff (⇑G) n = UnitAddTorus.mFourierCoeff g n := by
    unfold UnitAddTorus.mFourierCoeff
    apply integral_congr_ae
    filter_upwards [he] with t ht
    rw [ht]
  have hi : (∫ t, ‖G t‖ ^ 2) = ∫ t, ‖g t‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [he] with t ht
    rw [ht]
  have hs := UnitAddTorus.hasSum_sq_mFourierCoeff G
  simp_rw [hc, hi] at hs
  exact (Equiv.neg (Fin 3 → ℤ)).hasSum_iff.mpr hs

private lemma box_parseval (L : BoxParams) (f : Vec3 → ℂ)
    (hf : MemLp f 2 (volume.restrict L.domain)) :
    HasSum (fun n : Fin 3 → ℤ => ‖boxCoeff L f n‖ ^ 2 / L.vol)
      (∫ r in L.domain, ‖f r‖ ^ 2) := by
  letI := box_finite L
  let g : UnitAddTorus (Fin 3) → ℂ := fun t => f (boxPull L t)
  have hi : Integrable g volume :=
    box_pull_integrable L (hf.integrable (by norm_num)) (1 : ℂ) one_ne_zero
  have hg : MemLp g 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable]
    exact box_pull_integrable L
      ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
      (1 : ℝ) one_ne_zero
  have hc (n : Fin 3 → ℤ) :
      UnitAddTorus.mFourierCoeff g (-n) = L.vol⁻¹ • boxCoeff L f n := by
    unfold UnitAddTorus.mFourierCoeff
    rw [neg_neg]
    calc
      _ = ∫ t : UnitAddTorus (Fin 3), boxWave L n (boxPull L t) *
          f (boxPull L t) := by
        apply integral_congr_ae
        filter_upwards with t
        simp only [smul_eq_mul, g]
        exact congrArg (fun z : ℂ => z * f (boxPull L t)) (box_pull_wave L n t)
      _ = _ := box_pull_integral L (fun r => boxWave L n r * f r)
  have hnorm : (∫ t, ‖g t‖ ^ 2) =
      L.vol⁻¹ * (∫ r in L.domain, ‖f r‖ ^ 2) :=
    box_pull_integral L (fun r => ‖f r‖ ^ 2)
  have hs := unit_torus_parseval g hg
  rw [hnorm] at hs
  have h := hs.mul_left L.vol
  have hv := box_vol_pos L
  rw [← mul_assoc, mul_inv_cancel₀ hv.ne', one_mul] at h
  convert h using 1
  funext n
  rw [hc, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv)]
  field_simp
  <;> ring

end UnitTorusMeasure

private lemma box_density_memLp {L : BoxParams} (ψ : TorusState3D L) :
    MemLp (fun r => ((‖ψ.psi r‖ ^ 2 : ℝ) : ℂ)) 2 (volume.restrict L.domain) := by
  have hm := ψ.memLp_four.aestronglyMeasurable
  have hm' : AEStronglyMeasurable (fun r => ((‖ψ.psi r‖ ^ 2 : ℝ) : ℂ))
      (volume.restrict L.domain) := by
    apply Complex.continuous_ofReal.comp_aestronglyMeasurable
    simp only [pow_two]
    exact hm.norm.mul hm.norm
  have hi : Integrable (fun r => ‖ψ.psi r‖ ^ (4 : ℕ)) (volume.restrict L.domain) := by
    have h4 := (integrable_norm_rpow_iff hm
      (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num)).mpr ψ.memLp_four
    simpa using h4
  rw [memLp_two_iff_integrable_sq_norm hm']
  apply hi.congr
  filter_upwards with r
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, ← pow_mul]

private lemma box_wave_norm (L : BoxParams) (n : Fin 3 → ℤ) (r : Vec3) :
    ‖boxWave L n r‖ = 1 := by
  simp [boxWave, Complex.norm_exp]

private lemma box_wave_contDiff (L : BoxParams) (n : Fin 3 → ℤ) :
    ContDiff ℝ 1 (boxWave L n) := by
  have hi : ContDiff ℝ 1 (fun r : Vec3 => inner ℝ (L.kVec n) r) :=
    (innerSL ℝ (L.kVec n)).contDiff
  have hc : ContDiff ℝ 1 (fun r : Vec3 => ((inner ℝ (L.kVec n) r : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hi
  unfold boxWave
  fun_prop

private lemma box_kcoord (L : BoxParams) (n : Fin 3 → ℤ) (j : Fin 3) :
    L.kVec n j = 2 * Real.pi * (n j : ℝ) / boxSide L j := by
  fin_cases j <;> rfl

private lemma vec3_inner_single (k : Vec3) (j : Fin 3) :
    inner ℝ k (EuclideanSpace.single j 1 : Vec3) = k j := by
  simp [PiLp.inner_apply, Pi.single_apply]

private lemma box_wave_periodic (L : BoxParams) (n : Fin 3 → ℤ) (j : Fin 3)
    (r : Vec3) :
    boxWave L n (r + boxSide L j • EuclideanSpace.single j 1) = boxWave L n r := by
  have hs := boxSide_pos L j
  have he : boxSide L j * L.kVec n j = 2 * Real.pi * (n j : ℝ) := by
    rw [box_kcoord]
    field_simp
  have hexp :
      Complex.exp (-Complex.I * ((2 * Real.pi * (n j : ℝ) : ℝ) : ℂ)) = 1 := by
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨-(n j), ?_⟩
    push_cast
    ring
  unfold boxWave
  rw [inner_add_right, inner_smul_right, vec3_inner_single, he,
    Complex.ofReal_add, mul_add, Complex.exp_add, hexp, mul_one]

private lemma box_wave_fderiv (L : BoxParams) (n : Fin 3 → ℤ) (j : Fin 3) (r : Vec3) :
    fderiv ℝ (boxWave L n) r (EuclideanSpace.single j 1) =
      (-Complex.I * (L.kVec n j : ℂ)) * boxWave L n r := by
  let v : Vec3 := EuclideanSpace.single j 1
  have hi : HasDerivAt (fun t : ℝ => inner ℝ (L.kVec n) (r + t • v))
      (L.kVec n j) 0 := by
    have he (t : ℝ) :
        inner ℝ (L.kVec n) (r + t • v) =
          inner ℝ (L.kVec n) r + t * L.kVec n j := by
      rw [inner_add_right, inner_smul_right]
      simp [v, vec3_inner_single]
    simp_rw [he]
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const
      (L.kVec n j)).const_add (inner ℝ (L.kVec n) r)
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hi
  have he := (hc.const_mul (-Complex.I)).cexp
  have hd := line_hasDerivAt
    ((box_wave_contDiff L n).differentiable (by norm_num)) r v 0
  have h := hd.unique he
  simp only [zero_smul, add_zero] at h
  change fderiv ℝ (boxWave L n) r v = _
  rw [h]
  simp [boxWave, mul_comm]

private lemma box_grad_coeff {L : BoxParams} (ψ : TorusState3D L)
    (n : Fin 3 → ℤ) (j : Fin 3) :
    boxCoeff L (fun r => ψ.grad r j) n =
      (Complex.I * (L.kVec n j : ℂ)) * boxCoeff L ψ.psi n := by
  have hw := ψ.weakDeriv j (boxWave L n) (box_wave_contDiff L n)
    (box_wave_periodic L n 0) (box_wave_periodic L n 1) (box_wave_periodic L n 2)
  have he (r : Vec3) :
      ψ.psi r * fderiv ℝ (boxWave L n) r (EuclideanSpace.single j 1) =
        -(Complex.I * (L.kVec n j : ℂ)) * (boxWave L n r * ψ.psi r) := by
    rw [box_wave_fderiv]
    ring
  have he' (r : Vec3) :
      ψ.grad r j * boxWave L n r = boxWave L n r * ψ.grad r j := mul_comm _ _
  simp_rw [he, he'] at hw
  rw [integral_const_mul, neg_mul] at hw
  exact (neg_injective hw).symm

private lemma box_wave_mul_integrable {L : BoxParams} {f : Vec3 → ℂ}
    (hf : MemLp f 2 (volume.restrict L.domain)) (n : Fin 3 → ℤ) :
    Integrable (fun r => boxWave L n r * f r) (volume.restrict L.domain) := by
  letI := box_finite L
  have hi := hf.integrable (by norm_num)
  apply hi.norm.mono' ((box_wave_contDiff L n).continuous.aestronglyMeasurable.mul
    hf.aestronglyMeasurable)
  filter_upwards with r
  simp [box_wave_norm]

private lemma box_nonzero_coord (L : BoxParams) {n : Fin 3 → ℤ} (hn : n ≠ 0) :
    ∃ j : Fin 3, L.kVec n j ≠ 0 := by
  obtain ⟨j, hj⟩ : ∃ j, n j ≠ 0 := by
    by_contra h
    apply hn
    funext j
    by_contra hj
    exact h ⟨j, hj⟩
  refine ⟨j, ?_⟩
  rw [box_kcoord]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
    (by exact_mod_cast hj)) (boxSide_pos L j).ne'

private lemma box_const_coeff (L : BoxParams) (c : ℂ)
    {n : Fin 3 → ℤ} (hn : n ≠ 0) :
    boxCoeff L (fun _ => c) n = 0 := by
  obtain ⟨j, hj⟩ := box_nonzero_coord L hn
  have hg := box_grad_coeff (boxConstant L c) n j
  change boxCoeff L (fun _ => 0) n =
    Complex.I * (L.kVec n j : ℂ) * boxCoeff L (fun _ => c) n at hg
  have hz : boxCoeff L (fun _ => 0) n = 0 := by simp [boxCoeff]
  rw [hz] at hg
  have hne : Complex.I * (L.kVec n j : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hj)
  exact (mul_eq_zero.mp hg.symm).resolve_left hne

private noncomputable def boxMean (L : BoxParams) (f : Vec3 → ℂ) : ℂ :=
  (∫ r in L.domain, f r) / (L.vol : ℂ)

private lemma box_centered_coeff (L : BoxParams) (f : Vec3 → ℂ)
    (hf : MemLp f 2 (volume.restrict L.domain)) (n : Fin 3 → ℤ) :
    boxCoeff L (fun r => f r - boxMean L f) n =
      if n = 0 then 0 else boxCoeff L f n := by
  letI := box_finite L
  have hc : MemLp (fun _ : Vec3 => boxMean L f) 2 (volume.restrict L.domain) :=
    memLp_const _
  have hsub :
      boxCoeff L (fun r => f r - boxMean L f) n =
        boxCoeff L f n - boxCoeff L (fun _ => boxMean L f) n := by
    unfold boxCoeff
    simp_rw [mul_sub]
    rw [integral_sub (box_wave_mul_integrable hf n) (box_wave_mul_integrable hc n)]
  rw [hsub]
  by_cases hn : n = 0
  · subst n
    rw [if_pos rfl, box_coeff_zero, box_coeff_zero, box_integral_const]
    unfold boxMean
    have hv : (L.vol : ℂ) ≠ 0 := by exact_mod_cast (box_vol_pos L).ne'
    field_simp
    <;> ring
  · rw [if_neg hn, box_const_coeff L _ hn, sub_zero]

private lemma box_centered_parseval (L : BoxParams) (f : Vec3 → ℂ)
    (hf : MemLp f 2 (volume.restrict L.domain)) :
    HasSum (fun n : Fin 3 → ℤ => if n = 0 then 0 else ‖boxCoeff L f n‖ ^ 2 / L.vol)
      (∫ r in L.domain, ‖f r - boxMean L f‖ ^ 2) := by
  letI := box_finite L
  have hc : MemLp (fun _ : Vec3 => boxMean L f) 2 (volume.restrict L.domain) :=
    memLp_const _
  have hs := box_parseval L (fun r => f r - boxMean L f) (hf.sub hc)
  convert hs using 1
  funext n
  rw [box_centered_coeff L f hf n]
  by_cases hn : n = 0 <;> simp [hn]

private lemma box_density_parseval {L : BoxParams} (ψ : TorusState3D L) :
    HasSum (fun n : Fin 3 → ℤ => ‖torusRhoHat L ψ.psi n‖ ^ 2 / L.vol)
      (∫ r in L.domain, (‖ψ.psi r‖ ^ 2) ^ 2) := by
  have hs := box_parseval L _ (box_density_memLp ψ)
  simpa only [boxCoeff, boxWave, torusRhoHat, Complex.norm_real,
    Real.norm_eq_abs, sq_abs] using hs

private lemma box_density_centered_parseval {L : BoxParams} (ψ : TorusState3D L) :
    HasSum (fun n : Fin 3 → ℤ => if n = 0 then 0 else ‖torusRhoHat L ψ.psi n‖ ^ 2 / L.vol)
      (∫ r in L.domain, (‖ψ.psi r‖ ^ 2 - torusMass ψ / L.vol) ^ 2) := by
  let f : Vec3 → ℂ := fun r => ((‖ψ.psi r‖ ^ 2 : ℝ) : ℂ)
  have hf : MemLp f 2 (volume.restrict L.domain) := box_density_memLp ψ
  have hm : boxMean L f = ((torusMass ψ / L.vol : ℝ) : ℂ) := by
    unfold boxMean f torusMass
    rw [integral_complex_ofReal, Complex.ofReal_div]
  have he (r : Vec3) :
      ‖f r - boxMean L f‖ ^ 2 = (‖ψ.psi r‖ ^ 2 - torusMass ψ / L.vol) ^ 2 := by
    rw [hm]
    unfold f
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hs := box_centered_parseval L f hf
  simp_rw [he] at hs
  exact hs

private noncomputable def boxGradIntegral {L : BoxParams} (ψ : TorusState3D L) : ℝ :=
  (∫ r in L.domain, ‖ψ.grad r 0‖ ^ 2) +
  (∫ r in L.domain, ‖ψ.grad r 1‖ ^ 2) +
  (∫ r in L.domain, ‖ψ.grad r 2‖ ^ 2)

private lemma box_gradient_parseval {L : BoxParams} (ψ : TorusState3D L) :
    HasSum (fun n : Fin 3 → ℤ =>
      rSq (L.kVec n) * (‖boxCoeff L ψ.psi n‖ ^ 2 / L.vol)) (boxGradIntegral ψ) := by
  have hs (j : Fin 3) := box_parseval L _ (ψ.memLp_grad j)
  have h := ((hs 0).add (hs 1)).add (hs 2)
  unfold boxGradIntegral
  convert h using 1
  funext n
  simp only [Pi.add_apply, box_grad_coeff, norm_mul, Complex.norm_I,
    one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, rSq]
  ring

private lemma box_kmin_pos (L : BoxParams) : 0 < L.kMin := by
  unfold BoxParams.kMin
  have hx := L.hLx
  have hy := L.hLy
  have hz := L.hLz
  positivity

private lemma box_side_le_max (L : BoxParams) (j : Fin 3) :
    boxSide L j ≤ max L.Lx (max L.Ly L.Lz) := by
  fin_cases j
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

private lemma box_kmin_bound (L : BoxParams) {n : Fin 3 → ℤ} (hn : n ≠ 0) :
    L.kMin ^ 2 ≤ rSq (L.kVec n) := by
  obtain ⟨j, hj⟩ : ∃ j, n j ≠ 0 := by
    by_contra h
    apply hn
    funext j
    by_contra hj
    exact h ⟨j, hj⟩
  have habs : (1 : ℝ) ≤ |(n j : ℝ)| := by
    have hpos : (0 : ℤ) < |n j| := abs_pos.mpr hj
    have h1 : (1 : ℤ) ≤ |n j| := by omega
    exact_mod_cast h1
  have hcoord : L.kMin ≤ |L.kVec n j| := by
    rw [box_kcoord, abs_div, abs_mul, abs_of_pos (boxSide_pos L j),
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    unfold BoxParams.kMin
    calc
      _ ≤ 2 * Real.pi / boxSide L j :=
        div_le_div_of_nonneg_left (by positivity) (boxSide_pos L j) (box_side_le_max L j)
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (boxSide_pos L j).le
        simpa using mul_le_mul_of_nonneg_left habs
          (by positivity : 0 ≤ 2 * Real.pi)
  have hsq := pow_le_pow_left₀ (box_kmin_pos L).le hcoord 2
  rw [sq_abs] at hsq
  refine hsq.trans ?_
  unfold rSq
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj' with rfl | rfl | rfl <;>
    nlinarith [sq_nonneg (L.kVec n 0), sq_nonneg (L.kVec n 1),
      sq_nonneg (L.kVec n 2)]

private lemma box_poincare {L : BoxParams} (ψ : TorusState3D L) :
    L.kMin ^ 2 * (∫ r in L.domain, ‖ψ.psi r - boxMean L ψ.psi‖ ^ 2) ≤
      boxGradIntegral ψ := by
  have hs := (box_centered_parseval L ψ.psi ψ.memLp_psi).mul_left (L.kMin ^ 2)
  have hg := box_gradient_parseval ψ
  apply hasSum_le _ hs hg
  intro n
  have hv := box_vol_pos L
  by_cases hn : n = 0
  · simp [hn, box_kvec_zero, rSq]
  · simp only [if_neg hn]
    exact mul_le_mul_of_nonneg_right (box_kmin_bound L hn) (by positivity)

private lemma box_kinetic_zero_iff {L : BoxParams} (P : PhysicalParams)
    (ψ : TorusState3D L) :
    torusKinetic P ψ = 0 ↔
      ∃ c : ℂ, ∀ᵐ r ∂(volume.restrict L.domain), ψ.psi r = c := by
  letI := box_finite L
  have hp : 0 < P.hbar ^ 2 / (2 * P.mass) := by
    have hh := P.hhbar
    have hm := P.hmass
    positivity
  change P.hbar ^ 2 / (2 * P.mass) * boxGradIntegral ψ = 0 ↔ _
  constructor
  · intro h
    have hg : boxGradIntegral ψ = 0 := (mul_eq_zero.mp h).resolve_left hp.ne'
    have hle := box_poincare ψ
    rw [hg] at hle
    have hk : 0 < L.kMin ^ 2 := pow_pos (box_kmin_pos L) _
    have hnonneg : 0 ≤ ∫ r in L.domain, ‖ψ.psi r - boxMean L ψ.psi‖ ^ 2 :=
      integral_nonneg (fun _ => sq_nonneg _)
    have hz : (∫ r in L.domain, ‖ψ.psi r - boxMean L ψ.psi‖ ^ 2) = 0 := by
      apply le_antisymm _ hnonneg
      by_contra h'
      exact (not_lt_of_ge hle) (mul_pos hk (lt_of_not_ge h'))
    have hc : MemLp (fun _ : Vec3 => boxMean L ψ.psi) 2
        (volume.restrict L.domain) := memLp_const _
    have hsub : MemLp (fun r => ψ.psi r - boxMean L ψ.psi) 2
        (volume.restrict L.domain) := ψ.memLp_psi.sub hc
    have hi := (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp hz
    refine ⟨boxMean L ψ.psi, ?_⟩
    filter_upwards [hae] with r hr
    simpa [sub_eq_zero] using hr
  · rintro ⟨c, hc⟩
    have he (n : Fin 3 → ℤ) : boxCoeff L ψ.psi n = boxCoeff L (fun _ => c) n := by
      unfold boxCoeff
      apply integral_congr_ae
      filter_upwards [hc] with r hr
      rw [hr]
    have hz (n : Fin 3 → ℤ) :
        rSq (L.kVec n) * (‖boxCoeff L ψ.psi n‖ ^ 2 / L.vol) = 0 := by
      by_cases hn : n = 0
      · simp [hn, box_kvec_zero, rSq]
      · rw [he, box_const_coeff L c hn]
        simp
    have hs := box_gradient_parseval ψ
    simp_rw [hz] at hs
    have hg : boxGradIntegral ψ = 0 := hs.unique hasSum_zero
    rw [hg, mul_zero]

private lemma box_real_poincare {L : BoxParams} (P : PhysicalParams)
    (ψ : TorusState3D L) (hreal : ∀ r : Vec3, (ψ.psi r).im = 0 ∧ 0 ≤ (ψ.psi r).re) :
    let uBar := L.vol⁻¹ * (∫ r in L.domain, ‖ψ.psi r‖)
    (∫ r in L.domain, (‖ψ.psi r‖ - uBar) ^ 2) ≤
      (2 * P.mass / (P.hbar ^ 2 * L.kMin ^ 2)) * torusKinetic P ψ := by
  let uBar := L.vol⁻¹ * (∫ r in L.domain, ‖ψ.psi r‖)
  have hr (r : Vec3) : ψ.psi r = (‖ψ.psi r‖ : ℂ) := by
    have h : ψ.psi r = ((ψ.psi r).re : ℂ) := by
      apply Complex.ext
      · simp
      · simp [(hreal r).1]
    have hn : ‖ψ.psi r‖ = (ψ.psi r).re := by
      calc
        _ = ‖((ψ.psi r).re : ℂ)‖ := congrArg norm h
        _ = _ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hreal r).2]
    rw [hn]
    exact h
  have hm : boxMean L ψ.psi = (uBar : ℂ) := by
    have he : (∫ r in L.domain, ψ.psi r) =
        ((∫ r in L.domain, ‖ψ.psi r‖ : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (Eventually.of_forall hr)
    unfold boxMean uBar
    rw [he, Complex.ofReal_mul, Complex.ofReal_inv]
    ring
  have he (r : Vec3) :
      ‖ψ.psi r - boxMean L ψ.psi‖ ^ 2 = (‖ψ.psi r‖ - uBar) ^ 2 := by
    rw [hm]
    calc
      _ = ‖(‖ψ.psi r‖ : ℂ) - (uBar : ℂ)‖ ^ 2 := by
        exact congrArg (fun z : ℂ => ‖z - (uBar : ℂ)‖ ^ 2) (hr r)
      _ = _ := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h := box_poincare ψ
  simp_rw [he] at h
  change (∫ r in L.domain, (‖ψ.psi r‖ - uBar) ^ 2) ≤ _
  calc
    _ ≤ boxGradIntegral ψ / L.kMin ^ 2 := by
      apply (le_div_iff₀ (pow_pos (box_kmin_pos L) 2)).mpr
      rw [mul_comm]
      exact h
    _ = _ := by
      change boxGradIntegral ψ / L.kMin ^ 2 =
        2 * P.mass / (P.hbar ^ 2 * L.kMin ^ 2) *
          (P.hbar ^ 2 / (2 * P.mass) * boxGradIntegral ψ)
      have hh := P.hhbar
      have hm' := P.hmass
      have hk := box_kmin_pos L
      field_simp
      <;> ring

/-- Exact 3D Parseval identity on `𝕋³_L`, zero-mode identity, constant-phase rigidity, and
3D Poincaré inequality for real nonnegative periodic states. -/
theorem torus_parseval_and_rigidity {L : BoxParams} (P : PhysicalParams) (ψ : TorusState3D L) :
    torusRhoHat L ψ.psi 0 = (torusMass ψ : ℂ) ∧
    HasSum (fun n : Fin 3 → ℤ => ‖torusRhoHat L ψ.psi n‖ ^ 2 / L.vol)
      (∫ r in L.domain, (‖ψ.psi r‖ ^ 2) ^ 2) ∧
    HasSum (fun n : Fin 3 → ℤ => if n = 0 then 0 else ‖torusRhoHat L ψ.psi n‖ ^ 2 / L.vol)
      (∫ r in L.domain, (‖ψ.psi r‖ ^ 2 - torusMass ψ / L.vol) ^ 2) ∧
    (torusKinetic P ψ = 0 ↔
      ∃ c : ℂ, ∀ᵐ r ∂(volume.restrict L.domain), ψ.psi r = c) ∧
    ((∀ r : Vec3, (ψ.psi r).im = 0 ∧ 0 ≤ (ψ.psi r).re) →
      let uBar := L.vol⁻¹ * (∫ r in L.domain, ‖ψ.psi r‖)
      (∫ r in L.domain, (‖ψ.psi r‖ - uBar) ^ 2) ≤
        (2 * P.mass / (P.hbar ^ 2 * L.kMin ^ 2)) * torusKinetic P ψ) := by
  exact ⟨box_density_zero ψ, box_density_parseval ψ,
    box_density_centered_parseval ψ, box_kinetic_zero_iff P ψ,
    box_real_poincare P ψ⟩

/-- Concrete uniform constant state `ψ ≡ √ρ̄` on `𝕋³_L`. -/
theorem torus_uniform_exists (L : BoxParams) {rhoBar : ℝ} (hρ : 0 ≤ rhoBar) :
    ∃ ψ : TorusState3D L,
      (∀ r : Vec3, ψ.psi r = ((Real.sqrt rhoBar : ℝ) : ℂ)) ∧
      (∀ r : Vec3, ∀ j : Fin 3, ψ.grad r j = 0) ∧
      torusMass ψ = rhoBar * L.vol := by
  refine ⟨boxConstant L (Real.sqrt rhoBar : ℂ), fun _ => rfl, fun _ _ => rfl, ?_⟩
  change (∫ _r in L.domain, ‖(Real.sqrt rhoBar : ℂ)‖ ^ 2) = rhoBar * L.vol
  rw [box_integral_const_real, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt hρ, mul_comm]

end DipolarFluid
