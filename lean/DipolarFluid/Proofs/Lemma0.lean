-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DipolarFluid.Proofs.FourierCore
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FinCases

open scoped Classical
open Filter Topology Asymptotics MeasureTheory

@[expose] public section

namespace DipolarFluid

/-! ## Proofs of Lemma 0(a) and Lemma 0(b) -/

set_option maxHeartbeats 800000

private lemma measurable_kHatZSq : Measurable kHatZSq := by
  have hr : Measurable rSq := by
    unfold rSq
    fun_prop
  unfold kHatZSq
  exact Measurable.ite (measurableSet_eq_fun hr measurable_const)
    measurable_const (by fun_prop)

private lemma direction_mem (k : Vec3) :
    kHatZSq k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨kHatZSq_nonneg k, kHatZSq_le_one k⟩

private lemma ratio_mem (t : ℝ) :
    t ^ 2 / (1 + t ^ 2) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · positivity
  · exact (div_le_iff₀ (by positivity : 0 < 1 + t ^ 2)).2 (by linarith)

private lemma half_nat_power {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ ((n : ℝ) / 2) = (Real.sqrt x) ^ n := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  ring

private noncomputable def coneError (t : ℝ) : ℝ :=
  Real.arctan (t / Real.sqrt (1 - t ^ 2)) -
    t * Real.sqrt (1 - t ^ 2) - (2 / 3) * t ^ 3 - (1 / 5) * t ^ 5

private lemma coneError_zero : coneError 0 = 0 := by
  simp [coneError]

private lemma coneError_deriv {x : ℝ} (hx : x ^ 2 < 1) :
    HasDerivAt coneError
      (x ^ 2 * ((1 - Real.sqrt (1 - x ^ 2)) ^ 2 *
        (Real.sqrt (1 - x ^ 2) + 2) / Real.sqrt (1 - x ^ 2))) x := by
  let s := Real.sqrt (1 - x ^ 2)
  have hp : 0 < 1 - x ^ 2 := sub_pos.mpr hx
  have hs : 0 < s := Real.sqrt_pos.2 hp
  have hs2 : s ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hp.le
  have hi := hasDerivAt_id' x
  have hd : HasDerivAt (fun y : ℝ => Real.sqrt (1 - y ^ 2)) (-x / s) x := by
    convert (((hasDerivAt_const x (1 : ℝ)).sub (hi.pow 2)).sqrt hp.ne') using 1
    dsimp [s]
    ring
  have ha : HasDerivAt
      (fun y : ℝ => Real.arctan (y / Real.sqrt (1 - y ^ 2))) (1 / s) x := by
    let q : ℝ → ℝ := fun y => y / Real.sqrt (1 - y ^ 2)
    have hq : HasDerivAt q (1 / s ^ 3) x := by
      convert hi.div hd hs.ne' using 1 <;> try rfl
      change 1 / s ^ 3 = (1 * s - x * (-x / s)) / s ^ 2
      field_simp <;> nlinarith
    have ht := (Real.hasDerivAt_arctan (q x)).comp x hq
    have he : 1 + (q x) ^ 2 = 1 / s ^ 2 := by
      change 1 + (x / s) ^ 2 = 1 / s ^ 2
      field_simp <;> nlinarith
    convert ht using 1 <;> try rfl
    rw [he]
    field_simp <;> ring
  have he : (1 - s) ^ 2 * (s + 2) / s = 2 / s - 2 - x ^ 2 := by
    have hxx : x ^ 2 = 1 - s ^ 2 := by linarith
    rw [hxx]
    field_simp
    ring
  have h := ((ha.sub (hi.mul hd)).sub
    ((hi.pow 3).const_mul (2 / 3 : ℝ))).sub ((hi.pow 5).const_mul (1 / 5 : ℝ))
  unfold coneError
  convert h using 1 <;> try rfl
  change x ^ 2 * ((1 - s) ^ 2 * (s + 2) / s) =
    1 / s - (1 * s + x * (-x / s)) -
      (2 / 3) * (↑(3 : ℕ) * x ^ (3 - 1) * 1) -
      (1 / 5) * (↑(5 : ℕ) * x ^ (5 - 1) * 1)
  rw [he]
  norm_num
  field_simp
  nlinarith

private lemma coneError_bound {t : ℝ} (ht : 0 < t) (ht' : t ^ 2 < 1 / 2) :
    |coneError t| ≤ 6 * t ^ 7 := by
  have hsq : ∀ x ∈ Set.Icc (0 : ℝ) t, x ^ 2 < 1 := by
    intro x hx
    have hxt : x ^ 2 ≤ t ^ 2 := by
      exact pow_le_pow_left₀ hx.1 hx.2 2
    linarith
  have hc : ContinuousOn coneError (Set.Icc (0 : ℝ) t) := by
    intro x hx
    exact (coneError_deriv (hsq x hx)).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ coneError (Set.Ioo (0 : ℝ) t) := by
    intro x hx
    exact (coneError_deriv (hsq x ⟨hx.1.le, hx.2.le⟩)).differentiableAt.differentiableWithinAt
  obtain ⟨x, hx, he⟩ := exists_deriv_eq_slope coneError ht hc hd
  have hxt : x ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hx.1.le hx.2.le 2
  have hxx : x ^ 2 < 1 := by linarith
  let s := Real.sqrt (1 - x ^ 2)
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hs2 : s ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by linarith)
  have hs1 : s ≤ 1 := by nlinarith [sq_nonneg x]
  have hs0 : 1 / 2 ≤ s := by nlinarith
  have hs3 : 1 - s ≤ t ^ 2 := by
    nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hs1)]
  have hs4 : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  have hx' : 0 ≤ x := hx.1.le
  have hb :
      x ^ 2 * ((1 - s) ^ 2 * (s + 2) / s) ≤ 6 * t ^ 6 := by
    calc
      _ ≤ t ^ 2 * ((t ^ 2) ^ 2 * 3 / (1 / 2)) := by
        gcongr
        linarith
      _ = 6 * t ^ 6 := by ring
  have hd' : deriv coneError x = x ^ 2 * ((1 - s) ^ 2 * (s + 2) / s) :=
    (coneError_deriv hxx).deriv
  simp only [slope_def_field, coneError_zero, sub_zero, hd'] at he
  have he' : x ^ 2 * ((1 - s) ^ 2 * (s + 2) / s) * t = coneError t :=
    (eq_div_iff ht.ne').mp he
  rw [← he', abs_of_nonneg (by positivity)]
  calc
    _ ≤ 6 * t ^ 6 * t := mul_le_mul_of_nonneg_right hb ht.le
    _ = 6 * t ^ 7 := by ring

private lemma coneWeightEta_asymptotic :
    (fun η : ℝ => coneWeightEta η - (2 / (3 * Real.pi)) * η ^ ((3 : ℝ) / 2) -
      (1 / (5 * Real.pi)) * η ^ ((5 : ℝ) / 2)) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
      (fun η : ℝ => η ^ ((7 : ℝ) / 2)) := by
  refine IsBigO.of_bound (6 / Real.pi) ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with η hη hη'
  change 0 < η at hη
  change η < 1 / 2 at hη'
  have ht : 0 < Real.sqrt η := Real.sqrt_pos.2 hη
  have ht2 : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη.le
  have hb := coneError_bound ht (by rw [ht2]; exact hη')
  have h3 : η ^ ((3 : ℝ) / 2) = Real.sqrt η ^ 3 := by
    simpa using half_nat_power hη.le 3
  have h5 : η ^ ((5 : ℝ) / 2) = Real.sqrt η ^ 5 := by
    simpa using half_nat_power hη.le 5
  have h7 : η ^ ((7 : ℝ) / 2) = Real.sqrt η ^ 7 := by
    simpa using half_nat_power hη.le 7
  have he :
      coneWeightEta η - (2 / (3 * Real.pi)) * η ^ ((3 : ℝ) / 2) -
        (1 / (5 * Real.pi)) * η ^ ((5 : ℝ) / 2) =
      (1 / Real.pi) * coneError (Real.sqrt η) := by
    rw [h3, h5]
    unfold coneWeightEta coneError
    rw [ht2, Real.sqrt_div hη.le, Real.sqrt_mul hη.le]
    ring
  change ‖coneWeightEta η - (2 / (3 * Real.pi)) * η ^ ((3 : ℝ) / 2) -
      (1 / (5 * Real.pi)) * η ^ ((5 : ℝ) / 2)‖ ≤
    6 / Real.pi * ‖η ^ ((7 : ℝ) / 2)‖
  rw [he, h7, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_pos (show 0 < 1 / Real.pi by positivity),
    abs_of_nonneg (show 0 ≤ Real.sqrt η ^ 7 by positivity)]
  calc
    _ ≤ (1 / Real.pi) * (6 * Real.sqrt η ^ 7) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

private noncomputable def joinCoordinates (p : Vec2 × ℝ) : Vec3 :=
  WithLp.toLp 2 ![p.1 0, p.1 1, p.2]

private lemma joinCoordinates_preserving :
    MeasurePreserving joinCoordinates (volume.prod volume) volume := by
  let e : WithLp 2 (Vec2 × ℝ) ≃ₗᵢ[ℝ] Vec3 :=
    { toFun := fun p => joinCoordinates p.ofLp
      invFun := fun r => WithLp.toLp 2 (WithLp.toLp 2 ![r 0, r 1], r 2)
      left_inv := by
        intro p
        have he :
            ((WithLp.toLp 2 ![p.ofLp.1 0, p.ofLp.1 1] : Vec2), p.ofLp.2) =
              p.ofLp := by
          apply Prod.ext
          · ext i
            fin_cases i <;> rfl
          · rfl
        exact congrArg (WithLp.toLp 2) he
      right_inv := by
        intro r
        ext i
        fin_cases i <;> rfl
      map_add' := by
        intro p q
        ext i
        fin_cases i <;> rfl
      map_smul' := by
        intro c p
        ext i
        fin_cases i <;> rfl
      norm_map' := by
        intro p
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        change ‖joinCoordinates p.ofLp‖ ^ 2 = ‖p‖ ^ 2
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_two,
          WithLp.prod_norm_sq_eq_of_L2]
        change ‖p.ofLp.1 0‖ ^ 2 + (‖p.ofLp.1 1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2) =
          ‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, add_assoc] }
  have hp : MeasurePreserving (@WithLp.toLp 2 (Vec2 × ℝ))
      (volume.prod volume) volume := by
    apply WithLp.volume_preserving_toLp
  have he : MeasurePreserving e volume volume := e.measurePreserving
  exact he.comp hp

private lemma joinCoordinates_direction (x : Vec2) (hx : x ≠ 0) (z : ℝ) :
    kHatZSq (joinCoordinates (x, z)) =
      (z / ‖x‖) ^ 2 / (1 + (z / ‖x‖) ^ 2) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have he : rSq (joinCoordinates (x, z)) = ‖x‖ ^ 2 + z ^ 2 := by
    change (x 0) ^ 2 + (x 1) ^ 2 + z ^ 2 = ‖x‖ ^ 2 + z ^ 2
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs]
  unfold kHatZSq
  rw [he, if_neg (by positivity)]
  change z ^ 2 / (‖x‖ ^ 2 + z ^ 2) = _
  field_simp

private lemma normalized_dilation (v : ℝ → ℝ)
    (hv : Integrable v volume) (hv0 : ∀ t, 0 ≤ v t)
    {a : ℝ} (ha : 0 < a) :
    Integrable (fun z : ℝ => v (z / a) / a) volume ∧
    (∫ z : ℝ, v (z / a) / a) = ∫ t : ℝ, v t := by
  have he (f : ℝ → ℝ) :
      (∫ z : ℝ, f (z / a)) = a * ∫ t : ℝ, f t := by
    simpa only [div_eq_mul_inv, mul_comm, inv_inv, abs_of_pos ha,
      smul_eq_mul] using Measure.integral_comp_mul_left f a⁻¹
  let g : ℝ → ℝ := fun t => Real.exp (-(t ^ 2 / (1 : ℝ) ^ 2))
  have hg : 0 < ∫ t : ℝ, g t := by
    dsimp [g]
    rw [integral_exp_neg_div_sq one_pos]
    positivity
  have hgi : Integrable g volume := by
    by_contra h
    exact hg.ne' (integral_undef h)
  have hpos (f : ℝ → ℝ) (hf : 0 < ∫ t : ℝ, f t) :
      Integrable (fun z : ℝ => f (z / a)) volume := by
    by_contra h
    have hp : 0 < ∫ z : ℝ, f (z / a) := by
      rw [he]
      exact mul_pos ha hf
    exact hp.ne' (integral_undef h)
  have hvg : 0 < ∫ t : ℝ, v t + g t := by
    rw [integral_add hv hgi]
    exact add_pos_of_nonneg_of_pos (integral_nonneg hv0) hg
  have hi : Integrable (fun z : ℝ => v (z / a)) volume := by
    have h := (hpos (fun t => v t + g t) hvg).sub (hpos g hg)
    refine h.congr ?_
    filter_upwards with z
    exact add_sub_cancel_right (v (z / a)) (g (z / a))
  constructor
  · exact hi.div_const a
  · simp only [div_eq_mul_inv, integral_mul_const]
    have h := he v
    simp only [div_eq_mul_inv] at h
    rw [h]
    field_simp

private noncomputable def rootSpectrum (G : Vec2 → ℝ) (ξ : Vec2) : ℝ :=
  Real.sqrt (2 * Real.pi * ‖ξ‖) * G ξ

private noncomputable def spectralCorrelation (A B : Vec2 → ℝ) (x : Vec2) : ℝ :=
  ∫ ξ : Vec2, A ξ * B (ξ - (2 * Real.pi)⁻¹ • x)

private def CorrelationBound (A B : Vec2 → ℝ) (C : ℝ) : Prop :=
  (∀ x : Vec2, Integrable
    (fun ξ : Vec2 => A ξ * B (ξ - (2 * Real.pi)⁻¹ • x)) volume) ∧
  Measurable (spectralCorrelation A B) ∧
  Integrable (fun x : Vec2 => spectralCorrelation A B x ^ 2) volume ∧
  (∫ x : Vec2, spectralCorrelation A B x ^ 2) ≤ C

private abbrev ConeEuclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma square_pair {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A B : X → ℝ} (ha : Measurable A) (hb : Measurable B)
    (hi : Integrable (fun x => A x ^ 2) μ)
    (hj : Integrable (fun x => B x ^ 2) μ) :
    Integrable (fun x => A x * B x) μ ∧
    (∫ x, A x * B x ∂μ) ≤
      Real.sqrt ((∫ x, A x ^ 2 ∂μ) * (∫ x, B x ^ 2 ∂μ)) := by
  constructor
  · refine (hi.add hj).mono' (ha.mul hb).aestronglyMeasurable ?_
    filter_upwards with x
    change ‖A x * B x‖ ≤ A x ^ 2 + B x ^ 2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (A x + B x), sq_nonneg (A x - B x)]
  · have hA : MemLp A 2 μ := by
      apply (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).2
      simpa only [Real.norm_eq_abs, sq_abs] using hi
    have hB : MemLp B 2 μ := by
      apply (memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).2
      simpa only [Real.norm_eq_abs, sq_abs] using hj
    let f := hA.toLp A
    let g := hB.toLp B
    have hf : (f : X → ℝ) =ᵐ[μ] A := hA.coeFn_toLp
    have hg : (g : X → ℝ) =ᵐ[μ] B := hB.coeFn_toLp
    have he (u v : Lp (α := X) ℝ 2 μ) (a b : X → ℝ)
        (hu : (u : X → ℝ) =ᵐ[μ] a) (hv : (v : X → ℝ) =ᵐ[μ] b) :
        (∫ x, a x * b x ∂μ) = inner ℝ u v := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hu, hv] with x hx hy
      rw [hx, hy, Real.inner_apply, mul_comm]
    have hf2 : (∫ x, A x ^ 2 ∂μ) = ‖f‖ ^ 2 := by
      simp only [pow_two]
      rw [he f f A A hf hf, real_inner_self_eq_norm_sq, pow_two]
    have hg2 : (∫ x, B x ^ 2 ∂μ) = ‖g‖ ^ 2 := by
      simp only [pow_two]
      rw [he g g B B hg hg, real_inner_self_eq_norm_sq, pow_two]
    rw [hf2, hg2, ← mul_pow, Real.sqrt_sq (by positivity), he f g A B hf hg]
    exact (le_abs_self _).trans (by
      rw [← Real.norm_eq_abs]
      exact norm_inner_le_norm _ _)

private lemma cone_shift_preserving {n : ℕ} (a : ConeEuclidean n) :
    MeasurePreserving (fun x : ConeEuclidean n => x - a) volume volume := by
  simpa only [sub_eq_add_neg] using
    measurePreserving_add_right (volume : Measure (ConeEuclidean n)) (-a)

private lemma cone_shift_integrable {n : ℕ} {F : ConeEuclidean n → ℝ}
    (hF : Integrable F volume) (a : ConeEuclidean n) :
    Integrable (fun x => F (x - a)) volume := by
  have h := cone_shift_preserving a
  have hi : Integrable F (Measure.map (fun x => x - a) volume) := by
    rw [h.map_eq]
    exact hF
  exact (integrable_map_measure hi.aestronglyMeasurable
    h.measurable.aemeasurable).1 hi

private lemma cone_shift_ae {n : ℕ} {p : ConeEuclidean n → Prop}
    (hp : ∀ᵐ x ∂volume, p x) (a : ConeEuclidean n) :
    ∀ᵐ x ∂volume, p (x - a) := by
  have h := cone_shift_preserving a
  apply ae_of_ae_map h.measurable.aemeasurable
  rw [h.map_eq]
  exact hp

private lemma cone_parameter_measurable {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
    {F : X × Y → ℝ} (hF : Measurable F) :
    Measurable (fun x => ∫ y, F (x, y) ∂ν) := by
  first
  | exact hF.stronglyMeasurable.integral_prod_right'.measurable
  | exact hF.stronglyMeasurable.integral_prod_right.measurable
  | exact hF.integral_prod_right'
  | exact hF.integral_prod_right

private lemma cone_l2_integrable {n : ℕ}
    (f : Lp (α := ConeEuclidean n) ℂ 2 volume) :
    Integrable (fun r => ‖(f : ConeEuclidean n → ℂ) r‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm
    (Lp.stronglyMeasurable f).aestronglyMeasurable).1 (Lp.memLp f)

private lemma cone_l2_plancherel {n : ℕ}
    (f : Lp (α := ConeEuclidean n) ℂ 2 volume) :
    (∫ ξ : ConeEuclidean n,
      ‖(FourierTransform.fourier f : ConeEuclidean n → ℂ) ξ‖ ^ 2) =
    ∫ r : ConeEuclidean n, ‖(f : ConeEuclidean n → ℂ) r‖ ^ 2 := by
  have h := Lp.inner_fourier_eq f f
  have hs (z : ℂ) : inner ℂ z z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    first
    | rfl
    | exact (Complex.ofReal_pow ‖z‖ 2).symm
  rw [L2.inner_def, L2.inner_def] at h
  simp only [hs, integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

open scoped ContDiff

private noncomputable def conePhase {n : ℕ} (k r : ConeEuclidean n) : ℂ :=
  Complex.exp (-Complex.I * ((inner ℝ k r : ℝ) : ℂ))

private lemma conePhase_norm {n : ℕ} (k r : ConeEuclidean n) :
    ‖conePhase k r‖ = 1 := by
  simp [conePhase, Complex.norm_exp]

private lemma conePhase_star_mul {n : ℕ} (k r : ConeEuclidean n) :
    star (conePhase k r) * conePhase k r = 1 := by
  rw [mul_comm]
  change inner ℂ (conePhase k r) (conePhase k r) = 1
  rw [inner_self_eq_norm_sq_to_K, conePhase_norm]
  simp

private noncomputable def coneTransform {n : ℕ} (v : ConeEuclidean n → ℂ)
    (ξ : ConeEuclidean n) : ℂ :=
  ∫ r : ConeEuclidean n, conePhase ((2 * Real.pi) • ξ) r * v r

private lemma conePhase_symm {n : ℕ} (x y : ConeEuclidean n) :
    conePhase ((2 * Real.pi) • x) y = conePhase ((2 * Real.pi) • y) x := by
  unfold conePhase
  rw [real_inner_smul_left, real_inner_smul_left, real_inner_comm x y]

private lemma cone_complex_support {X : Type*} [TopologicalSpace X]
    {b : X → ℝ} (hb : HasCompactSupport b) :
    HasCompactSupport (fun x => (b x : ℂ)) := by
  have he : Function.support (fun x => (b x : ℂ)) = Function.support b := by
    ext x
    simp [Function.mem_support]
  unfold HasCompactSupport tsupport at *
  rw [he]
  exact hb

private lemma cone_ae_of_tests {n : ℕ} {f g : ConeEuclidean n → ℂ}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (he : ∀ φ : ConeEuclidean n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, φ x * f x) = ∫ x, φ x * g x) :
    f =ᵐ[volume] g := by
  apply ae_eq_of_integral_contDiff_smul_eq hf hg
  intro φ hc hs
  have hc' : ContDiff ℝ ∞ (fun x => (φ x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hc
  simpa only [Complex.real_smul] using
    he (fun x => (φ x : ℂ)) hc' (cone_complex_support hs)

private lemma cone_schwartz_transform {n : ℕ}
    (φ : SchwartzMap (ConeEuclidean n) ℂ) (ξ : ConeEuclidean n) :
    (FourierTransform.fourier φ : SchwartzMap (ConeEuclidean n) ℂ) ξ =
      coneTransform φ ξ := by
  change (∫ r : ConeEuclidean n, Real.fourierChar (-inner ℝ r ξ) • φ r) = _
  unfold coneTransform
  apply integral_congr_ae
  filter_upwards with r
  change (Real.fourierChar (-inner ℝ r ξ) : ℂ) * φ r =
    conePhase ((2 * Real.pi) • ξ) r * φ r
  rw [Real.fourierChar_apply, real_inner_comm ξ r]
  unfold conePhase
  rw [real_inner_smul_left]
  congr 2
  push_cast
  ring

private lemma cone_test_pair {n : ℕ}
    (f : Lp (α := ConeEuclidean n) ℂ 2 volume)
    (φ : ConeEuclidean n → ℂ) (hc : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) :
    (∫ ξ : ConeEuclidean n,
      φ ξ * (FourierTransform.fourier f : ConeEuclidean n → ℂ) ξ) =
    ∫ r : ConeEuclidean n, coneTransform φ r * f r := by
  let u : SchwartzMap (ConeEuclidean n) ℂ := hs.toSchwartzMap hc
  have he :
      Lp.toTemperedDistribution (FourierTransform.fourier f) u =
        Lp.toTemperedDistribution f (FourierTransform.fourier u) := by
    rw [← Lp.fourier_toTemperedDistribution_eq] <;> rfl
  rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply] at he
  simp only [smul_eq_mul, cone_schwartz_transform] at he
  exact he

private lemma cone_transform_translate {n : ℕ}
    (φ : ConeEuclidean n → ℂ) (k r : ConeEuclidean n) :
    coneTransform (fun ξ => φ (ξ + (2 * Real.pi)⁻¹ • k)) r =
      star (conePhase k r) * coneTransform φ r := by
  let a := (2 * Real.pi)⁻¹ • k
  have hp (ξ : ConeEuclidean n) :
      conePhase ((2 * Real.pi) • r) (ξ + a) =
        conePhase ((2 * Real.pi) • r) ξ * conePhase k r := by
    have ha : (2 * Real.pi) • a = k := by
      unfold a
      rw [smul_inv_smul₀ (by positivity)]
    rw [conePhase_symm r (ξ + a), smul_add, ha, conePhase_symm r ξ]
    unfold conePhase
    rw [inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]
  unfold coneTransform
  rw [← integral_const_mul]
  refine Eq.trans ?_ (integral_add_right_eq_self
    (fun ξ => star (conePhase k r) *
      (conePhase ((2 * Real.pi) • r) ξ * φ ξ)) a)
  apply integral_congr_ae
  filter_upwards with ξ
  change conePhase ((2 * Real.pi) • r) ξ * φ (ξ + a) =
    star (conePhase k r) * (conePhase ((2 * Real.pi) • r) (ξ + a) * φ (ξ + a))
  rw [hp]
  calc
    _ = (star (conePhase k r) * conePhase k r) *
        (conePhase ((2 * Real.pi) • r) ξ * φ (ξ + a)) := by
      rw [conePhase_star_mul, one_mul]
    _ = _ := by ring

private lemma cone_l2_modulation {n : ℕ}
    (g : Lp (α := ConeEuclidean n) ℂ 2 volume) (k : ConeEuclidean n) :
    ∃ h : Lp (α := ConeEuclidean n) ℂ 2 volume,
      (∀ᵐ r : ConeEuclidean n ∂volume,
        star ((h : ConeEuclidean n → ℂ) r) =
          Complex.exp (-Complex.I * ((inner ℝ k r : ℝ) : ℂ)) *
            star ((g : ConeEuclidean n → ℂ) r)) ∧
      (∀ᵐ ξ : ConeEuclidean n ∂volume,
        (FourierTransform.fourier h : ConeEuclidean n → ℂ) ξ =
          (FourierTransform.fourier g : ConeEuclidean n → ℂ)
            (ξ - (2 * Real.pi)⁻¹ • k)) := by
  let a := (2 * Real.pi)⁻¹ • k
  let v : ConeEuclidean n → ℂ := fun r => star (conePhase k r) * g r
  have hgm : Measurable (g : ConeEuclidean n → ℂ) :=
    (Lp.stronglyMeasurable g).measurable
  have hvm : Measurable v := by
    unfold v conePhase
    fun_prop
  have hv : MemLp v 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm hvm.aestronglyMeasurable).2
    simpa only [v, norm_mul, norm_star, conePhase_norm, one_mul] using
      cone_l2_integrable g
  let h := hv.toLp v
  have hh : (h : ConeEuclidean n → ℂ) =ᵐ[volume] v := hv.coeFn_toLp
  refine ⟨h, ?_, ?_⟩
  · filter_upwards [hh] with r hr
    rw [hr]
    simp only [v, star_mul, star_star, conePhase]
    ring
  · let G := FourierTransform.fourier g
    let B : ConeEuclidean n → ℂ := fun ξ => G (ξ - a)
    have hBm : Measurable B :=
      (Lp.stronglyMeasurable G).measurable.comp (cone_shift_preserving a).measurable
    have hB : MemLp B 2 volume := by
      apply (memLp_two_iff_integrable_sq_norm hBm.aestronglyMeasurable).2
      exact cone_shift_integrable (cone_l2_integrable G) a
    change (FourierTransform.fourier h : ConeEuclidean n → ℂ) =ᵐ[volume] B
    apply cone_ae_of_tests
      ((Lp.memLp (FourierTransform.fourier h)).locallyIntegrable (by norm_num))
      (hB.locallyIntegrable (by norm_num))
    intro φ hc hs
    let τ : ConeEuclidean n → ℂ := fun ξ => φ (ξ + a)
    have htc : ContDiff ℝ ∞ τ := hc.comp (contDiff_id.add contDiff_const)
    have hts : HasCompactSupport τ := hs.comp_homeomorph (Homeomorph.addRight a)
    have he :
        (∫ ξ : ConeEuclidean n, τ ξ * G ξ) =
          ∫ ξ : ConeEuclidean n, φ ξ * B ξ := by
      simpa only [B, τ, add_sub_cancel_right] using
        integral_add_right_eq_self (fun ξ => φ ξ * B ξ) a
    rw [cone_test_pair h φ hc hs, ← he]
    unfold G
    rw [cone_test_pair g τ htc hts]
    apply integral_congr_ae
    filter_upwards [hh] with r hr
    have ht : coneTransform τ r = star (conePhase k r) * coneTransform φ r :=
      cone_transform_translate φ k r
    rw [hr, ht]
    unfold v
    ring

private lemma cone_fourier_pair {n : ℕ}
    (f g : Lp (α := ConeEuclidean n) ℂ 2 volume) (k : ConeEuclidean n) :
    (∫ r : ConeEuclidean n,
      Complex.exp (-Complex.I * ((inner ℝ k r : ℝ) : ℂ)) *
        ((f : ConeEuclidean n → ℂ) r * star ((g : ConeEuclidean n → ℂ) r))) =
    ∫ ξ : ConeEuclidean n,
      (FourierTransform.fourier f : ConeEuclidean n → ℂ) ξ *
        star ((FourierTransform.fourier g : ConeEuclidean n → ℂ)
          (ξ - (2 * Real.pi)⁻¹ • k)) := by
  obtain ⟨h, hh, hh'⟩ := cone_l2_modulation g k
  have hp := Lp.inner_fourier_eq h f
  rw [L2.inner_def, L2.inner_def] at hp
  have hi (a b : ℂ) : inner ℂ a b = b * star a := by rfl
  calc
    _ = ∫ r : ConeEuclidean n, inner ℂ (h r) (f r) := by
      apply integral_congr_ae
      filter_upwards [hh] with r hr
      rw [hi, hr]
      ring
    _ = ∫ ξ : ConeEuclidean n,
        inner ℂ ((FourierTransform.fourier h : ConeEuclidean n → ℂ) ξ)
          ((FourierTransform.fourier f : ConeEuclidean n → ℂ) ξ) := hp.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hh'] with ξ hξ
      rw [hi, hξ]

private lemma cone_transform_continuous {n : ℕ}
    {v : ConeEuclidean n → ℂ} (hv : Integrable v volume) :
    Continuous (coneTransform v) := by
  rw [continuous_iff_continuousAt]
  intro ξ
  unfold ContinuousAt coneTransform
  apply tendsto_integral_filter_of_dominated_convergence
    (F := fun (y r : ConeEuclidean n) => conePhase ((2 * Real.pi) • y) r * v r)
    (fun r => ‖v r‖)
  · filter_upwards with y
    have hm : Measurable (fun r => conePhase ((2 * Real.pi) • y) r) := by
      unfold conePhase
      fun_prop
    exact hm.aestronglyMeasurable.mul hv.aestronglyMeasurable
  · filter_upwards with y
    filter_upwards with r
    simp only [norm_mul, conePhase_norm, one_mul, le_refl]
  · exact hv.norm
  · filter_upwards with r
    have hc : Continuous (fun y : ConeEuclidean n =>
        conePhase ((2 * Real.pi) • y) r * v r) := by
      unfold conePhase
      fun_prop
    exact hc.continuousAt

private lemma cone_transform_swap {n : ℕ}
    (v φ : ConeEuclidean n → ℂ) (hvm : Measurable v) (hφm : Measurable φ)
    (hv : Integrable v volume) (hφ : Integrable φ volume) :
    (∫ r : ConeEuclidean n, coneTransform φ r * v r) =
      ∫ ξ : ConeEuclidean n, φ ξ * coneTransform v ξ := by
  let F : ConeEuclidean n × ConeEuclidean n → ℂ :=
    fun p => conePhase ((2 * Real.pi) • p.1) p.2 * φ p.2 * v p.1
  have hm : Measurable F := by
    unfold F conePhase
    fun_prop
  have hn (p : ConeEuclidean n × ConeEuclidean n) :
      ‖F p‖ = ‖φ p.2‖ * ‖v p.1‖ := by
    simp only [F, norm_mul, conePhase_norm, one_mul]
  have hi : Integrable F (volume.prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards with r
      have hmr : Measurable (fun ξ => F (r, ξ)) :=
        hm.comp (measurable_const.prodMk measurable_id)
      refine (hφ.norm.mul_const ‖v r‖).mono' hmr.aestronglyMeasurable ?_
      filter_upwards with ξ
      exact (hn (r, ξ)).le
    · refine (hv.norm.const_mul (∫ ξ, ‖φ ξ‖)).congr ?_
      filter_upwards with r
      change (∫ ξ, ‖φ ξ‖) * ‖v r‖ = ∫ ξ, ‖F (r, ξ)‖
      simp only [hn, integral_mul_const]
  calc
    _ = ∫ p, F p ∂(volume.prod volume) := by
      rw [integral_prod F hi]
      apply integral_congr_ae
      filter_upwards with r
      unfold coneTransform
      rw [← integral_mul_const]
    _ = _ := by
      rw [integral_prod_symm F hi]
      apply integral_congr_ae
      filter_upwards with ξ
      unfold coneTransform
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with r
      unfold F
      dsimp only
      rw [conePhase_symm r ξ]
      ring

private lemma cone_l1_l2_bridge {n : ℕ}
    (v : ConeEuclidean n → ℂ) (hv : Integrable v volume)
    (hv2 : Integrable (fun r => ‖v r‖ ^ 2) volume) :
    Integrable (fun ξ => ‖coneTransform v ξ‖ ^ 2) volume ∧
    (∫ ξ, ‖coneTransform v ξ‖ ^ 2) = ∫ r, ‖v r‖ ^ 2 := by
  have hvLp : MemLp v 2 volume :=
    (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).2 hv2
  let f := hvLp.toLp v
  have hf : (f : ConeEuclidean n → ℂ) =ᵐ[volume] v := hvLp.coeFn_toLp
  have hfi : Integrable (f : ConeEuclidean n → ℂ) volume := hv.congr hf.symm
  have hfm : Measurable (f : ConeEuclidean n → ℂ) :=
    (Lp.stronglyMeasurable f).measurable
  have he : coneTransform (f : ConeEuclidean n → ℂ) = coneTransform v := by
    funext ξ
    unfold coneTransform
    apply integral_congr_ae
    filter_upwards [hf] with r hr
    rw [hr]
  have hFT : (FourierTransform.fourier f : ConeEuclidean n → ℂ) =ᵐ[volume]
      coneTransform v := by
    apply cone_ae_of_tests
      ((Lp.memLp (FourierTransform.fourier f)).locallyIntegrable (by norm_num))
      (cone_transform_continuous hv).locallyIntegrable
    intro φ hc hs
    rw [cone_test_pair f φ hc hs, ← he]
    exact cone_transform_swap _ φ hfm hc.continuous.measurable hfi
      (hc.continuous.integrable_of_hasCompactSupport hs)
  have hsq : (fun ξ => ‖(FourierTransform.fourier f : ConeEuclidean n → ℂ) ξ‖ ^ 2)
      =ᵐ[volume] (fun ξ => ‖coneTransform v ξ‖ ^ 2) := by
    filter_upwards [hFT] with ξ hξ
    rw [hξ]
  refine ⟨(cone_l2_integrable (FourierTransform.fourier f)).congr hsq, ?_⟩
  rw [← integral_congr_ae hsq, cone_l2_plancherel]
  apply integral_congr_ae
  filter_upwards [hf] with r hr
  rw [hr]

private lemma cone_angular_plancherel (v : Vec2 → ℂ)
    (hv : Integrable v volume)
    (hv2 : Integrable (fun r => ‖v r‖ ^ 2) volume) :
    Integrable (fun x : Vec2 => ‖fourier2 v x‖ ^ 2) volume ∧
    (∫ x : Vec2, ‖fourier2 v x‖ ^ 2) =
      (2 * Real.pi) ^ 2 * ∫ r : Vec2, ‖v r‖ ^ 2 := by
  obtain ⟨_, hp⟩ := cone_l1_l2_bridge v hv hv2
  let F : Vec2 → ℝ := fun x => ‖fourier2 v x‖ ^ 2
  have hc : 0 < 2 * Real.pi := by positivity
  have hd : (∫ ξ : Vec2, F ((2 * Real.pi) • ξ)) =
      ((2 * Real.pi) ^ 2)⁻¹ * ∫ x : Vec2, F x := by
    have hn : Module.finrank ℝ Vec2 = 2 := by simp [Vec2]
    have h := Measure.integral_comp_smul (volume : Measure Vec2) F (2 * Real.pi)
    simpa only [hn, abs_inv, abs_pow, abs_of_pos hc, smul_eq_mul, inv_pow] using h
  change (∫ ξ : Vec2, F ((2 * Real.pi) • ξ)) = ∫ r : Vec2, ‖v r‖ ^ 2 at hp
  have he : (∫ x : Vec2, F x) = (2 * Real.pi) ^ 2 * ∫ r : Vec2, ‖v r‖ ^ 2 := by
    rw [← hp, hd, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  refine ⟨?_, he⟩
  change Integrable F volume
  by_contra hi
  have hz : (∫ r : Vec2, ‖v r‖ ^ 2) = 0 := by
    rw [← hp, hd, integral_undef hi, mul_zero]
  have hvz := (integral_eq_zero_iff_of_nonneg
    (fun r => sq_nonneg ‖v r‖) hv2).mp hz
  have hF (x : Vec2) : F x = 0 := by
    have h : fourier2 v x = 0 := by
      unfold fourier2
      have hzero : (fun r : Vec2 =>
          Complex.exp (-Complex.I * ((inner ℝ x r : ℝ) : ℂ)) * v r)
          =ᵐ[volume] 0 := by
        filter_upwards [hvz] with r hr
        change ‖v r‖ ^ 2 = 0 at hr
        have hvr : v r = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hr)
        simp [hvr]
      rw [integral_congr_ae hzero]
      simp
    simp [F, h]
  apply hi
  rw [show F = 0 from funext hF]
  exact integrable_zero _ _ _

private lemma cone_fourth_integrable (f : Lp (α := Vec2) ℂ 2 volume)
    (hf : MemLp (f : Vec2 → ℂ) 4 volume) :
    Integrable (fun r : Vec2 => (‖f r‖ ^ 2) ^ 2) volume := by
  have hf' : MemLp (f : Vec2 → ℂ) (↑(4 : ℕ)) volume := by
    simpa using hf
  have hi : Integrable (fun r : Vec2 => ‖f r‖ ^ 4) volume := by
    first
    | exact hf'.integrable_norm_pow
    | exact hf'.integrable_norm_pow (by norm_num)
    | exact (memLp_nat_iff_integrable_norm_pow hf'.1).1 hf'
  simpa only [← pow_mul] using hi

private lemma cone_correlation_bound (A B : Vec2 → ℝ)
    (ha : Measurable A) (hb : Measurable B)
    (f g : Lp (α := Vec2) ℂ 2 volume)
    (hf : ∀ᵐ ξ : Vec2 ∂volume,
      (FourierTransform.fourier f : Vec2 → ℂ) ξ = (A ξ : ℂ))
    (hg : ∀ᵐ ξ : Vec2 ∂volume,
      (FourierTransform.fourier g : Vec2 → ℂ) ξ = (B ξ : ℂ))
    (hf4 : MemLp (f : Vec2 → ℂ) 4 volume)
    (hg4 : MemLp (g : Vec2 → ℂ) 4 volume) :
    CorrelationBound A B ((2 * Real.pi) ^ 2 *
      Real.sqrt ((∫ r : Vec2, ‖f r‖ ^ 4) * (∫ r : Vec2, ‖g r‖ ^ 4))) := by
  have hAi : Integrable (fun ξ => A ξ ^ 2) volume := by
    refine (cone_l2_integrable (FourierTransform.fourier f)).congr ?_
    filter_upwards [hf] with ξ hξ
    rw [hξ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hBi : Integrable (fun ξ => B ξ ^ 2) volume := by
    refine (cone_l2_integrable (FourierTransform.fourier g)).congr ?_
    filter_upwards [hg] with ξ hξ
    rw [hξ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hc (x : Vec2) : Integrable
      (fun ξ : Vec2 => A ξ * B (ξ - (2 * Real.pi)⁻¹ • x)) volume := by
    exact (square_pair ha (hb.comp (cone_shift_preserving
      ((2 * Real.pi)⁻¹ • x)).measurable) hAi
        (cone_shift_integrable hBi ((2 * Real.pi)⁻¹ • x))).1
  have hcm : Measurable (spectralCorrelation A B) := by
    let F : Vec2 × Vec2 → ℝ :=
      fun p => A p.2 * B (p.2 - (2 * Real.pi)⁻¹ • p.1)
    have hm : Measurable F := by
      unfold F
      fun_prop
    exact cone_parameter_measurable volume hm
  let v : Vec2 → ℂ := fun r => f r * star (g r)
  have hfm : Measurable (f : Vec2 → ℂ) := (Lp.stronglyMeasurable f).measurable
  have hgm : Measurable (g : Vec2 → ℂ) := (Lp.stronglyMeasurable g).measurable
  have hvm : Measurable v := by
    unfold v
    fun_prop
  have hv : Integrable v volume := by
    have hp := (square_pair hfm.norm hgm.norm
      (cone_l2_integrable f) (cone_l2_integrable g)).1
    refine hp.mono' hvm.aestronglyMeasurable ?_
    filter_upwards with r
    simp only [v, norm_mul, norm_star, le_refl]
  have hp := square_pair (hfm.norm.pow_const 2) (hgm.norm.pow_const 2)
    (cone_fourth_integrable f hf4) (cone_fourth_integrable g hg4)
  have hv2 : Integrable (fun r => ‖v r‖ ^ 2) volume := by
    simpa only [v, norm_mul, norm_star, mul_pow] using hp.1
  have hbound : (∫ r : Vec2, ‖v r‖ ^ 2) ≤
      Real.sqrt ((∫ r : Vec2, ‖f r‖ ^ 4) * (∫ r : Vec2, ‖g r‖ ^ 4)) := by
    simpa only [v, norm_mul, norm_star, mul_pow, ← pow_mul] using hp.2
  have he (x : Vec2) : fourier2 v x = (spectralCorrelation A B x : ℂ) := by
    unfold fourier2 v spectralCorrelation
    rw [cone_fourier_pair f g x, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hf, cone_shift_ae hg ((2 * Real.pi)⁻¹ • x)] with ξ hξ hξ'
    rw [hξ, hξ']
    simp [Complex.star_def]
  have he2 : (fun x => spectralCorrelation A B x ^ 2) =
      (fun x => ‖fourier2 v x‖ ^ 2) := by
    funext x
    rw [he, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  obtain ⟨hpi, hpe⟩ := cone_angular_plancherel v hv hv2
  refine ⟨hc, hcm, ?_, ?_⟩
  · rw [he2]
    exact hpi
  · rw [he2, hpe]
    exact mul_le_mul_of_nonneg_left hbound (sq_nonneg _)

private noncomputable def waveFourier (ψ : H1State3D) : Vec3 → ℂ :=
  (FourierTransform.fourier (ψ.memLp_psi.toLp ψ.psi) : Vec3 → ℂ)

private lemma cone_schwartz_pair
    (f : Lp (α := Vec3) ℂ 2 volume) (u : SchwartzMap Vec3 ℂ) :
    (∫ ξ : Vec3, u ξ * (FourierTransform.fourier f : Vec3 → ℂ) ξ) =
      ∫ x : Vec3, (FourierTransform.fourier u : SchwartzMap Vec3 ℂ) x * f x := by
  have he :
      Lp.toTemperedDistribution (FourierTransform.fourier f) u =
        Lp.toTemperedDistribution f (FourierTransform.fourier u) := by
    rw [← Lp.fourier_toTemperedDistribution_eq] <;> rfl
  rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply] at he
  simpa only [smul_eq_mul] using he

private lemma cone_schwartz_product_integrable
    (u : SchwartzMap Vec3 ℂ) (f : Lp (α := Vec3) ℂ 2 volume) :
    Integrable (fun x : Vec3 => ‖u x‖ * ‖f x‖) volume := by
  have hu : Integrable (fun x : Vec3 => ‖u x‖ ^ 2) volume := by
    refine (cone_l2_integrable (u.toLp 2 volume)).congr ?_
    have he : (u.toLp 2 volume : Vec3 → ℂ) =ᵐ[volume] (u : Vec3 → ℂ) := by
      first
      | exact u.coeFn_toLp (show (2 : ENNReal) ≠ 0 by norm_num) volume
      | exact u.coeFn_toLp (show (2 : ENNReal) ≠ 0 by norm_num)
    filter_upwards [he] with x hx
    rw [hx]
  exact (square_pair u.continuous.measurable.norm
    (Lp.stronglyMeasurable f).measurable.norm hu (cone_l2_integrable f)).1

private lemma cone_compact_bound {b : Vec3 → ℂ}
    (hc : Continuous b) (hs : HasCompactSupport b) :
    ∃ C : ℝ, ∀ x, ‖b x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (show IsCompact (tsupport b) from hs).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0, fun x => ?_⟩
  by_cases hx : b x = 0
  · rw [hx, norm_zero]
    exact le_max_right _ _
  · have hx' : x ∈ tsupport b :=
      subset_closure (show x ∈ Function.support b from hx)
    exact (hC x hx').trans (le_max_left _ _)

private lemma cone_cutoff_exists :
    ∃ χ : Vec3 → ℂ, ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧ χ 0 = 1 := by
  let b : ContDiffBump (0 : Vec3) := ⟨1, 2, by norm_num, by norm_num⟩
  have hb : ContDiff ℝ 1 (b : Vec3 → ℝ) := b.contDiff
  have hb0 : b 0 = 1 :=
    b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  refine ⟨fun x => (b x : ℂ), Complex.ofRealCLM.contDiff.comp hb,
    cone_complex_support b.hasCompactSupport, ?_⟩
  simp [hb0]

private lemma cone_cutoff_product {χ u : Vec3 → ℂ}
    (hc : ContDiff ℝ 1 χ) (hs : HasCompactSupport χ)
    (hu : ContDiff ℝ 1 u) (m : Vec3) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 1 (fun x => χ (t • x) * u x) ∧
    HasCompactSupport (fun x => χ (t • x) * u x) ∧
    ∀ x : Vec3,
      fderiv ℝ (fun y => χ (t • y) * u y) x m =
        χ (t • x) * fderiv ℝ u x m + (t • fderiv ℝ χ (t • x) m) * u x := by
  let T : Vec3 →L[ℝ] Vec3 := t • ContinuousLinearMap.id ℝ Vec3
  have hT : HasCompactSupport (χ ∘ T) :=
    hs.comp_homeomorph (Homeomorph.smul (isUnit_iff_ne_zero.2 ht.ne').unit)
  refine ⟨(hc.comp T.contDiff).mul hu, ?_, ?_⟩
  · apply (show IsCompact (tsupport (χ ∘ T)) from hT).of_isClosed_subset
      (isClosed_tsupport _)
    apply closure_mono
    intro x hx
    change χ (t • x) * u x ≠ 0 at hx
    exact (mul_ne_zero_iff.mp hx).1
  · intro x
    have hd := ((hc.differentiable one_ne_zero) (T x)).hasFDerivAt.comp x T.hasFDerivAt
    have hd' := ((hu.differentiable one_ne_zero) x).hasFDerivAt
    have hp := hd.mul hd'
    refine (congrArg (fun A : Vec3 →L[ℝ] ℂ => A m) hp.fderiv).trans ?_
    simp [T, Function.comp_def, Complex.real_smul] <;> ring

private lemma cone_cutoff_limit (W : ℝ → Vec3 → ℂ)
    (hm : ∀ t, Measurable (W t))
    (hc : ∀ x, Continuous (fun t => W t x))
    {B : Vec3 → ℝ} (hi : Integrable B volume)
    (hb : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x : Vec3, ‖W t x‖ ≤ B x) :
    Tendsto (fun t => ∫ x : Vec3, W t x) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x : Vec3, W 0 x)) := by
  apply tendsto_integral_filter_of_dominated_convergence (F := W) B
  · exact Eventually.of_forall fun t => (hm t).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (one_pos : (0 : ℝ) < 1))]
      with t ht ht'
    exact Eventually.of_forall (hb t ht ht')
  · exact hi
  · filter_upwards with x
    exact (hc x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma cone_weak_schwartz (ψ : H1State3D) (j : Fin 3)
    (u v : SchwartzMap Vec3 ℂ)
    (hd : ∀ x : Vec3, fderiv ℝ (u : Vec3 → ℂ) x
      (EuclideanSpace.single j 1) = v x) :
    (∫ x : Vec3, v x * (ψ.memLp_psi.toLp ψ.psi) x) =
      -(∫ x : Vec3, u x * ((ψ.memLp_grad j).toLp (fun r => ψ.grad r j)) x) := by
  obtain ⟨χ, hχ, hχs, hχ0⟩ := cone_cutoff_exists
  let m : Vec3 := EuclideanSpace.single j 1
  let d : Vec3 → ℂ := fun x => fderiv ℝ χ x m
  have hχc : Continuous χ := hχ.continuous
  have hdc : Continuous d :=
    (hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hds : HasCompactSupport d := by
    first
    | exact hχs.fderiv_apply m
    | exact hχs.fderiv_apply ℝ m
  obtain ⟨C, hC⟩ := cone_compact_bound hχc hχs
  obtain ⟨D, hD⟩ := cone_compact_bound hdc hds
  let f := ψ.memLp_psi.toLp ψ.psi
  let g := (ψ.memLp_grad j).toLp (fun r => ψ.grad r j)
  have hf : (f : Vec3 → ℂ) =ᵐ[volume] ψ.psi := ψ.memLp_psi.coeFn_toLp
  have hg : (g : Vec3 → ℂ) =ᵐ[volume] (fun r => ψ.grad r j) :=
    (ψ.memLp_grad j).coeFn_toLp
  have hfm : Measurable (f : Vec3 → ℂ) := (Lp.stronglyMeasurable f).measurable
  have hgm : Measurable (g : Vec3 → ℂ) := (Lp.stronglyMeasurable g).measurable
  have huc : Continuous (u : Vec3 → ℂ) := u.continuous
  have hvc : Continuous (v : Vec3 → ℂ) := v.continuous
  have hu : ContDiff ℝ 1 (u : Vec3 → ℂ) := by
    first
    | exact u.smooth 1
    | exact u.contDiff 1
    | exact u.smooth'.of_le (by simp)
    | exact u.smooth'.of_le (WithTop.coe_le_coe.mpr le_top)
    | exact u.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  let L : ℝ → Vec3 → ℂ := fun t x =>
    (χ (t • x) * v x + (t • d (t • x)) * u x) * f x
  let R : ℝ → Vec3 → ℂ := fun t x => χ (t • x) * u x * g x
  have hL : Tendsto (fun t => ∫ x : Vec3, L t x) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x : Vec3, L 0 x)) := by
    refine cone_cutoff_limit L (by intro t; unfold L; fun_prop)
      (by intro x; unfold L; fun_prop)
      (((cone_schwartz_product_integrable v f).const_mul C).add
        ((cone_schwartz_product_integrable u f).const_mul D)) ?_
    intro t ht ht' x
    have htd : ‖t • d (t • x)‖ ≤ D := by
      rw [norm_smul, Real.norm_of_nonneg ht.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht').trans (hD _)
    change ‖(χ (t • x) * v x + (t • d (t • x)) * u x) * f x‖ ≤
      C * (‖v x‖ * ‖f x‖) + D * (‖u x‖ * ‖f x‖)
    rw [norm_mul]
    calc
      _ ≤ (‖χ (t • x) * v x‖ + ‖(t • d (t • x)) * u x‖) * ‖f x‖ :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
      _ ≤ (C * ‖v x‖ + D * ‖u x‖) * ‖f x‖ := by
        rw [norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right
          (add_le_add (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right htd (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring
  have hR : Tendsto (fun t => ∫ x : Vec3, R t x) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x : Vec3, R 0 x)) := by
    refine cone_cutoff_limit R (by intro t; unfold R; fun_prop)
      (by intro x; unfold R; fun_prop)
      ((cone_schwartz_product_integrable u g).const_mul C) ?_
    intro t _ _ x
    change ‖χ (t • x) * u x * g x‖ ≤ C * (‖u x‖ * ‖g x‖)
    rw [norm_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hC _) (by positivity)
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (∫ x : Vec3, L t x) = -(∫ x : Vec3, R t x) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨hc, hs, hp⟩ := cone_cutoff_product hχ hχs hu m ht
    calc
      _ = ∫ x : Vec3, ψ.psi x *
          fderiv ℝ (fun y => χ (t • y) * u y) x (EuclideanSpace.single j 1) := by
        apply integral_congr_ae
        filter_upwards [hf] with x hx
        change (χ (t • x) * v x + (t • d (t • x)) * u x) * f x =
          ψ.psi x * fderiv ℝ (fun y => χ (t • y) * u y) x m
        rw [hp, hx, show fderiv ℝ (u : Vec3 → ℂ) x m = v x from hd x]
        exact mul_comm _ _
      _ = -(∫ x : Vec3, ψ.grad x j * (χ (t • x) * u x)) :=
        ψ.weakDeriv j _ hc hs
      _ = _ := by
        congr 1
        apply integral_congr_ae
        filter_upwards [hg] with x hx
        change ψ.grad x j * (χ (t • x) * u x) = χ (t • x) * u x * g x
        rw [hx, mul_comm]
  have he' := tendsto_nhds_unique (hL.congr' he) hR.neg
  simpa only [L, R, zero_smul, hχ0, one_mul, zero_mul, add_zero, f, g] using he'

private lemma cone_locally_integrable_mul (a : Vec3 → ℂ) (ha : Continuous a)
    (f : Lp (α := Vec3) ℂ 2 volume) :
    LocallyIntegrable (fun x => a x * f x) volume := by
  have hf := (Lp.memLp f).locallyIntegrable (by norm_num)
  intro x
  let S := Metric.closedBall x 1
  have hs : IsCompact S := isCompact_closedBall x 1
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn ha.continuousOn
  have hi : Integrable (f : Vec3 → ℂ) (volume.restrict S) :=
    hf.integrableOn_isCompact hs
  refine ⟨S, Metric.closedBall_mem_nhds x one_pos, ?_⟩
  refine (hi.norm.const_mul C).mono'
    (ha.measurable.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hs.measurableSet] with y hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC y hy) (norm_nonneg _)

private lemma weak_fourier_partial (ψ : H1State3D) (j : Fin 3) :
    ∀ᵐ ξ : Vec3 ∂volume,
      ‖(FourierTransform.fourier
        ((ψ.memLp_grad j).toLp (fun r => ψ.grad r j)) : Vec3 → ℂ) ξ‖ ^ 2 =
      (2 * Real.pi) ^ 2 * ((ξ j) ^ 2 * ‖waveFourier ψ ξ‖ ^ 2) := by
  let f := ψ.memLp_psi.toLp ψ.psi
  let g := (ψ.memLp_grad j).toLp (fun r => ψ.grad r j)
  let m : Vec3 := EuclideanSpace.single j 1
  let a : Vec3 → ℂ := fun ξ =>
    ((2 * Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ ξ m : ℝ) : ℂ)
  have ha : Continuous a := by
    unfold a
    fun_prop
  have he : (FourierTransform.fourier g : Vec3 → ℂ) =ᵐ[volume]
      (fun ξ => a ξ * (FourierTransform.fourier f : Vec3 → ℂ) ξ) := by
    apply cone_ae_of_tests
      ((Lp.memLp (FourierTransform.fourier g)).locallyIntegrable (by norm_num))
      (cone_locally_integrable_mul a ha (FourierTransform.fourier f))
    intro φ hc hs
    let u : SchwartzMap Vec3 ℂ := hs.toSchwartzMap hc
    let v : SchwartzMap Vec3 ℂ :=
      -(2 * (Real.pi : ℂ) * Complex.I) •
        SchwartzMap.smulLeftCLM ℂ (inner ℝ · m) u
    have htm : (inner ℝ · m).HasTemperateGrowth :=
      ((innerSL ℝ).flip m).hasTemperateGrowth
    have hva (ξ : Vec3) : v ξ = -(a ξ * u ξ) := by
      simp [v, a, htm, Complex.real_smul] <;> ring
    have hd (x : Vec3) :
        fderiv ℝ ((FourierTransform.fourier u : SchwartzMap Vec3 ℂ) : Vec3 → ℂ)
          x (EuclideanSpace.single j 1) =
        (FourierTransform.fourier v : SchwartzMap Vec3 ℂ) x := by
      exact congrArg (fun w : SchwartzMap Vec3 ℂ => w x)
        (SchwartzMap.lineDerivOp_fourier_eq u m)
    have hw := cone_weak_schwartz ψ j
      (FourierTransform.fourier u) (FourierTransform.fourier v) hd
    change (∫ x : Vec3,
        (FourierTransform.fourier v : SchwartzMap Vec3 ℂ) x * f x) =
      -(∫ x : Vec3, (FourierTransform.fourier u : SchwartzMap Vec3 ℂ) x * g x) at hw
    rw [← cone_schwartz_pair f v, ← cone_schwartz_pair g u] at hw
    change (∫ ξ : Vec3, u ξ * (FourierTransform.fourier g : Vec3 → ℂ) ξ) =
      ∫ ξ : Vec3, u ξ * (a ξ * (FourierTransform.fourier f : Vec3 → ℂ) ξ)
    calc
      _ = -(∫ ξ : Vec3, v ξ * (FourierTransform.fourier f : Vec3 → ℂ) ξ) := by
        rw [hw, neg_neg]
      _ = _ := by
        rw [← integral_neg]
        apply integral_congr_ae
        filter_upwards with ξ
        rw [hva]
        ring
  filter_upwards [he] with ξ hξ
  change ‖(FourierTransform.fourier g : Vec3 → ℂ) ξ‖ ^ 2 =
    (2 * Real.pi) ^ 2 * ((ξ j) ^ 2 *
      ‖(FourierTransform.fourier f : Vec3 → ℂ) ξ‖ ^ 2)
  have hm : inner ℝ ξ m = ξ j := by
    simp [m, EuclideanSpace.inner_single_right, Real.inner_apply]
  rw [hξ]
  unfold a
  rw [hm]
  simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_eq_abs, mul_pow, sq_abs]
  <;> ring

private lemma wave_mass (ψ : H1State3D) :
    Integrable (fun ξ => ‖waveFourier ψ ξ‖ ^ 2) volume ∧
    (∫ ξ : Vec3, ‖waveFourier ψ ξ‖ ^ 2) = mass ψ := by
  let f := ψ.memLp_psi.toLp ψ.psi
  refine ⟨cone_l2_integrable (FourierTransform.fourier f), ?_⟩
  unfold waveFourier
  rw [cone_l2_plancherel]
  unfold mass massFun rhoFun
  apply integral_congr_ae
  filter_upwards [ψ.memLp_psi.coeFn_toLp] with r hr
  rw [hr]

private lemma wave_component_moment (ψ : H1State3D) (j : Fin 3) :
    Integrable (fun ξ : Vec3 => (ξ j) ^ 2 * ‖waveFourier ψ ξ‖ ^ 2) volume ∧
    (2 * Real.pi) ^ 2 *
      (∫ ξ : Vec3, (ξ j) ^ 2 * ‖waveFourier ψ ξ‖ ^ 2) = gradNormSq ψ j := by
  let g := (ψ.memLp_grad j).toLp (fun r => ψ.grad r j)
  let H : Vec3 → ℝ := fun ξ =>
    ‖(FourierTransform.fourier g : Vec3 → ℂ) ξ‖ ^ 2
  have hi : Integrable H volume := cone_l2_integrable (FourierTransform.fourier g)
  have he : H =ᵐ[volume] (fun ξ : Vec3 =>
      (2 * Real.pi) ^ 2 * ((ξ j) ^ 2 * ‖waveFourier ψ ξ‖ ^ 2)) :=
    weak_fourier_partial ψ j
  constructor
  · refine (hi.div_const ((2 * Real.pi) ^ 2)).congr ?_
    filter_upwards [he] with ξ hξ
    change H ξ / (2 * Real.pi) ^ 2 = _
    rw [hξ, mul_div_cancel_left₀ _ (by positivity)]
  · rw [← integral_const_mul, ← integral_congr_ae he]
    unfold H
    rw [cone_l2_plancherel]
    unfold gradNormSq gradNormSqFun
    apply integral_congr_ae
    filter_upwards [(ψ.memLp_grad j).coeFn_toLp] with r hr
    change ‖((ψ.memLp_grad j).toLp (fun r => ψ.grad r j)) r‖ ^ 2 = _
    rw [hr]

private lemma wave_perp_moment (ψ : H1State3D) :
    Integrable (fun ξ => rPerpSq ξ * ‖waveFourier ψ ξ‖ ^ 2) volume ∧
    (2 * Real.pi) ^ 2 *
      (∫ ξ : Vec3, rPerpSq ξ * ‖waveFourier ψ ξ‖ ^ 2) = gradPerpNormSq ψ := by
  obtain ⟨hi, he⟩ := wave_component_moment ψ 0
  obtain ⟨hj, hf⟩ := wave_component_moment ψ 1
  unfold rPerpSq gradPerpNormSq
  simp only [add_mul]
  refine ⟨hi.add hj, ?_⟩
  rw [integral_add hi hj, mul_add, he, hf]

private lemma wave_density_correlation (ψ : H1State3D) (k : Vec3) :
    rhoHat ψ k = ∫ ξ : Vec3, waveFourier ψ ξ *
      star (waveFourier ψ (ξ - (2 * Real.pi)⁻¹ • k)) := by
  let f := ψ.memLp_psi.toLp ψ.psi
  refine Eq.trans ?_ (cone_fourier_pair f f k)
  unfold rhoHat rhoHatFun fourier3 rhoFun
  apply integral_congr_ae
  have hf : (f : Vec3 → ℂ) =ᵐ[volume] ψ.psi := ψ.memLp_psi.coeFn_toLp
  filter_upwards [hf] with r hr
  rw [hr]
  have hs (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    change inner ℂ z z = _
    rw [inner_self_eq_norm_sq_to_K]
    first
    | rfl
    | exact (Complex.ofReal_pow ‖z‖ 2).symm
  rw [hs]

private lemma joined_integral {F : Vec3 → ℝ} (hF : Integrable F volume) :
    Integrable (F ∘ joinCoordinates) (volume.prod volume) ∧
    (∫ p : Vec2 × ℝ, F (joinCoordinates p) ∂(volume.prod volume)) =
      ∫ ξ : Vec3, F ξ := by
  have hj := joinCoordinates_preserving
  have hi : Integrable F (Measure.map joinCoordinates (volume.prod volume)) := by
    rw [hj.map_eq]
    exact hF
  constructor
  · exact (integrable_map_measure hi.aestronglyMeasurable
      hj.measurable.aemeasurable).1 hi
  · rw [← hj.map_eq,
      integral_map hj.measurable.aemeasurable hi.aestronglyMeasurable]

private lemma cone_nonneg_rows {H : Vec2 × ℝ → ℝ}
    (hi : Integrable H (volume.prod volume)) (h0 : ∀ p, 0 ≤ H p) :
    (∀ᵐ ξ : Vec2 ∂volume, Integrable (fun s : ℝ => H (ξ, s)) volume) ∧
    Integrable (fun ξ : Vec2 => ∫ s : ℝ, H (ξ, s)) volume := by
  obtain ⟨ha, hb⟩ := (integrable_prod_iff hi.aestronglyMeasurable).1 hi
  refine ⟨ha, hb.congr ?_⟩
  filter_upwards with ξ
  apply integral_congr_ae
  filter_upwards with s
  exact Real.norm_of_nonneg (h0 (ξ, s))

private lemma joinCoordinates_sub_smul (ξ x : Vec2) (s z c : ℝ) :
    joinCoordinates (ξ, s) - c • joinCoordinates (x, z) =
      joinCoordinates (ξ - c • x, s - c * z) := by
  ext i
  fin_cases i <;> rfl

private lemma axial_marginal_correlation
    (F : Vec3 → ℂ) (hm : Measurable F)
    (hi : Integrable (fun ξ => ‖F ξ‖ ^ 2) volume)
    (G : Vec2 → ℝ) (hgm : Measurable G)
    (hgi : Integrable (fun ξ => G ξ ^ 2) volume)
    (hG : ∀ ξ : Vec2, G ξ =
      Real.sqrt (∫ s : ℝ, ‖F (joinCoordinates (ξ, s))‖ ^ 2))
    (x : Vec2) (z : ℝ) :
    ‖∫ ξ : Vec3, F ξ *
      star (F (ξ - (2 * Real.pi)⁻¹ • joinCoordinates (x, z)))‖ ≤
    spectralCorrelation G G x := by
  let c := (2 * Real.pi)⁻¹
  let a := c • joinCoordinates (x, z)
  let U : Vec2 × ℝ → ℝ := fun p => ‖F (joinCoordinates p)‖
  let V : Vec2 × ℝ → ℝ := fun p => ‖F (joinCoordinates p - a)‖
  have hU : Measurable U := (hm.comp joinCoordinates_preserving.measurable).norm
  have hV : Measurable V :=
    (hm.comp ((cone_shift_preserving a).measurable.comp
      joinCoordinates_preserving.measurable)).norm
  have hi' := cone_shift_integrable hi a
  have hu : Integrable (fun p => U p ^ 2) (volume.prod volume) :=
    (joined_integral hi).1
  have hv : Integrable (fun p => V p ^ 2) (volume.prod volume) :=
    (joined_integral hi').1
  have huv := (square_pair hU hV hu hv).1
  have hp := (square_pair hm.norm
    (hm.norm.comp (cone_shift_preserving a).measurable) hi hi').1
  have hrowU := (cone_nonneg_rows hu (fun _ => sq_nonneg _)).1
  have hrowV := (cone_nonneg_rows hv (fun _ => sq_nonneg _)).1
  have hVeq (ξ : Vec2) :
      (∫ s : ℝ, V (ξ, s) ^ 2) =
        ∫ s : ℝ, U (ξ - c • x, s) ^ 2 := by
    have he (s : ℝ) : V (ξ, s) = U (ξ - c • x, s - c * z) := by
      unfold V U a
      rw [joinCoordinates_sub_smul]
    simp only [he]
    simpa only [sub_eq_add_neg] using
      integral_add_right_eq_self (fun s : ℝ => U (ξ - c • x, s) ^ 2) (-(c * z))
  have hrows : Integrable
      (fun ξ : Vec2 => ∫ s : ℝ, U (ξ, s) * V (ξ, s)) volume :=
    (cone_nonneg_rows huv (fun p => mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
  have hgg : Integrable (fun ξ : Vec2 => G ξ * G (ξ - c • x)) volume :=
    (square_pair hgm (hgm.comp (cone_shift_preserving (c • x)).measurable)
      hgi (cone_shift_integrable hgi (c • x))).1
  calc
    _ ≤ ∫ ξ : Vec3, ‖F ξ‖ * ‖F (ξ - a)‖ := by
      have h := norm_integral_le_integral_norm
        (μ := (volume : Measure Vec3)) (fun ξ : Vec3 => F ξ * star (F (ξ - a)))
      simpa only [norm_mul, norm_star] using h
    _ = ∫ p : Vec2 × ℝ, U p * V p ∂(volume.prod volume) :=
      (joined_integral hp).2.symm
    _ = ∫ ξ : Vec2, ∫ s : ℝ, U (ξ, s) * V (ξ, s) :=
      integral_prod _ huv
    _ ≤ spectralCorrelation G G x := by
      apply integral_mono_ae hrows hgg
      filter_upwards [hrowU, hrowV] with ξ hξ hξ'
      have hu' : Measurable (fun s : ℝ => U (ξ, s)) :=
        hU.comp (measurable_const.prodMk measurable_id)
      have hv' : Measurable (fun s : ℝ => V (ξ, s)) :=
        hV.comp (measurable_const.prodMk measurable_id)
      have h := (square_pair hu' hv' hξ hξ').2
      refine h.trans ?_
      rw [hVeq, Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _),
        hG ξ, hG (ξ - c • x)]

private lemma transverse_spectrum (ψ : H1State3D) :
    ∃ G : Vec2 → ℝ, Measurable G ∧ (∀ ξ, 0 ≤ G ξ) ∧
      Integrable (fun ξ : Vec2 => G ξ ^ 2) volume ∧
      (∫ ξ : Vec2, G ξ ^ 2) = mass ψ ∧
      Integrable (fun ξ : Vec2 => ‖ξ‖ ^ 2 * G ξ ^ 2) volume ∧
      (2 * Real.pi) ^ 2 * (∫ ξ : Vec2, ‖ξ‖ ^ 2 * G ξ ^ 2) = gradPerpNormSq ψ ∧
      (∀ x : Vec2, x ≠ 0 → ∀ z : ℝ,
        ‖rhoHat ψ (joinCoordinates (x, z))‖ ≤ spectralCorrelation G G x) ∧
      (∀ f g : Lp (α := Vec2) ℂ 2 volume,
        (∀ᵐ ξ : Vec2 ∂volume,
          (FourierTransform.fourier f : Vec2 → ℂ) ξ = (rootSpectrum G ξ : ℂ)) →
        (∀ᵐ ξ : Vec2 ∂volume,
          (FourierTransform.fourier g : Vec2 → ℂ) ξ = (G ξ : ℂ)) →
        MemLp (f : Vec2 → ℂ) 4 volume →
        MemLp (g : Vec2 → ℂ) 4 volume →
        let C := (2 * Real.pi) ^ 2 *
          Real.sqrt ((∫ r : Vec2, ‖(f : Vec2 → ℂ) r‖ ^ 4) *
            (∫ r : Vec2, ‖(g : Vec2 → ℂ) r‖ ^ 4))
        CorrelationBound (rootSpectrum G) G C ∧
          CorrelationBound G (rootSpectrum G) C) := by
  let F := waveFourier ψ
  have hFm : Measurable F :=
    (Lp.stronglyMeasurable
      (FourierTransform.fourier (ψ.memLp_psi.toLp ψ.psi))).measurable
  obtain ⟨hFi, hFM⟩ := wave_mass ψ
  obtain ⟨hDi, hFD⟩ := wave_perp_moment ψ
  let H : Vec2 × ℝ → ℝ := fun p => ‖F (joinCoordinates p)‖ ^ 2
  let W : Vec2 × ℝ → ℝ := fun p =>
    rPerpSq (joinCoordinates p) * ‖F (joinCoordinates p)‖ ^ 2
  have hHm : Measurable H :=
    (hFm.comp joinCoordinates_preserving.measurable).norm.pow_const 2
  have hHi : Integrable H (volume.prod volume) := (joined_integral hFi).1
  have hWi : Integrable W (volume.prod volume) := (joined_integral hDi).1
  have hH0 : ∀ p, 0 ≤ H p := fun _ => sq_nonneg _
  have hW0 : ∀ p, 0 ≤ W p :=
    fun p => mul_nonneg (rPerpSq_nonneg _) (sq_nonneg _)
  let G : Vec2 → ℝ := fun ξ => Real.sqrt (∫ s : ℝ, H (ξ, s))
  have hGm : Measurable G :=
    Real.continuous_sqrt.measurable.comp (cone_parameter_measurable volume hHm)
  have hG0 : ∀ ξ, 0 ≤ G ξ := fun _ => Real.sqrt_nonneg _
  have hG2 (ξ : Vec2) : G ξ ^ 2 = ∫ s : ℝ, H (ξ, s) :=
    Real.sq_sqrt (integral_nonneg fun s => hH0 (ξ, s))
  have hG2eq : (fun ξ => G ξ ^ 2) =
      (fun ξ : Vec2 => ∫ s : ℝ, H (ξ, s)) := funext hG2
  have hGi : Integrable (fun ξ => G ξ ^ 2) volume := by
    rw [hG2eq]
    exact (cone_nonneg_rows hHi hH0).2
  have hGM : (∫ ξ : Vec2, G ξ ^ 2) = mass ψ := by
    rw [hG2eq, ← integral_prod H hHi]
    exact (joined_integral hFi).2.trans hFM
  have hnorm (ξ : Vec2) (s : ℝ) :
      rPerpSq (joinCoordinates (ξ, s)) = ‖ξ‖ ^ 2 := by
    change (ξ 0) ^ 2 + (ξ 1) ^ 2 = ‖ξ‖ ^ 2
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs]
  have hGe : (fun ξ : Vec2 => ‖ξ‖ ^ 2 * G ξ ^ 2) =
      (fun ξ : Vec2 => ∫ s : ℝ, W (ξ, s)) := by
    funext ξ
    rw [hG2, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with s
    unfold W H
    rw [hnorm]
  have hGi2 : Integrable (fun ξ : Vec2 => ‖ξ‖ ^ 2 * G ξ ^ 2) volume := by
    rw [hGe]
    exact (cone_nonneg_rows hWi hW0).2
  have hGD : (2 * Real.pi) ^ 2 *
      (∫ ξ : Vec2, ‖ξ‖ ^ 2 * G ξ ^ 2) = gradPerpNormSq ψ := by
    rw [hGe, ← integral_prod W hWi]
    have he : (∫ p : Vec2 × ℝ, W p ∂(volume.prod volume)) =
        ∫ ξ : Vec3, rPerpSq ξ * ‖waveFourier ψ ξ‖ ^ 2 :=
      (joined_integral hDi).2
    rw [he, hFD]
  refine ⟨G, hGm, hG0, hGi, hGM, hGi2, hGD, ?_, ?_⟩
  · intro x _ z
    rw [wave_density_correlation]
    exact axial_marginal_correlation F hFm hFi G hGm hGi (fun _ => rfl) x z
  · intro f g hf hg hf4 hg4
    have hm : Measurable (rootSpectrum G) := by
      unfold rootSpectrum
      fun_prop
    constructor
    · exact cone_correlation_bound (rootSpectrum G) G hm hGm f g hf hg hf4 hg4
    · have h := cone_correlation_bound G (rootSpectrum G) hGm hm g f hg hf hg4 hf4
      rw [mul_comm (∫ r : Vec2, ‖g r‖ ^ 4) (∫ r : Vec2, ‖f r‖ ^ 4)] at h
      exact h

private lemma inverse_real_spectrum (A : Vec2 → ℝ) (hm : Measurable A)
    (hi : Integrable (fun ξ : Vec2 => A ξ ^ 2) volume) :
    ∃ f : Lp (α := Vec2) ℂ 2 volume,
      ∀ᵐ ξ : Vec2 ∂volume,
        (FourierTransform.fourier f : Vec2 → ℂ) ξ = (A ξ : ℂ) := by
  let B : Vec2 → ℂ := fun ξ => (A ξ : ℂ)
  have hBm : Measurable B := Complex.continuous_ofReal.measurable.comp hm
  have hB : MemLp B 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm hBm.aestronglyMeasurable).2
    simpa only [B, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hi
  let e := Lp.fourierTransformₗᵢ Vec2 ℂ
  refine ⟨e.symm (hB.toLp B), ?_⟩
  change (e (e.symm (hB.toLp B)) : Vec2 → ℂ) =ᵐ[volume] B
  rw [e.apply_symm_apply]
  exact hB.coeFn_toLp

private lemma transverse_plancherel (g : Lp (α := Vec2) ℂ 2 volume) :
    (∫ r : Vec2, ‖(g : Vec2 → ℂ) r‖ ^ 2) =
      ∫ ξ : Vec2, ‖(FourierTransform.fourier g : Vec2 → ℂ) ξ‖ ^ 2 := by
  have h := Lp.inner_fourier_eq g g
  have hs (z : ℂ) : inner ℂ z z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    first
    | rfl
    | exact (Complex.ofReal_pow ‖z‖ 2).symm
  rw [L2.inner_def, L2.inner_def] at h
  simp only [hs, integral_complex_ofReal] at h
  exact Complex.ofReal_injective h.symm

private lemma rootSpectrum_sq (G : Vec2 → ℝ) (ξ : Vec2) :
    rootSpectrum G ξ ^ 2 = 2 * Real.pi * ‖ξ‖ * G ξ ^ 2 := by
  unfold rootSpectrum
  rw [mul_pow, Real.sq_sqrt (by positivity)]

private lemma rootSpectrum_integrable (G : Vec2 → ℝ) (hm : Measurable G)
    (hi : Integrable (fun ξ : Vec2 => G ξ ^ 2) volume)
    (hi2 : Integrable (fun ξ : Vec2 => ‖ξ‖ ^ 2 * G ξ ^ 2) volume) :
    Integrable (fun ξ : Vec2 => rootSpectrum G ξ ^ 2) volume := by
  have hm' : Measurable (fun ξ : Vec2 => rootSpectrum G ξ ^ 2) := by
    unfold rootSpectrum
    fun_prop
  refine ((hi.add hi2).const_mul (2 * Real.pi)).mono'
    hm'.aestronglyMeasurable ?_
  filter_upwards with ξ
  rw [Real.norm_of_nonneg (sq_nonneg _), rootSpectrum_sq]
  change 2 * Real.pi * ‖ξ‖ * G ξ ^ 2 ≤
    2 * Real.pi * (G ξ ^ 2 + ‖ξ‖ ^ 2 * G ξ ^ 2)
  rw [mul_assoc (2 * Real.pi)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hn : ‖ξ‖ ≤ 1 + ‖ξ‖ ^ 2 := by
    nlinarith [sq_nonneg (‖ξ‖ - 1)]
  simpa only [add_mul, one_mul] using
    mul_le_mul_of_nonneg_right hn (sq_nonneg (G ξ))

private lemma root_frequency_triangle (x ξ : Vec2) :
    Real.sqrt ‖x‖ ≤ Real.sqrt (2 * Real.pi * ‖ξ‖) +
      Real.sqrt (2 * Real.pi * ‖ξ - (2 * Real.pi)⁻¹ • x‖) := by
  have hn := norm_sub_le ξ (ξ - (2 * Real.pi)⁻¹ • x)
  rw [sub_sub_cancel] at hn
  have he : ‖x‖ = 2 * Real.pi * ‖(2 * Real.pi)⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
  have h : ‖x‖ ≤ 2 * Real.pi * ‖ξ‖ +
      2 * Real.pi * ‖ξ - (2 * Real.pi)⁻¹ • x‖ := by
    rw [← mul_add]
    exact he.le.trans (mul_le_mul_of_nonneg_left hn (by positivity))
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (norm_nonneg _), add_sq,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  exact h.trans (by
    have hp : 0 ≤ 2 * Real.sqrt (2 * Real.pi * ‖ξ‖) *
        Real.sqrt (2 * Real.pi * ‖ξ - (2 * Real.pi)⁻¹ • x‖) := by positivity
    linarith)

private lemma weighted_correlation_le (G : Vec2 → ℝ) (hG : ∀ ξ, 0 ≤ G ξ)
    {C : ℝ} (hU : CorrelationBound (rootSpectrum G) G C)
    (hV : CorrelationBound G (rootSpectrum G) C) (x : Vec2) :
    Real.sqrt ‖x‖ * spectralCorrelation G G x ≤
      spectralCorrelation (rootSpectrum G) G x +
        spectralCorrelation G (rootSpectrum G) x := by
  unfold spectralCorrelation
  rw [← integral_const_mul, ← integral_add (hU.1 x) (hV.1 x)]
  have hp (ξ : Vec2) :
      Real.sqrt ‖x‖ * (G ξ * G (ξ - (2 * Real.pi)⁻¹ • x)) ≤
        rootSpectrum G ξ * G (ξ - (2 * Real.pi)⁻¹ • x) +
          G ξ * rootSpectrum G (ξ - (2 * Real.pi)⁻¹ • x) := by
    calc
      _ ≤ (Real.sqrt (2 * Real.pi * ‖ξ‖) +
          Real.sqrt (2 * Real.pi * ‖ξ - (2 * Real.pi)⁻¹ • x‖)) *
            (G ξ * G (ξ - (2 * Real.pi)⁻¹ • x)) :=
        mul_le_mul_of_nonneg_right (root_frequency_triangle x ξ)
          (mul_nonneg (hG _) (hG _))
      _ = _ := by unfold rootSpectrum; ring
  by_cases hi : Integrable (fun ξ : Vec2 =>
      Real.sqrt ‖x‖ * (G ξ * G (ξ - (2 * Real.pi)⁻¹ • x))) volume
  · exact integral_mono hi ((hU.1 x).add (hV.1 x)) hp
  · rw [integral_undef hi]
    exact integral_nonneg fun ξ =>
      le_trans (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (hG _) (hG _))) (hp ξ)

private lemma transverse_factorization (ψ : H1State3D) :
    ∃ f g : Lp (α := Vec2) ℂ 2 volume,
      Integrable
        (fun ξ : Vec2 => ‖ξ‖ * ‖(FourierTransform.fourier f : Vec2 → ℂ) ξ‖ ^ 2)
        volume ∧
      2 * Real.pi *
        (∫ ξ : Vec2, ‖ξ‖ * ‖(FourierTransform.fourier f : Vec2 → ℂ) ξ‖ ^ 2) =
          gradPerpNormSq ψ ∧
      Integrable
        (fun ξ : Vec2 => ‖ξ‖ ^ 2 * ‖(FourierTransform.fourier g : Vec2 → ℂ) ξ‖ ^ 2)
        volume ∧
      (∫ r : Vec2, ‖(g : Vec2 → ℂ) r‖ ^ 2) = mass ψ ∧
      (2 * Real.pi) ^ 2 *
        (∫ ξ : Vec2, ‖ξ‖ ^ 2 * ‖(FourierTransform.fourier g : Vec2 → ℂ) ξ‖ ^ 2) =
          gradPerpNormSq ψ ∧
      (MemLp (f : Vec2 → ℂ) 4 volume → MemLp (g : Vec2 → ℂ) 4 volume →
        ∃ B : Vec2 → ℝ, Measurable B ∧ Integrable B volume ∧
          (∀ x, 0 ≤ B x) ∧
          (∀ x : Vec2, x ≠ 0 → ∀ z : ℝ,
            ‖x‖ * ‖rhoHat ψ (joinCoordinates (x, z))‖ ^ 2 ≤ B x) ∧
          (∫ x : Vec2, B x) ≤ (2 * Real.pi) ^ 2 *
            (4 * Real.sqrt ((∫ r : Vec2, ‖(f : Vec2 → ℂ) r‖ ^ 4) *
              (∫ r : Vec2, ‖(g : Vec2 → ℂ) r‖ ^ 4)))) := by
  obtain ⟨G, hGm, hG0, hGi, hGM, hGi2, hGD, hρ, hcorr⟩ :=
    transverse_spectrum ψ
  have hFm : Measurable (rootSpectrum G) := by
    unfold rootSpectrum
    fun_prop
  obtain ⟨f, hf⟩ := inverse_real_spectrum (rootSpectrum G) hFm
    (rootSpectrum_integrable G hGm hGi hGi2)
  obtain ⟨g, hg⟩ := inverse_real_spectrum G hGm hGi
  have hgsq : ∀ᵐ ξ : Vec2 ∂volume,
      ‖(FourierTransform.fourier g : Vec2 → ℂ) ξ‖ ^ 2 = G ξ ^ 2 := by
    filter_upwards [hg] with ξ hξ
    rw [hξ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hge : (fun ξ : Vec2 =>
      ‖ξ‖ ^ 2 * ‖(FourierTransform.fourier g : Vec2 → ℂ) ξ‖ ^ 2) =ᵐ[volume]
      (fun ξ : Vec2 => ‖ξ‖ ^ 2 * G ξ ^ 2) := by
    filter_upwards [hgsq] with ξ hξ
    rw [hξ]
  have hfe : (fun ξ : Vec2 =>
      ‖ξ‖ * ‖(FourierTransform.fourier f : Vec2 → ℂ) ξ‖ ^ 2) =ᵐ[volume]
      (fun ξ : Vec2 => 2 * Real.pi * (‖ξ‖ ^ 2 * G ξ ^ 2)) := by
    filter_upwards [hf] with ξ hξ
    rw [hξ, Complex.norm_real, Real.norm_eq_abs, sq_abs, rootSpectrum_sq]
    ring
  refine ⟨f, g, (hGi2.const_mul (2 * Real.pi)).congr hfe.symm, ?_,
    hGi2.congr hge.symm, ?_, ?_, ?_⟩
  · rw [integral_congr_ae hfe, integral_const_mul, ← hGD]
    ring
  · rw [transverse_plancherel, integral_congr_ae hgsq, hGM]
  · rw [integral_congr_ae hge, hGD]
  · intro hf4 hg4
    obtain ⟨hU, hV⟩ := hcorr f g hf hg hf4 hg4
    let U := spectralCorrelation (rootSpectrum G) G
    let V := spectralCorrelation G (rootSpectrum G)
    let B : Vec2 → ℝ := fun x => 2 * (U x ^ 2 + V x ^ 2)
    have hUm : Measurable U := hU.2.1
    have hVm : Measurable V := hV.2.1
    have hUi : Integrable (fun x => U x ^ 2) volume := hU.2.2.1
    have hVi : Integrable (fun x => V x ^ 2) volume := hV.2.2.1
    have hBm : Measurable B := by
      unfold B
      fun_prop
    refine ⟨B, hBm, (hUi.add hVi).const_mul 2, ?_, ?_, ?_⟩
    · intro x
      unfold B
      positivity
    · intro x hx z
      have h : Real.sqrt ‖x‖ * ‖rhoHat ψ (joinCoordinates (x, z))‖ ≤
          U x + V x :=
        (mul_le_mul_of_nonneg_left (hρ x hx z) (Real.sqrt_nonneg _)).trans
          (weighted_correlation_le G hG0 hU hV x)
      calc
        _ = (Real.sqrt ‖x‖ * ‖rhoHat ψ (joinCoordinates (x, z))‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
        _ ≤ (U x + V x) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
        _ ≤ B x := by
          unfold B
          nlinarith only [sq_nonneg (U x - V x)]
    · unfold B
      rw [integral_const_mul, integral_add hUi hVi]
      have hu := hU.2.2.2
      have hv := hV.2.2.2
      unfold U V
      linarith only [hu, hv]

private lemma transverse_constant {Q M D : ℝ}
    (hQ : 0 < Q) (hM : 0 ≤ M) (hD : 0 ≤ D) :
    4 * Real.sqrt ((1 / Real.pi * D ^ 2) * (2 / Q * M * D)) =
      constC2D Q * Real.sqrt M * D ^ ((3 : ℝ) / 2) := by
  have h3 : D ^ ((3 : ℝ) / 2) = D * Real.sqrt D := by
    have h : D ^ ((3 : ℝ) / 2) = Real.sqrt D ^ 3 := by
      simpa using half_nat_power hD 3
    rw [h, pow_succ, Real.sq_sqrt hD]
  rw [h3]
  unfold constC2D
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  simp only [mul_pow, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2),
    Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt hQ.le, Real.sq_sqrt hM,
    Real.sq_sqrt hD]
  ring

private lemma transverse_envelope {Q : ℝ} (hQ : 0 < Q)
    (hHLS : LiebHLS2D) (hW : Weinstein2D Q) (ψ : H1State3D) :
    ∃ B : Vec2 → ℝ, Measurable B ∧ Integrable B volume ∧
      (∀ x, 0 ≤ B x) ∧
      (∀ x : Vec2, x ≠ 0 → ∀ z : ℝ,
        ‖x‖ * ‖rhoHat ψ (joinCoordinates (x, z))‖ ^ 2 ≤ B x) ∧
      (∫ x : Vec2, B x) ≤ (2 * Real.pi) ^ 2 *
        (constC2D Q * Real.sqrt (mass ψ) * (gradPerpNormSq ψ) ^ ((3 : ℝ) / 2)) := by
  obtain ⟨f, g, hfi, hfe, hgi, hgm, hge, hfg⟩ := transverse_factorization ψ
  obtain ⟨hf4, hf⟩ := hHLS f hfi
  obtain ⟨hg4, hg⟩ := hW g hgi
  rw [hfe] at hf
  rw [hgm, hge] at hg
  obtain ⟨B, hBm, hBi, hB0, hBp, hB⟩ := hfg hf4 hg4
  refine ⟨B, hBm, hBi, hB0, hBp, hB.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← transverse_constant hQ (mass_nonneg ψ) (gradPerpNormSq_nonneg ψ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.sqrt_le_sqrt
  exact mul_le_mul hf hg (integral_nonneg fun _ => by positivity) (by positivity)

private lemma cone_projection {Q : ℝ} (hQ : 0 < Q)
    (hHLS : LiebHLS2D) (hW : Weinstein2D Q)
    (w : ℝ → ℝ) (hw : Measurable w)
    (hw0 : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w u)
    (hwi : Integrable (fun t : ℝ => w (t ^ 2 / (1 + t ^ 2))) volume)
    (ψ : H1State3D) :
    Integrable (fun k : Vec3 => w (kHatZSq k) * ‖rhoHat ψ k‖ ^ 2) volume ∧
    ((∫ k : Vec3, w (kHatZSq k) * ‖rhoHat ψ k‖ ^ 2) / (2 * Real.pi) ^ 3) ≤
      coneWeight w * constC2D Q * Real.sqrt (mass ψ) *
        (gradPerpNormSq ψ) ^ ((3 : ℝ) / 2) := by
  obtain ⟨B, hBm, hBi, hB0, hBp, hB⟩ := transverse_envelope hQ hHLS hW ψ
  let v : ℝ → ℝ := fun t => w (t ^ 2 / (1 + t ^ 2))
  have hv : Measurable v := by
    unfold v
    fun_prop
  have hv0 : ∀ t, 0 ≤ v t := fun t => hw0 _ (ratio_mem t)
  have hvI : 0 ≤ ∫ t : ℝ, v t := integral_nonneg hv0
  let J : Vec2 × ℝ → ℝ := fun p => v (p.2 / ‖p.1‖) / ‖p.1‖ * B p.1
  have hJm : Measurable J := by
    unfold J
    fun_prop
  have hJ0 : ∀ p, 0 ≤ J p := by
    intro p
    exact mul_nonneg (div_nonneg (hv0 _) (norm_nonneg _)) (hB0 _)
  have hne : ∀ᵐ x : Vec2 ∂volume, x ≠ 0 := by
    simp [ae_iff]
  have hslice : ∀ᵐ x : Vec2 ∂volume,
      Integrable (fun z : ℝ => J (x, z)) volume ∧
      (∫ z : ℝ, J (x, z)) = (∫ t : ℝ, v t) * B x := by
    filter_upwards [hne] with x hx
    obtain ⟨hi, he⟩ := normalized_dilation v hwi hv0 (norm_pos_iff.mpr hx)
    constructor
    · exact hi.mul_const (B x)
    · dsimp [J]
      rw [integral_mul_const, he]
  have hJi : Integrable J (volume.prod volume) := by
    refine (integrable_prod_iff hJm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact hslice.mono fun _ h => h.1
    · refine (hBi.const_mul (∫ t : ℝ, v t)).congr ?_
      filter_upwards [hslice] with x hx
      change (∫ t : ℝ, v t) * B x = ∫ z : ℝ, ‖J (x, z)‖
      rw [← hx.2]
      exact integral_congr_ae (Eventually.of_forall fun z =>
        (Real.norm_of_nonneg (hJ0 (x, z))).symm)
  have hJe :
      (∫ p : Vec2 × ℝ, J p ∂(volume.prod volume)) =
        (∫ t : ℝ, v t) * ∫ x : Vec2, B x := by
    rw [integral_prod _ hJi, ← integral_const_mul]
    exact integral_congr_ae (hslice.mono fun _ h => h.2)
  let F : Vec3 → ℝ := fun k => w (kHatZSq k) * ‖rhoHat ψ k‖ ^ 2
  have hFm : AEStronglyMeasurable F volume :=
    (hw.comp measurable_kHatZSq).aestronglyMeasurable.mul
      (plancherel3_rho ψ).1.aestronglyMeasurable
  have hj := joinCoordinates_preserving
  have hFmap : AEStronglyMeasurable F
      (Measure.map joinCoordinates (volume.prod volume)) := by
    rw [hj.map_eq]
    exact hFm
  have hnp : ∀ᵐ p : Vec2 × ℝ ∂(volume.prod volume), p.1 ≠ 0 := by
    rw [ae_iff]
    have he : {p : Vec2 × ℝ | ¬p.1 ≠ 0} = ({0} : Set Vec2) ×ˢ (Set.univ : Set ℝ) := by
      ext p
      simp
    rw [he, Measure.prod_prod]
    simp
  have hle : ∀ᵐ p : Vec2 × ℝ ∂(volume.prod volume), F (joinCoordinates p) ≤ J p := by
    filter_upwards [hnp] with p hp
    have hn : 0 < ‖p.1‖ := norm_pos_iff.mpr hp
    change w (kHatZSq (joinCoordinates (p.1, p.2))) *
      ‖rhoHat ψ (joinCoordinates (p.1, p.2))‖ ^ 2 ≤
      v (p.2 / ‖p.1‖) / ‖p.1‖ * B p.1
    rw [joinCoordinates_direction p.1 hp p.2]
    calc
      _ = v (p.2 / ‖p.1‖) / ‖p.1‖ *
          (‖p.1‖ * ‖rhoHat ψ (joinCoordinates (p.1, p.2))‖ ^ 2) := by
        dsimp [v]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hBp p.1 hp p.2)
        (div_nonneg (hv0 _) hn.le)
  have hFi' : Integrable (F ∘ joinCoordinates) (volume.prod volume) := by
    refine hJi.mono' (hFm.comp_quasiMeasurePreserving hj.quasiMeasurePreserving) ?_
    filter_upwards [hle] with p hp
    have h0 : 0 ≤ F (joinCoordinates p) :=
      mul_nonneg (hw0 _ (direction_mem _)) (sq_nonneg _)
    simpa only [Function.comp_apply, Real.norm_of_nonneg h0] using hp
  have hFi : Integrable F volume := by
    rw [← hj.map_eq]
    exact (integrable_map_measure hFmap hj.measurable.aemeasurable).2 hFi'
  have hbound : (∫ k : Vec3, F k) ≤ (∫ t : ℝ, v t) * ∫ x : Vec2, B x := by
    rw [← hJe, ← hj.map_eq, integral_map hj.measurable.aemeasurable hFmap]
    exact integral_mono_ae hFi' hJi hle
  have hwE : coneWeight w = (∫ t : ℝ, v t) / (2 * Real.pi) := by
    unfold coneWeight v
    simp only [div_eq_mul_inv, integral_mul_const]
  refine ⟨hFi, ?_⟩
  change (∫ k : Vec3, F k) / (2 * Real.pi) ^ 3 ≤ _
  rw [hwE]
  calc
    _ ≤ ((∫ t : ℝ, v t) * ((2 * Real.pi) ^ 2 *
        (constC2D Q * Real.sqrt (mass ψ) * (gradPerpNormSq ψ) ^ ((3 : ℝ) / 2)))) /
          (2 * Real.pi) ^ 3 :=
      div_le_div_of_nonneg_right
        (hbound.trans (mul_le_mul_of_nonneg_left hB hvI)) (by positivity)
    _ = _ := by
      field_simp

private lemma truncated_weight_integrable {η : ℝ} (hη : η < 1) :
    Integrable (fun t : ℝ => max (η - t ^ 2 / (1 + t ^ 2)) 0) volume := by
  have hi : Integrable
      (fun t : ℝ => (1 - t ^ 2 / (1 + t ^ 2)) / (2 * Real.pi)) volume := by
    by_contra h
    have he := coneWeight_one_sub
    unfold coneWeight at he
    rw [integral_undef h] at he
    norm_num at he
  have hm : Measurable (fun t : ℝ => max (η - t ^ 2 / (1 + t ^ 2)) 0) := by
    fun_prop
  refine (hi.mul_const (2 * Real.pi)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (le_max_right _ _), div_mul_cancel₀ _ (by positivity)]
  exact max_le (sub_le_sub_right hη.le _) (sub_nonneg.mpr (ratio_mem t).2)

theorem lemma_0_a_axial_cone_proof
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
      (fun η : ℝ => η ^ ((7 : ℝ) / 2)) := by
  refine ⟨cone_projection hQ2D hHLS hW2D, coneWeight_one_sub, ?_,
    coneWeightEta_asymptotic⟩
  intro η h0 h1
  refine ⟨coneWeight_eta_eq h0 h1, ?_⟩
  intro ψ
  obtain ⟨hi, hb⟩ := cone_projection hQ2D hHLS hW2D
    (fun u => max (η - u) 0) (by fun_prop)
    (fun _ _ => le_max_right _ _) (truncated_weight_integrable h1) ψ
  rw [coneWeight_eta_eq h0 h1] at hb
  refine le_trans ?_ hb
  unfold coneFunctional
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases h : Integrable (fun k : Vec3 => (η - kHatZSq k) * ‖rhoHat ψ k‖ ^ 2) volume
  · exact integral_mono h hi fun k =>
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · rw [integral_undef h]
    exact integral_nonneg fun k => mul_nonneg (le_max_right _ _) (sq_nonneg _)

private def RegularKernel (K : ℝ → ℝ → ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → ∀ u ∈ Set.Icc (0 : ℝ) 1,
    ContinuousAt (fun p : ℝ × ℝ => K p.1 p.2) (s, u)

private noncomputable def kernelIntegral (ψ : H1State3D) (K : ℝ → ℝ → ℝ)
    (s : ℝ) : ℝ :=
  ∫ k : Vec3, K s (kHatZSq k) * ‖rhoHat ψ k‖ ^ 2

private lemma kernel_measurable {K : ℝ → ℝ → ℝ} (hK : RegularKernel K)
    (ψ : H1State3D) {s : ℝ} (hs : 0 < s) :
    AEStronglyMeasurable (fun k : Vec3 => K s (kHatZSq k) * ‖rhoHat ψ k‖ ^ 2)
      volume := by
  let U : Vec3 → Set.Icc (0 : ℝ) 1 := fun k => ⟨kHatZSq k, direction_mem k⟩
  have hU : Measurable U := measurable_kHatZSq.subtype_mk
  have hc : Continuous (fun u : Set.Icc (0 : ℝ) 1 => K s u.val) := by
    rw [continuous_iff_continuousAt]
    intro u
    have hp : ContinuousAt (fun v : Set.Icc (0 : ℝ) 1 => (s, v.val)) u := by
      fun_prop
    have ht := (hK s hs u.val u.property).tendsto.comp hp.tendsto
    exact ht
  exact (hc.measurable.comp hU).aestronglyMeasurable.mul
    (plancherel3_rho ψ).1.aestronglyMeasurable

private lemma kernel_bound {K : ℝ → ℝ → ℝ} (hK : RegularKernel K)
    {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, ∀ t ∈ Set.Icc (s / 2) (s + 1), ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖K t u‖ ≤ C := by
  have hc : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2)
      (Set.Icc (s / 2) (s + 1) ×ˢ Set.Icc (0 : ℝ) 1) := by
    intro p hp
    exact (hK p.1 (by linarith [hp.1.1]) p.2 hp.2).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  exact ⟨C, fun t ht u hu => hC (t, u) ⟨ht, hu⟩⟩

private lemma kernel_integrable {K : ℝ → ℝ → ℝ} (hK : RegularKernel K)
    (ψ : H1State3D) {s : ℝ} (hs : 0 < s) :
    Integrable (fun k : Vec3 => K s (kHatZSq k) * ‖rhoHat ψ k‖ ^ 2)
      volume := by
  obtain ⟨C, hC⟩ := kernel_bound hK hs
  refine ((plancherel3_rho ψ).1.const_mul C).mono'
    (kernel_measurable hK ψ hs) ?_
  filter_upwards with k
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right
    (hC s ⟨by linarith, by linarith⟩ _ (direction_mem k)) (sq_nonneg _)

private lemma kernel_hasDerivAt {K L : ℝ → ℝ → ℝ}
    (hK : RegularKernel K) (hL : RegularKernel L)
    (hd : ∀ s : ℝ, 0 < s → ∀ u ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun t => K t u) (L s u) s)
    (ψ : H1State3D) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (kernelIntegral ψ K) (kernelIntegral ψ L s) s := by
  obtain ⟨C, hC⟩ := kernel_bound hL hs
  have hI : Set.Icc (s / 2) (s + 1) ∈ 𝓝 s :=
    Icc_mem_nhds (by linarith) (by linarith)
  have hmeas : ∀ᶠ t in 𝓝 s, AEStronglyMeasurable
      (fun k : Vec3 => K t (kHatZSq k) * ‖rhoHat ψ k‖ ^ 2) volume := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact kernel_measurable hK ψ ht
  have hbound : ∀ᵐ k : Vec3 ∂volume, ∀ t ∈ Set.Icc (s / 2) (s + 1),
      ‖L t (kHatZSq k) * ‖rhoHat ψ k‖ ^ 2‖ ≤ C * ‖rhoHat ψ k‖ ^ 2 := by
    filter_upwards with k
    intro t ht
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hC t ht _ (direction_mem k)) (sq_nonneg _)
  have hdiff : ∀ᵐ k : Vec3 ∂volume, ∀ t ∈ Set.Icc (s / 2) (s + 1),
      HasDerivAt (fun r => K r (kHatZSq k) * ‖rhoHat ψ k‖ ^ 2)
        (L t (kHatZSq k) * ‖rhoHat ψ k‖ ^ 2) t := by
    filter_upwards with k
    intro t ht
    exact (hd t (by linarith [ht.1]) _ (direction_mem k)).mul_const _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t (k : Vec3) => K t (kHatZSq k) * ‖rhoHat ψ k‖ ^ 2)
    (F' := fun t (k : Vec3) => L t (kHatZSq k) * ‖rhoHat ψ k‖ ^ 2)
    hI hmeas (kernel_integrable hK ψ hs) (kernel_measurable hL ψ hs)
    hbound ((plancherel3_rho ψ).1.const_mul C) hdiff).2

private noncomputable def shearK0 (s u : ℝ) : ℝ :=
  s * u / (1 - u + s * u) - 1 / 3

private noncomputable def shearK1 (s u : ℝ) : ℝ :=
  (1 - u) * u / (1 - u + s * u) ^ 2

private noncomputable def shearK2 (s u : ℝ) : ℝ :=
  -2 * (1 - u) * u ^ 2 / (1 - u + s * u) ^ 3

private noncomputable def shearK3 (s u : ℝ) : ℝ :=
  6 * (1 - u) * u ^ 3 / (1 - u + s * u) ^ 4

private lemma shear_den_pos {s u : ℝ} (hs : 0 < s) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 - u + s * u := by
  rcases hu.1.eq_or_lt with h | h
  · rw [← h]
    norm_num
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hu.2) (mul_pos hs h)

private lemma regular_shearK0 : RegularKernel shearK0 := by
  intro s hs u hu
  have hn := (shear_den_pos hs hu).ne'
  unfold shearK0
  fun_prop (disch := exact hn)

private lemma regular_shearK1 : RegularKernel shearK1 := by
  intro s hs u hu
  have hn := (shear_den_pos hs hu).ne'
  unfold shearK1
  fun_prop (disch := exact pow_ne_zero _ hn)

private lemma regular_shearK2 : RegularKernel shearK2 := by
  intro s hs u hu
  have hn := (shear_den_pos hs hu).ne'
  unfold shearK2
  fun_prop (disch := exact pow_ne_zero _ hn)

private lemma regular_shearK3 : RegularKernel shearK3 := by
  intro s hs u hu
  have hn := (shear_den_pos hs hu).ne'
  unfold shearK3
  fun_prop (disch := exact pow_ne_zero _ hn)

private lemma shearK0_deriv (s : ℝ) (hs : 0 < s) (u : ℝ)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun t => shearK0 t u) (shearK1 s u) s := by
  have hn := (shear_den_pos hs hu).ne'
  have h := (hasDerivAt_id' s).mul_const u
  have hd := h.const_add (1 - u)
  unfold shearK0 shearK1
  convert (h.div hd hn).sub_const (1 / 3 : ℝ) using 1
  ring

private lemma shearK1_deriv (s : ℝ) (hs : 0 < s) (u : ℝ)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun t => shearK1 t u) (shearK2 s u) s := by
  have hn := (shear_den_pos hs hu).ne'
  have hd := ((hasDerivAt_id' s).mul_const u).const_add (1 - u)
  unfold shearK1 shearK2
  convert (hasDerivAt_const s ((1 - u) * u)).div
    (hd.pow 2) (pow_ne_zero 2 hn) using 1 <;> try rfl
  simp only [Pi.pow_apply]
  apply (div_eq_div_iff (pow_ne_zero 3 hn)
    (pow_ne_zero 2 (pow_ne_zero 2 hn))).2
  ring

private lemma shearK2_deriv (s : ℝ) (hs : 0 < s) (u : ℝ)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun t => shearK2 t u) (shearK3 s u) s := by
  have hn := (shear_den_pos hs hu).ne'
  have hd := ((hasDerivAt_id' s).mul_const u).const_add (1 - u)
  unfold shearK2 shearK3
  convert (hasDerivAt_const s (-2 * (1 - u) * u ^ 2)).div
    (hd.pow 3) (pow_ne_zero 3 hn) using 1 <;> try rfl
  simp only [Pi.pow_apply]
  apply (div_eq_div_iff (pow_ne_zero 4 hn)
    (pow_ne_zero 2 (pow_ne_zero 3 hn))).2
  ring

private lemma shear_kernel_contDiff (ψ : H1State3D) :
    ContDiffOn ℝ 2 (kernelIntegral ψ shearK0) (Set.Ioi 0) := by
  have d0 : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (kernelIntegral ψ shearK0) (kernelIntegral ψ shearK1 s) s :=
    fun _ hs => kernel_hasDerivAt regular_shearK0 regular_shearK1 shearK0_deriv ψ hs
  have d1 : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (kernelIntegral ψ shearK1) (kernelIntegral ψ shearK2 s) s :=
    fun _ hs => kernel_hasDerivAt regular_shearK1 regular_shearK2 shearK1_deriv ψ hs
  have d2 : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (kernelIntegral ψ shearK2) (kernelIntegral ψ shearK3 s) s :=
    fun _ hs => kernel_hasDerivAt regular_shearK2 regular_shearK3 shearK2_deriv ψ hs
  have h0 : DifferentiableOn ℝ (kernelIntegral ψ shearK0) (Set.Ioi 0) :=
    fun s hs => (d0 s hs).differentiableAt.differentiableWithinAt
  have h1 : DifferentiableOn ℝ (kernelIntegral ψ shearK1) (Set.Ioi 0) :=
    fun s hs => (d1 s hs).differentiableAt.differentiableWithinAt
  have h2 : ContinuousOn (kernelIntegral ψ shearK2) (Set.Ioi 0) :=
    fun s hs => (d2 s hs).continuousAt.continuousWithinAt
  have hc0 : ContDiffOn ℝ 0 (deriv (kernelIntegral ψ shearK1)) (Set.Ioi 0) := by
    rw [contDiffOn_zero]
    exact h2.congr fun s hs => (d1 s hs).deriv
  have hc1 : ContDiffOn ℝ (0 + 1) (kernelIntegral ψ shearK1) (Set.Ioi 0) := by
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    first
    | exact ⟨h1, by simp, hc0⟩
    | exact ⟨h1, hc0⟩
  have hc1' : ContDiffOn ℝ 1 (deriv (kernelIntegral ψ shearK0)) (Set.Ioi 0) := by
    have hc : ContDiffOn ℝ 1 (kernelIntegral ψ shearK1) (Set.Ioi 0) := by
      simpa using hc1
    exact hc.congr fun s hs => (d0 s hs).deriv
  have hc2 : ContDiffOn ℝ (1 + 1) (kernelIntegral ψ shearK0) (Set.Ioi 0) := by
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    first
    | exact ⟨h0, by simp, hc1'⟩
    | exact ⟨h0, hc1'⟩
  simpa only [one_add_one_eq_two] using hc2

private lemma shearK1_at_one (k : Vec3) :
    shearK1 1 (kHatZSq k) = kHatPerpSq k * kHatZSq k := by
  by_cases hk : k = 0
  · subst k
    simp [shearK1, kHatPerpSq, kHatZSq, rSq]
  · rw [kHatPerpSq_eq_one_sub hk]
    unfold shearK1
    rw [one_mul, sub_add_cancel]
    simp

private lemma shear_integrable (ψ : H1State3D) :
    Integrable (fun k : Vec3 => kHatPerpSq k * kHatZSq k * ‖rhoHat ψ k‖ ^ 2)
      volume := by
  refine (kernel_integrable regular_shearK1 ψ one_pos).congr ?_
  filter_upwards with k
  rw [shearK1_at_one]

private lemma shear_integral_pos {ψ : H1State3D} (hm : 0 < mass ψ) :
    0 < ∫ k : Vec3, kHatPerpSq k * kHatZSq k * ‖rhoHat ψ k‖ ^ 2 := by
  have h0 : ∀ k : Vec3, 0 ≤ kHatPerpSq k * kHatZSq k * ‖rhoHat ψ k‖ ^ 2 :=
    fun k => mul_nonneg (mul_nonneg (kHatPerpSq_nonneg k) (kHatZSq_nonneg k))
      (sq_nonneg _)
  apply lt_of_le_of_ne (integral_nonneg h0)
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg h0 (shear_integrable ψ)).mp he.symm
  have hr : (fun k : Vec3 => ‖rhoHat ψ k‖ ^ 2) =ᵐ[volume] 0 := by
    filter_upwards [hz, ae_kHatPerpSq_mul_kHatZSq_pos] with k hk hp
    change kHatPerpSq k * kHatZSq k * ‖rhoHat ψ k‖ ^ 2 = 0 at hk
    exact (mul_eq_zero.mp hk).resolve_left hp.ne'
  have he' : (∫ k : Vec3, ‖rhoHat ψ k‖ ^ 2) = 0 := by
    rw [integral_congr_ae hr]
    simp
  have hp := (plancherel3_rho ψ).2
  rw [he', zero_div] at hp
  exact (rhoL2Sq_pos_of_mass_pos hm).ne hp

private lemma shearRemainder_nonneg (P : PhysicalParams) (ψ : H1State3D) :
    0 ≤ shearRemainder P ψ := by
  unfold shearRemainder
  have hc := P.hCdd
  refine mul_nonneg (by positivity) (div_nonneg (integral_nonneg ?_) (by positivity))
  intro k
  exact mul_nonneg (mul_nonneg (kHatPerpSq_nonneg k) (kHatZSq_nonneg k))
    (sq_nonneg _)

private lemma shearRemainder_pos {P : PhysicalParams} {ψ : H1State3D}
    (hc : 0 < P.Cdd) (hm : 0 < mass ψ) :
    0 < shearRemainder P ψ := by
  unfold shearRemainder
  exact mul_pos (by positivity) (div_pos (shear_integral_pos hm) (by positivity))

private lemma shear_dipole_deriv (ψ : H1State3D) :
    HasDerivAt (fun s : ℝ => kernelIntegral ψ shearK0 (s ^ 3))
      (3 * (∫ k : Vec3, kHatPerpSq k * kHatZSq k * ‖rhoHat ψ k‖ ^ 2)) 1 := by
  have h := kernel_hasDerivAt regular_shearK0 regular_shearK1 shearK0_deriv ψ
    (one_pos : (0 : ℝ) < 1)
  have he : kernelIntegral ψ shearK1 1 =
      ∫ k : Vec3, kHatPerpSq k * kHatZSq k * ‖rhoHat ψ k‖ ^ 2 := by
    unfold kernelIntegral
    apply integral_congr_ae
    filter_upwards with k
    rw [shearK1_at_one]
  rw [he] at h
  let c : ℝ → ℝ := fun s => s ^ 3
  have hc : HasDerivAt c 3 1 := by
    convert (hasDerivAt_id' (1 : ℝ)).pow 3 using 1 <;>
      first | rfl | norm_num
  have h' : HasDerivAt (kernelIntegral ψ shearK0)
      (∫ k : Vec3, kHatPerpSq k * kHatZSq k * ‖rhoHat ψ k‖ ^ 2)
      (c 1) := by
    simpa only [c, one_pow] using h
  have hd := h'.comp 1 hc
  rw [mul_comm _ (3 : ℝ)] at hd
  exact hd

private lemma shear_regular_and_deriv
    (P : PhysicalParams) (V : TrapParams) (ψ : H1State3D) (hE : InEnergySpace V ψ) :
    ContDiffOn ℝ 2 (shearEnergy P V ψ) (Set.Ioi 0) ∧
    HasDerivAt (shearEnergy P V ψ)
      (-kineticPerp P ψ + 2 * kineticZ P ψ + trapPerp P V ψ - 2 * trapZ P V ψ +
       shearRemainder P ψ) 1 := by
  let B : ℝ → ℝ := fun s => kernelIntegral ψ shearK0 (s ^ 3)
  let E : ℝ → ℝ := fun s =>
    s⁻¹ * kineticPerp P ψ + s ^ 2 * kineticZ P ψ +
    s * trapPerp P V ψ + (s ^ 2)⁻¹ * trapZ P V ψ +
    contactEnergy P ψ + lhyEnergy P ψ +
    (P.Cdd / 2) * (B s / (2 * Real.pi) ^ 3)
  have heq : Set.EqOn (shearEnergy P V ψ) E (Set.Ioi 0) := by
    intro s hs
    exact shearEnergy_explicit P V ψ hE hs
  have hc : ContDiffOn ℝ 2 (fun s : ℝ => s ^ 3) (Set.Ioi 0) := by
    fun_prop
  have hmaps : Set.MapsTo (fun s : ℝ => s ^ 3) (Set.Ioi 0) (Set.Ioi 0) := by
    intro s hs
    change 0 < s at hs
    change 0 < s ^ 3
    positivity
  have hB : ContDiffOn ℝ 2 B (Set.Ioi 0) :=
    (shear_kernel_contDiff ψ).comp hc hmaps
  have hi : ContDiffOn ℝ 2 (fun s : ℝ => s) (Set.Ioi 0) := contDiffOn_id
  have hi' : ContDiffOn ℝ 2 (fun s : ℝ => s⁻¹) (Set.Ioi 0) :=
    hi.inv fun _ hs => ne_of_gt hs
  have hs2 : ContDiffOn ℝ 2 (fun s : ℝ => s ^ 2) (Set.Ioi 0) := hi.pow 2
  have hs2' : ContDiffOn ℝ 2 (fun s : ℝ => (s ^ 2)⁻¹) (Set.Ioi 0) :=
    hs2.inv fun _ hs => pow_ne_zero 2 (ne_of_gt hs)
  have hEc : ContDiffOn ℝ 2 E (Set.Ioi 0) := by
    unfold E
    exact ((((((hi'.mul contDiffOn_const).add (hs2.mul contDiffOn_const)).add
      (hi.mul contDiffOn_const)).add (hs2'.mul contDiffOn_const)).add
      contDiffOn_const).add contDiffOn_const).add
        (contDiffOn_const.mul (hB.div_const _))
  refine ⟨hEc.congr heq, ?_⟩
  have di := hasDerivAt_id' (1 : ℝ)
  have di' : HasDerivAt (fun s : ℝ => s⁻¹) (-1) 1 := by
    convert (hasDerivAt_const (1 : ℝ) (1 : ℝ)).div di one_ne_zero using 1
    · funext s
      exact (one_div s).symm
    · norm_num
  have ds : HasDerivAt (fun s : ℝ => s ^ 2) 2 1 := by
    convert di.pow 2 using 1 <;> first | rfl | norm_num
  have ds' : HasDerivAt (fun s : ℝ => (s ^ 2)⁻¹) (-2) 1 := by
    convert (hasDerivAt_const (1 : ℝ) (1 : ℝ)).div ds
      (by norm_num) using 1
    · funext s
      exact (one_div (s ^ 2)).symm
    · norm_num
  have dB : HasDerivAt B
      (3 * (∫ k : Vec3, kHatPerpSq k * kHatZSq k * ‖rhoHat ψ k‖ ^ 2)) 1 :=
    shear_dipole_deriv ψ
  have dE : HasDerivAt E
      (-kineticPerp P ψ + 2 * kineticZ P ψ + trapPerp P V ψ - 2 * trapZ P V ψ +
       shearRemainder P ψ) 1 := by
    have d := ((((((di'.mul_const (kineticPerp P ψ)).add
      (ds.mul_const (kineticZ P ψ))).add
      (di.mul_const (trapPerp P V ψ))).add
      (ds'.mul_const (trapZ P V ψ))).add_const
      (contactEnergy P ψ)).add_const (lhyEnergy P ψ)).add
      ((dB.div_const ((2 * Real.pi) ^ 3)).const_mul (P.Cdd / 2))
    unfold E
    convert d using 1
    unfold shearRemainder
    ring
  exact dE.congr_of_eventuallyEq
    (eventually_of_mem (Ioi_mem_nhds (one_pos : (0 : ℝ) < 1)) fun _ hs => heq hs)

theorem lemma_0_b_shear_virial_proof
    (P : PhysicalParams) (V : TrapParams) (ψ : H1State3D) (hE : InEnergySpace V ψ) :
    ContDiffOn ℝ 2 (shearEnergy P V ψ) (Set.Ioi 0) ∧
    HasDerivAt (shearEnergy P V ψ)
      (-kineticPerp P ψ + 2 * kineticZ P ψ + trapPerp P V ψ - 2 * trapZ P V ψ +
       shearRemainder P ψ) 1 ∧
    0 ≤ shearRemainder P ψ ∧
    (0 < P.Cdd → 0 < mass ψ → 0 < shearRemainder P ψ) ∧
    (IsShearStationary P V ψ →
      kineticPerp P ψ - 2 * kineticZ P ψ =
        trapPerp P V ψ - 2 * trapZ P V ψ + shearRemainder P ψ) := by
  obtain ⟨hc, hd⟩ := shear_regular_and_deriv P V ψ hE
  refine ⟨hc, hd, shearRemainder_nonneg P ψ, fun hC hm => shearRemainder_pos hC hm, ?_⟩
  intro hstat
  unfold IsShearStationary at hstat
  have he := hd.unique hstat
  linarith

end DipolarFluid
