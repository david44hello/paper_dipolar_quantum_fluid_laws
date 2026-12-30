-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DipolarFluid.Proofs.Lemma0
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic.LinearCombination

open scoped Classical
open Filter Topology MeasureTheory

@[expose] public section

namespace DipolarFluid

/-! ## Proofs of Theorem 4(a)--(c) -/

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

private lemma singular_form (p q b : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (he : p * q = b ^ 2) :
    (∀ x y : ℝ, 0 ≤ p * x ^ 2 + 2 * b * x * y + q * y ^ 2) ∧
    ∃ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧
      p * x ^ 2 + 2 * b * x * y + q * y ^ 2 = 0 := by
  by_cases h : p = 0
  · subst p
    have hb : b = 0 := by nlinarith [sq_nonneg b]
    subst b
    constructor
    · intro x y
      simpa using mul_nonneg hq (sq_nonneg y)
    · exact ⟨1, 0, Or.inl one_ne_zero, by ring⟩
  · have hp' : 0 < p := lt_of_le_of_ne hp (Ne.symm h)
    constructor
    · intro x y
      have hi : p * (p * x ^ 2 + 2 * b * x * y + q * y ^ 2) =
          (p * x + b * y) ^ 2 := by
        linear_combination y ^ 2 * he
      exact nonneg_of_mul_nonneg_right (hi.symm ▸ sq_nonneg (p * x + b * y)) hp'
    · refine ⟨-b, p, Or.inr h, ?_⟩
      linear_combination p * he

private lemma mass_den_pos {m n x y : ℝ} (hm : 0 < m) (hn : 0 < n)
    (h : x ≠ 0 ∨ y ≠ 0) : 0 < x ^ 2 * m + y ^ 2 * n := by
  rcases h with hx | hy
  · exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero hx) hm)
      (mul_nonneg (sq_nonneg y) hn.le)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg x) hm.le)
      (mul_pos (sq_pos_of_ne_zero hy) hn)

private lemma rayleigh_two (m n A B D : ℝ) (hm : 0 < m) (hn : 0 < n) :
    ∃ l u : ℝ, l ≤ u ∧
      l + u = A / m + D / n ∧
      l * u = (A * D - B ^ 2) / (m * n) ∧
      (∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 →
        l ≤ (x ^ 2 * A + 2 * x * y * B + y ^ 2 * D) /
          (x ^ 2 * m + y ^ 2 * n) ∧
        (x ^ 2 * A + 2 * x * y * B + y ^ 2 * D) /
          (x ^ 2 * m + y ^ 2 * n) ≤ u) ∧
      (∃ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧
        (x ^ 2 * A + 2 * x * y * B + y ^ 2 * D) /
          (x ^ 2 * m + y ^ 2 * n) = l) ∧
      (∃ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧
        (x ^ 2 * A + 2 * x * y * B + y ^ 2 * D) /
          (x ^ 2 * m + y ^ 2 * n) = u) := by
  let a := A / m
  let d := D / n
  let s := Real.sqrt ((a - d) ^ 2 + 4 * B ^ 2 / (m * n))
  let l := (a + d - s) / 2
  let u := (a + d + s) / 2
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hb : 0 ≤ 4 * B ^ 2 / (m * n) := by positivity
  have hs2 : s ^ 2 = (a - d) ^ 2 + 4 * B ^ 2 / (m * n) :=
    Real.sq_sqrt (by positivity)
  have hsa : a - d ≤ s := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < a - d + s by linarith)]
  have hsd : d - a ≤ s := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < d - a + s by linarith)]
  have hla : l ≤ a := by dsimp [l]; linarith
  have hld : l ≤ d := by dsimp [l]; linarith
  have hua : a ≤ u := by dsimp [u]; linarith
  have hud : d ≤ u := by dsimp [u]; linarith
  have hsum : l + u = a + d := by dsimp [l, u]; ring
  have hprod : l * u = a * d - B ^ 2 / (m * n) := by
    dsimp [l, u]
    linear_combination -hs2 / 4
  have hprod' : l * u = (A * D - B ^ 2) / (m * n) := by
    rw [hprod]
    dsimp [a, d]
    field_simp
    <;> ring
  have ha : a * m = A := div_mul_cancel₀ _ hm.ne'
  have hd : d * n = D := div_mul_cancel₀ _ hn.ne'
  have hroot (t : ℝ) (ht : t = l ∨ t = u) :
      (A - t * m) * (D - t * n) = B ^ 2 := by
    have hpol : t ^ 2 - (a + d) * t + a * d = B ^ 2 / (m * n) := by
      rcases ht with rfl | rfl
      · linear_combination -l * hsum - hprod
      · linear_combination -u * hsum - hprod
    have hmul := (eq_div_iff (mul_pos hm hn).ne').mp hpol
    calc
      (A - t * m) * (D - t * n) =
          (a * m - t * m) * (d * n - t * n) := by rw [ha, hd]
      _ = (t ^ 2 - (a + d) * t + a * d) * (m * n) := by ring
      _ = B ^ 2 := hmul
  have hlA : 0 ≤ A - l * m := by
    rw [← ha]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hla hm.le)
  have hlD : 0 ≤ D - l * n := by
    rw [← hd]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hld hn.le)
  have huA : 0 ≤ u * m - A := by
    rw [← ha]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hua hm.le)
  have huD : 0 ≤ u * n - D := by
    rw [← hd]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hud hn.le)
  obtain ⟨hl, xl, yl, hxl, hel⟩ :=
    singular_form _ _ B hlA hlD (hroot l (Or.inl rfl))
  have huRoot : (u * m - A) * (u * n - D) = (-B) ^ 2 := by
    linear_combination hroot u (Or.inr rfl)
  obtain ⟨hu, xu, yu, hxu, heu⟩ :=
    singular_form _ _ (-B) huA huD huRoot
  refine ⟨l, u, ?_, hsum, hprod', ?_, ?_, ?_⟩
  · dsimp [l, u]
    linarith
  · intro x y hxy
    have hden := mass_den_pos hm hn hxy
    constructor
    · apply (le_div_iff₀ hden).mpr
      linarith only [hl x y]
    · apply (div_le_iff₀ hden).mpr
      linarith only [hu x y]
  · refine ⟨xl, yl, hxl, ?_⟩
    apply (div_eq_iff (mass_den_pos hm hn hxl).ne').mpr
    linarith only [hel]
  · refine ⟨xu, yu, hxu, ?_⟩
    apply (div_eq_iff (mass_den_pos hm hn hxu).ne').mpr
    linarith only [heu]

private lemma iso_first (P : PhysicalParams) (V : TrapParams)
    (ψ : H1State3D) (hE : InEnergySpace V ψ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (isoEnergy P V ψ)
      (2 * x * kinetic P ψ - 2 / x ^ 3 * trapEnergy P V ψ +
       3 * x ^ 2 * interactionEnergy P ψ +
       (9 / 2) * x ^ ((9 : ℝ) / 2 - 1) * lhyEnergy P ψ) x := by
  have hid := hasDerivAt_id' x
  have hpow : HasDerivAt (fun t : ℝ => t ^ ((9 : ℝ) / 2))
      ((9 / 2) * x ^ ((9 : ℝ) / 2 - 1)) x := by
    convert hid.rpow_const (Or.inl hx.ne' : x ≠ 0 ∨ 1 ≤ (9 : ℝ) / 2) using 1
    <;> ring
  have hinv : HasDerivAt (fun t : ℝ => (t ^ 2)⁻¹) (-2 / x ^ 3) x := by
    convert (hid.pow 2).inv (pow_ne_zero 2 hx.ne') using 1
    <;> norm_num
    <;> field_simp
    <;> ring
  have h := ((((hid.pow 2).mul_const (kinetic P ψ)).add
    (hinv.mul_const (trapEnergy P V ψ))).add
      ((hid.pow 3).mul_const (interactionEnergy P ψ))).add
        (hpow.mul_const (lhyEnergy P ψ))
  have heq : isoEnergy P V ψ =ᶠ[𝓝 x]
      (fun t : ℝ => t ^ 2 * kinetic P ψ + (t ^ 2)⁻¹ * trapEnergy P V ψ +
        t ^ 3 * interactionEnergy P ψ + t ^ ((9 : ℝ) / 2) * lhyEnergy P ψ) := by
    filter_upwards [lt_mem_nhds hx] with t ht
    exact isoEnergy_explicit P V ψ hE ht
  convert h.congr_of_eventuallyEq heq using 1
  <;> norm_num
  <;> ring

private lemma iso_second (P : PhysicalParams) (V : TrapParams)
    (ψ : H1State3D) (hE : InEnergySpace V ψ) :
    deriv (deriv (isoEnergy P V ψ)) 1 =
      2 * kinetic P ψ + 6 * trapEnergy P V ψ +
      6 * interactionEnergy P ψ + (63 / 4) * lhyEnergy P ψ := by
  have hid := hasDerivAt_id' (1 : ℝ)
  have hpow : HasDerivAt (fun t : ℝ => t ^ ((9 : ℝ) / 2 - 1))
      (7 / 2) 1 := by
    convert hid.rpow_const
      (Or.inl one_ne_zero : (1 : ℝ) ≠ 0 ∨ 1 ≤ (9 : ℝ) / 2 - 1) using 1
    <;> norm_num
  have hdiv : HasDerivAt (fun t : ℝ => 2 / t ^ 3) (-6) 1 := by
    convert (hasDerivAt_const (1 : ℝ) (2 : ℝ)).div (hid.pow 3)
      (by norm_num) using 1
    <;> norm_num
  have h := ((((hid.const_mul 2).mul_const (kinetic P ψ)).sub
    (hdiv.mul_const (trapEnergy P V ψ))).add
      (((hid.pow 2).const_mul 3).mul_const (interactionEnergy P ψ))).add
        ((hpow.const_mul (9 / 2)).mul_const (lhyEnergy P ψ))
  have heq : deriv (isoEnergy P V ψ) =ᶠ[𝓝 (1 : ℝ)]
      (fun x : ℝ =>
        2 * x * kinetic P ψ - 2 / x ^ 3 * trapEnergy P V ψ +
        3 * x ^ 2 * interactionEnergy P ψ +
        (9 / 2) * x ^ ((9 : ℝ) / 2 - 1) * lhyEnergy P ψ) := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact (iso_first P V ψ hE ht).deriv
  rw [(h.congr_of_eventuallyEq heq).deriv]
  norm_num
  <;> ring

private lemma free_trap_zero (P : PhysicalParams) (V : TrapParams)
    (ψ : H1State3D) (h : V.IsFree) : trapEnergy P V ψ = 0 := by
  rcases h with ⟨hx, hy, hz⟩
  simp [trapEnergy, trapEnergyFun, trapPerpFun, trapZFun, hx, hy, hz]

private lemma monopole_result (P : PhysicalParams) (V : TrapParams)
    (ψ : H1State3D) (hE : InEnergySpace V ψ)
    (hstat : IsScalingStationary P V ψ) :
    deriv (deriv (isoEnergy P V ψ)) 1 =
        10 * trapEnergy P V ψ - 2 * kinetic P ψ + (27 / 4) * lhyEnergy P ψ ∧
    (V.IsFree → energyFree P ψ < 0 →
      (5 / 2) * kinetic P ψ < (27 / 4) * lhyEnergy P ψ - 2 * kinetic P ψ) := by
  have hs := (iso_first P V ψ hE (show (0 : ℝ) < 1 by norm_num)).unique hstat
  norm_num at hs
  constructor
  · rw [iso_second P V ψ hE]
    linarith
  · intro hf hneg
    have ht := free_trap_zero P V ψ hf
    have ht' := free_trap_zero P TrapParams.free ψ ⟨rfl, rfl, rfl⟩
    change kinetic P ψ + trapEnergy P TrapParams.free ψ +
      interactionEnergy P ψ + lhyEnergy P ψ < 0 at hneg
    linarith

private def Twice (f : ℝ → ℝ) (x b : ℝ) : Prop :=
  (∀ᶠ t in 𝓝 x, DifferentiableAt ℝ f t) ∧ HasDerivAt (deriv f) b x

private lemma Twice.of_derivative {f g : ℝ → ℝ} {x b : ℝ}
    (hf : ∀ᶠ t in 𝓝 x, HasDerivAt f (g t) t)
    (hg : HasDerivAt g b x) : Twice f x b := by
  refine ⟨hf.mono fun _ ht => ht.differentiableAt, ?_⟩
  exact hg.congr_of_eventuallyEq (hf.mono fun _ ht => ht.deriv)

private lemma Twice.deriv_eq {f : ℝ → ℝ} {x b : ℝ}
    (h : Twice f x b) : deriv (deriv f) x = b :=
  h.2.deriv

private lemma Twice.add {f g : ℝ → ℝ} {x a b : ℝ}
    (hf : Twice f x a) (hg : Twice g x b) :
    Twice (fun t => f t + g t) x (a + b) := by
  apply Twice.of_derivative (g := fun t => deriv f t + deriv g t)
  · filter_upwards [hf.1, hg.1] with t ht hu
    exact ht.hasDerivAt.add hu.hasDerivAt
  · exact hf.2.add hg.2

private lemma Twice.sub {f g : ℝ → ℝ} {x a b : ℝ}
    (hf : Twice f x a) (hg : Twice g x b) :
    Twice (fun t => f t - g t) x (a - b) := by
  apply Twice.of_derivative (g := fun t => deriv f t - deriv g t)
  · filter_upwards [hf.1, hg.1] with t ht hu
    exact ht.hasDerivAt.sub hu.hasDerivAt
  · exact hf.2.sub hg.2

private lemma Twice.const_mul {f : ℝ → ℝ} {x a : ℝ}
    (hf : Twice f x a) (c : ℝ) :
    Twice (fun t => c * f t) x (c * a) := by
  apply Twice.of_derivative (g := fun t => c * deriv f t)
  · filter_upwards [hf.1] with t ht
    exact ht.hasDerivAt.const_mul c
  · exact hf.2.const_mul c

private lemma Twice.mul_const {f : ℝ → ℝ} {x a : ℝ}
    (hf : Twice f x a) (c : ℝ) :
    Twice (fun t => f t * c) x (a * c) := by
  apply Twice.of_derivative (g := fun t => deriv f t * c)
  · filter_upwards [hf.1] with t ht
    exact ht.hasDerivAt.mul_const c
  · exact hf.2.mul_const c

private lemma Twice.div_const {f : ℝ → ℝ} {x a : ℝ}
    (hf : Twice f x a) (c : ℝ) :
    Twice (fun t => f t / c) x (a / c) := by
  simpa only [div_eq_mul_inv] using hf.mul_const c⁻¹

private lemma Twice.const (x c : ℝ) :
    Twice (fun _ => c) x 0 := by
  apply Twice.of_derivative (g := fun _ => 0)
  · exact Eventually.of_forall fun t => hasDerivAt_const t c
  · exact hasDerivAt_const x 0

private lemma Twice.congr {f g : ℝ → ℝ} {x a : ℝ}
    (hf : Twice f x a) (he : g =ᶠ[𝓝 x] f) :
    Twice g x a := by
  constructor
  · filter_upwards [hf.1, eventually_eventually_nhds.mpr he] with t ht het
    exact (ht.hasDerivAt.congr_of_eventuallyEq het).differentiableAt
  · apply hf.2.congr_of_eventuallyEq
    filter_upwards [eventually_eventually_nhds.mpr he] with t ht
    have he' : g =ᶠ[𝓝 t] f := ht
    exact he'.deriv_eq

private lemma twice_inv_one : Twice (fun t : ℝ => t⁻¹) 1 2 := by
  apply Twice.of_derivative (g := fun t : ℝ => -1 / t ^ 2)
  · filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    convert (hasDerivAt_id' t).inv ht.ne' using 1
    <;> ring
  · convert (hasDerivAt_const (1 : ℝ) (-1 : ℝ)).div
      ((hasDerivAt_id' (1 : ℝ)).pow 2) (by norm_num) using 1
    <;> norm_num

private lemma twice_inv_sq_one : Twice (fun t : ℝ => (t ^ 2)⁻¹) 1 6 := by
  apply Twice.of_derivative (g := fun t : ℝ => -2 / t ^ 3)
  · filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    convert ((hasDerivAt_id' t).pow 2).inv (pow_ne_zero 2 ht.ne') using 1
    <;> norm_num
    <;> field_simp
    <;> ring
  · convert (hasDerivAt_const (1 : ℝ) (-2 : ℝ)).div
      ((hasDerivAt_id' (1 : ℝ)).pow 3) (by norm_num) using 1
    <;> norm_num

private lemma twice_id (x : ℝ) : Twice (fun t : ℝ => t) x 0 := by
  apply Twice.of_derivative (g := fun _ => 1)
  · exact Eventually.of_forall fun t => hasDerivAt_id' t
  · exact hasDerivAt_const x 1

private lemma twice_sq (x : ℝ) : Twice (fun t : ℝ => t ^ 2) x 2 := by
  apply Twice.of_derivative (g := fun t : ℝ => 2 * t)
  · exact Eventually.of_forall fun t => by
      convert (hasDerivAt_id' t).pow 2 using 1
      <;> norm_num
  · convert (hasDerivAt_id' x).const_mul 2 using 1
    <;> norm_num

private lemma twice_sin_sq : Twice (fun t : ℝ => Real.sin t ^ 2) 0 2 := by
  apply Twice.of_derivative (g := fun t => 2 * Real.sin t * Real.cos t)
  · exact Eventually.of_forall fun t => by
      convert (Real.hasDerivAt_sin t).pow 2 using 1
      <;> norm_num
      <;> ring
  · convert ((Real.hasDerivAt_sin 0).const_mul 2).mul
      (Real.hasDerivAt_cos 0) using 1
    <;> norm_num

private lemma twice_sin_cos :
    Twice (fun t : ℝ => Real.sin t * Real.cos t) 0 0 := by
  apply Twice.of_derivative
    (g := fun t => Real.cos t * Real.cos t + Real.sin t * (-Real.sin t))
  · exact Eventually.of_forall fun t =>
      (Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t)
  · convert ((Real.hasDerivAt_cos 0).mul (Real.hasDerivAt_cos 0)).add
      ((Real.hasDerivAt_sin 0).mul (Real.hasDerivAt_sin 0).neg) using 1
    <;> norm_num

private lemma deriv_cosh4 (x : ℝ) :
    HasDerivAt (fun t => Real.cosh t) (Real.sinh x) x :=
  Real.hasDerivAt_cosh x

private lemma deriv_sinh4 (x : ℝ) :
    HasDerivAt (fun t => Real.sinh t) (Real.cosh x) x :=
  Real.hasDerivAt_sinh x

private lemma twice_cosh_sq : Twice (fun t : ℝ => Real.cosh t ^ 2) 0 2 := by
  apply Twice.of_derivative (g := fun t => 2 * Real.cosh t * Real.sinh t)
  · exact Eventually.of_forall fun t => by
      convert (deriv_cosh4 t).pow 2 using 1
      <;> norm_num
      <;> ring
  · convert ((deriv_cosh4 0).const_mul 2).mul
      (deriv_sinh4 0) using 1
    <;> norm_num

private lemma twice_sinh_sq : Twice (fun t : ℝ => Real.sinh t ^ 2) 0 2 := by
  apply Twice.of_derivative (g := fun t => 2 * Real.sinh t * Real.cosh t)
  · exact Eventually.of_forall fun t => by
      convert (deriv_sinh4 t).pow 2 using 1
      <;> norm_num
      <;> ring
  · convert ((deriv_sinh4 0).const_mul 2).mul
      (deriv_cosh4 0) using 1
    <;> norm_num

private lemma twice_sinh_cosh :
    Twice (fun t : ℝ => Real.sinh t * Real.cosh t) 0 0 := by
  apply Twice.of_derivative
    (g := fun t => Real.cosh t * Real.cosh t + Real.sinh t * Real.sinh t)
  · exact Eventually.of_forall fun t =>
      (deriv_sinh4 t).mul (deriv_cosh4 t)
  · convert ((deriv_cosh4 0).mul (deriv_cosh4 0)).add
      ((deriv_sinh4 0).mul (deriv_sinh4 0)) using 1
    <;> norm_num

private lemma twice_two_sinh_cosh :
    Twice (fun t : ℝ => 2 * Real.sinh t * Real.cosh t) 0 0 := by
  have h := twice_sinh_cosh.const_mul 2
  simpa only [mul_assoc, mul_zero] using h

private abbrev KernelPoint4 := ℝ × ℝ × ℝ

private noncomputable def kernelBox4 : Set KernelPoint4 :=
  Set.Icc (-1, -1, -1) (1, 1, 1)

private noncomputable def kernelPoint4 (k : Vec3) : KernelPoint4 :=
  (kHatXSq k, kHatZSq k, k 0 * k 2 / rSq k)

private lemma kernelPoint4_mem (k : Vec3) : kernelPoint4 k ∈ kernelBox4 := by
  have hx : kHatXSq k ≤ 1 := by
    by_cases hk : k = 0
    · subst k
      simp [kHatXSq, rSq]
    · have h := (kHatXSq_add_kHatYSq k).trans (kHatPerpSq_eq_one_sub hk)
      linarith [kHatYSq_nonneg k, kHatZSq_nonneg k]
  have hw : -1 ≤ k 0 * k 2 / rSq k ∧ k 0 * k 2 / rSq k ≤ 1 := by
    by_cases hk : k = 0
    · subst k
      simp [rSq]
    · have hp := rSq_pos_of_ne_zero hk
      rw [le_div_iff₀ hp, div_le_iff₀ hp]
      unfold rSq
      constructor <;>
        nlinarith [sq_nonneg (k 0 - k 2), sq_nonneg (k 0 + k 2),
          sq_nonneg (k 1), sq_nonneg (k 0), sq_nonneg (k 2)]
  have hneg : (-1 : ℝ) ≤ 0 := by norm_num
  exact ⟨⟨hneg.trans (kHatXSq_nonneg k), hneg.trans (kHatZSq_nonneg k), hw.1⟩,
    hx, kHatZSq_le_one k, hw.2⟩

private lemma kernelPoint4_measurable : Measurable kernelPoint4 := by
  have hr : Measurable rSq := by unfold rSq; fun_prop
  have hx : kHatXSq = (fun k : Vec3 => (k 0) ^ 2 / rSq k) := by
    funext k
    unfold kHatXSq
    split
    · next h => simp [h]
    · rfl
  have hz : kHatZSq = (fun k : Vec3 => (k 2) ^ 2 / rSq k) := by
    funext k
    unfold kHatZSq
    split
    · next h => simp [h]
    · rfl
  unfold kernelPoint4
  rw [hx, hz]
  fun_prop

private structure Jet4 where
  f : ℝ → KernelPoint4 → ℝ
  d : ℝ → KernelPoint4 → ℝ
  dd : ℝ → KernelPoint4 → ℝ
  cf : Continuous (fun q : ℝ × KernelPoint4 => f q.1 q.2)
  cd : Continuous (fun q : ℝ × KernelPoint4 => d q.1 q.2)
  cdd : Continuous (fun q : ℝ × KernelPoint4 => dd q.1 q.2)
  df : ∀ t p, HasDerivAt (fun u => f u p) (d t p) t
  dd_f : ∀ t p, HasDerivAt (fun u => d u p) (dd t p) t

private noncomputable def Jet4.fixed (a : KernelPoint4 → ℝ) (ha : Continuous a) :
    Jet4 where
  f := fun _ p => a p
  d := fun _ _ => 0
  dd := fun _ _ => 0
  cf := ha.comp continuous_snd
  cd := continuous_const
  cdd := continuous_const
  df := fun t p => hasDerivAt_const t (a p)
  dd_f := fun t _ => hasDerivAt_const t 0

private noncomputable def Jet4.scalar (a b c : ℝ → ℝ)
    (ha : ∀ t, HasDerivAt a (b t) t)
    (hb : ∀ t, HasDerivAt b (c t) t) (hc : Continuous c) : Jet4 where
  f := fun t _ => a t
  d := fun t _ => b t
  dd := fun t _ => c t
  cf := (continuous_iff_continuousAt.mpr fun t => (ha t).continuousAt).comp
    continuous_fst
  cd := (continuous_iff_continuousAt.mpr fun t => (hb t).continuousAt).comp
    continuous_fst
  cdd := hc.comp continuous_fst
  df := fun t _ => ha t
  dd_f := fun t _ => hb t

private noncomputable def Jet4.add (a b : Jet4) : Jet4 where
  f := fun t p => a.f t p + b.f t p
  d := fun t p => a.d t p + b.d t p
  dd := fun t p => a.dd t p + b.dd t p
  cf := a.cf.add b.cf
  cd := a.cd.add b.cd
  cdd := a.cdd.add b.cdd
  df := fun t p => (a.df t p).add (b.df t p)
  dd_f := fun t p => (a.dd_f t p).add (b.dd_f t p)

private noncomputable def Jet4.sub (a b : Jet4) : Jet4 where
  f := fun t p => a.f t p - b.f t p
  d := fun t p => a.d t p - b.d t p
  dd := fun t p => a.dd t p - b.dd t p
  cf := a.cf.sub b.cf
  cd := a.cd.sub b.cd
  cdd := a.cdd.sub b.cdd
  df := fun t p => (a.df t p).sub (b.df t p)
  dd_f := fun t p => (a.dd_f t p).sub (b.dd_f t p)

private noncomputable def Jet4.mul (a b : Jet4) : Jet4 where
  f := fun t p => a.f t p * b.f t p
  d := fun t p => a.d t p * b.f t p + a.f t p * b.d t p
  dd := fun t p =>
    a.dd t p * b.f t p + a.d t p * b.d t p +
      (a.d t p * b.d t p + a.f t p * b.dd t p)
  cf := a.cf.mul b.cf
  cd := (a.cd.mul b.cf).add (a.cf.mul b.cd)
  cdd := ((a.cdd.mul b.cf).add (a.cd.mul b.cd)).add
    ((a.cd.mul b.cd).add (a.cf.mul b.cdd))
  df := fun t p => (a.df t p).mul (b.df t p)
  dd_f := fun t p => ((a.dd_f t p).mul (b.df t p)).add
    ((a.df t p).mul (b.dd_f t p))

private noncomputable def oneJet4 : Jet4 :=
  Jet4.fixed (fun _ => 1) continuous_const

private noncomputable def xJet4 : Jet4 :=
  Jet4.fixed (fun p => p.1) continuous_fst

private noncomputable def zJet4 : Jet4 :=
  Jet4.fixed (fun p => p.2.1) (by fun_prop)

private noncomputable def crossJet4 : Jet4 :=
  Jet4.fixed (fun p => p.2.2) (by fun_prop)

private noncomputable def scalarJet4 (c : ℝ) : Jet4 :=
  Jet4.fixed (fun _ => c) continuous_const

private lemma kernel_weight_integrable4 (ψ : H1State3D)
    (f : KernelPoint4 → ℝ) (hf : Continuous f) :
    Integrable (fun k : Vec3 => f (kernelPoint4 k) * ‖rhoHat ψ k‖ ^ 2) volume := by
  have hc : IsCompact kernelBox4 := isCompact_Icc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  have hw := (plancherel3_rho ψ).1
  apply (hw.const_mul C).mono'
  · exact (hf.measurable.comp kernelPoint4_measurable).aestronglyMeasurable.mul
      hw.aestronglyMeasurable
  · exact Eventually.of_forall fun k => by
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg ‖rhoHat ψ k‖)]
      exact mul_le_mul_of_nonneg_right (hC _ (kernelPoint4_mem k)) (sq_nonneg _)

private lemma kernel_derivative4 (ψ : H1State3D) (x : ℝ)
    (F G : ℝ → KernelPoint4 → ℝ)
    (hF : Continuous (fun q : ℝ × KernelPoint4 => F q.1 q.2))
    (hG : Continuous (fun q : ℝ × KernelPoint4 => G q.1 q.2))
    (hd : ∀ᶠ t in 𝓝 x, ∀ p ∈ kernelBox4,
      HasDerivAt (fun u => F u p) (G t p) t) :
    HasDerivAt (fun t => ∫ k : Vec3, F t (kernelPoint4 k) * ‖rhoHat ψ k‖ ^ 2)
      (∫ k : Vec3, G x (kernelPoint4 k) * ‖rhoHat ψ k‖ ^ 2) x := by
  have hbox : IsCompact kernelBox4 := isCompact_Icc
  have hc := (isCompact_closedBall x 1).prod hbox
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hG.continuousOn
  let s := {t : ℝ | ∀ p ∈ kernelBox4,
    HasDerivAt (fun u => F u p) (G t p) t} ∩ Metric.closedBall x 1
  have hs : s ∈ 𝓝 x := inter_mem hd (Metric.closedBall_mem_nhds x zero_lt_one)
  have hi (t : ℝ) : Integrable
      (fun k : Vec3 => F t (kernelPoint4 k) * ‖rhoHat ψ k‖ ^ 2) volume :=
    kernel_weight_integrable4 ψ (F t)
      (hF.comp (continuous_const.prodMk continuous_id))
  have hi' : Integrable
      (fun k : Vec3 => G x (kernelPoint4 k) * ‖rhoHat ψ k‖ ^ 2) volume :=
    kernel_weight_integrable4 ψ (G x)
      (hG.comp (continuous_const.prodMk continuous_id))
  have hbound : ∀ᵐ k : Vec3 ∂volume, ∀ t ∈ s,
      ‖G t (kernelPoint4 k) * ‖rhoHat ψ k‖ ^ 2‖ ≤ C * ‖rhoHat ψ k‖ ^ 2 := by
    exact Eventually.of_forall fun k t ht => by
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg ‖rhoHat ψ k‖)]
      exact mul_le_mul_of_nonneg_right (hC (t, kernelPoint4 k)
        ⟨ht.2, kernelPoint4_mem k⟩) (sq_nonneg _)
  have hdiff : ∀ᵐ k : Vec3 ∂volume, ∀ t ∈ s,
      HasDerivAt (fun u => F u (kernelPoint4 k) * ‖rhoHat ψ k‖ ^ 2)
        (G t (kernelPoint4 k) * ‖rhoHat ψ k‖ ^ 2) t := by
    exact Eventually.of_forall fun k t ht =>
      (ht.1 _ (kernelPoint4_mem k)).mul_const _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t k => F t (kernelPoint4 k) * ‖rhoHat ψ k‖ ^ 2)
    (F' := fun t k => G t (kernelPoint4 k) * ‖rhoHat ψ k‖ ^ 2)
    hs (Eventually.of_forall fun t => (hi t).aestronglyMeasurable)
    (hi x) hi'.aestronglyMeasurable hbound
    ((plancherel3_rho ψ).1.const_mul C) hdiff).2

private lemma kernel_denominator4 (d : Jet4) (x : ℝ)
    (hd : ∀ p, d.f x p = 1) :
    ∀ᶠ t in 𝓝 x, ∀ p ∈ kernelBox4, 1 / 2 < d.f t p := by
  have hbox : IsCompact kernelBox4 := isCompact_Icc
  have hc := (isCompact_closedBall x 1).prod hbox
  have hu := hc.uniformContinuousOn_of_continuous d.cf.continuousOn
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp hu
    (1 / 2) (by norm_num)
  filter_upwards [Metric.ball_mem_nhds x hδ,
    Metric.closedBall_mem_nhds x zero_lt_one] with t ht ht'
  intro p hp
  have htp : (t, p) ∈ Metric.closedBall x 1 ×ˢ kernelBox4 := ⟨ht', hp⟩
  have hxp : (x, p) ∈ Metric.closedBall x 1 ×ˢ kernelBox4 :=
    ⟨Metric.mem_closedBall_self zero_le_one, hp⟩
  have hdist : dist (t, p) (x, p) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact ht
  have h := hclose (t, p) htp (x, p) hxp hdist
  change dist (d.f t p) (d.f x p) < 1 / 2 at h
  rw [hd, Real.dist_eq] at h
  linarith [(abs_lt.mp h).1]

private lemma kernel_quotient4 (ψ : H1State3D) (x c : ℝ) (n d : Jet4)
    (hd : ∀ p, d.f x p = 1)
    (K : ℝ → Vec3 → ℝ) (L : Vec3 → ℝ)
    (hK : ∀ t k, k ≠ 0 → K t k = n.f t (kernelPoint4 k) / d.f t (kernelPoint4 k))
    (hL : ∀ k, k ≠ 0 →
      let p := kernelPoint4 k
      n.dd x p - n.f x p * d.dd x p -
        2 * d.d x p * (n.d x p - n.f x p * d.d x p) = c * L k) :
    Twice (fun t => ∫ k : Vec3, (K t k - 1 / 3) * ‖rhoHat ψ k‖ ^ 2) x
      (c * ∫ k : Vec3, L k * ‖rhoHat ψ k‖ ^ 2) := by
  let D : ℝ → KernelPoint4 → ℝ := fun t p => max (d.f t p) (1 / 2)
  let A : ℝ → KernelPoint4 → ℝ :=
    fun t p => n.d t p * d.f t p - n.f t p * d.d t p
  let B : ℝ → KernelPoint4 → ℝ :=
    fun t p => n.dd t p * d.f t p - n.f t p * d.dd t p
  let F : ℝ → KernelPoint4 → ℝ := fun t p => n.f t p / D t p - 1 / 3
  let G : ℝ → KernelPoint4 → ℝ := fun t p => A t p / D t p ^ 2
  let H : ℝ → KernelPoint4 → ℝ := fun t p =>
    (B t p * D t p ^ 2 - A t p * (2 * D t p * d.d t p)) / (D t p ^ 2) ^ 2
  have hD : Continuous (fun q : ℝ × KernelPoint4 => D q.1 q.2) :=
    d.cf.max continuous_const
  have hDn (t : ℝ) (p : KernelPoint4) : D t p ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right _ _))
  have hA : Continuous (fun q : ℝ × KernelPoint4 => A q.1 q.2) :=
    (n.cd.mul d.cf).sub (n.cf.mul d.cd)
  have hB : Continuous (fun q : ℝ × KernelPoint4 => B q.1 q.2) :=
    (n.cdd.mul d.cf).sub (n.cf.mul d.cdd)
  have hF : Continuous (fun q : ℝ × KernelPoint4 => F q.1 q.2) :=
    (n.cf.div hD (fun q => hDn q.1 q.2)).sub continuous_const
  have hG : Continuous (fun q : ℝ × KernelPoint4 => G q.1 q.2) :=
    hA.div (hD.pow 2) (fun q => pow_ne_zero 2 (hDn q.1 q.2))
  have hH : Continuous (fun q : ℝ × KernelPoint4 => H q.1 q.2) :=
    ((hB.mul (hD.pow 2)).sub
      (hA.mul ((continuous_const.mul hD).mul d.cd))).div
      ((hD.pow 2).pow 2) (fun q => pow_ne_zero 2 (pow_ne_zero 2 (hDn q.1 q.2)))
  have hpos := kernel_denominator4 d x hd
  have hdiff : ∀ᶠ t in 𝓝 x, ∀ p ∈ kernelBox4,
      HasDerivAt (fun u => F u p) (G t p) t ∧
      HasDerivAt (fun u => G u p) (H t p) t := by
    filter_upwards [hpos] with t ht
    intro p hp
    have htp := ht p hp
    have he : D t p = d.f t p := max_eq_left htp.le
    have hder : HasDerivAt (fun u => D u p) (d.d t p) t := by
      apply (d.df t p).congr_of_eventuallyEq
      filter_upwards [(d.df t p).continuousAt.eventually (lt_mem_nhds htp)] with u hu
      exact max_eq_left (le_of_lt hu)
    have hderA : HasDerivAt (fun u => A u p) (B t p) t := by
      convert ((n.dd_f t p).mul (d.df t p)).sub
        ((n.df t p).mul (d.dd_f t p)) using 1
      <;> dsimp [A, B]
      <;> ring
    have hderD : HasDerivAt (fun u => D u p ^ 2) (2 * D t p * d.d t p) t := by
      convert hder.pow 2 using 1
      <;> norm_num
      <;> ring
    constructor
    · convert ((n.df t p).div hder (hDn t p)).sub_const (1 / 3) using 1
      <;> dsimp [F, G, A]
      <;> rw [he]
    · exact hderA.div hderD (pow_ne_zero 2 (hDn t p))
  have ht : Twice
      (fun t => ∫ k : Vec3, F t (kernelPoint4 k) * ‖rhoHat ψ k‖ ^ 2) x
      (∫ k : Vec3, H x (kernelPoint4 k) * ‖rhoHat ψ k‖ ^ 2) := by
    apply Twice.of_derivative
      (g := fun t => ∫ k : Vec3, G t (kernelPoint4 k) * ‖rhoHat ψ k‖ ^ 2)
    · filter_upwards [eventually_eventually_nhds.mpr hdiff] with t ht
      apply kernel_derivative4 ψ t F G hF hG
      filter_upwards [ht] with u hu
      exact fun p hp => (hu p hp).1
    · apply kernel_derivative4 ψ x G H hG hH
      filter_upwards [hdiff] with t ht
      exact fun p hp => (ht p hp).2
  have hn : ∀ᵐ k : Vec3 ∂volume, k ≠ 0 := by simp [ae_iff]
  have heq : (∫ k : Vec3, H x (kernelPoint4 k) * ‖rhoHat ψ k‖ ^ 2) =
      c * ∫ k : Vec3, L k * ‖rhoHat ψ k‖ ^ 2 := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hn] with k hk
    have h := hL k hk
    dsimp only at h
    have hDx : D x (kernelPoint4 k) = 1 := by
      unfold D
      rw [hd]
      norm_num
    dsimp only [H, A, B]
    rw [hDx, hd, ← mul_assoc c (L k), ← h]
    ring
  rw [← heq]
  apply ht.congr
  filter_upwards [hpos] with t ht'
  apply integral_congr_ae
  filter_upwards [hn] with k hk
  dsimp only [F, D]
  rw [hK t k hk, max_eq_left (ht' _ (kernelPoint4_mem k)).le]

private lemma shear_integral_second (ψ : H1State3D) :
    Twice
      (fun σ : ℝ => ∫ q : Vec3,
        (σ ^ 3 * kHatZSq q / (1 - kHatZSq q + σ ^ 3 * kHatZSq q) - 1 / 3) *
          ‖rhoHat ψ q‖ ^ 2) 1
      (6 * ∫ q : Vec3,
        kHatZSq q * (1 - kHatZSq q) * (1 - 3 * kHatZSq q) * ‖rhoHat ψ q‖ ^ 2) := by
  let t := Jet4.scalar (fun x => x) (fun _ => 1) (fun _ => 0)
    (fun x => hasDerivAt_id' x) (fun x => hasDerivAt_const x 1) continuous_const
  let n := ((t.mul t).mul t).mul zJet4
  let d := (oneJet4.sub zJet4).add n
  refine kernel_quotient4 ψ 1 6 n d ?_
    (fun σ q => σ ^ 3 * kHatZSq q / (1 - kHatZSq q + σ ^ 3 * kHatZSq q))
    (fun q => kHatZSq q * (1 - kHatZSq q) * (1 - 3 * kHatZSq q)) ?_ ?_
  · intro p
    dsimp [d, n, t, oneJet4, zJet4, Jet4.add, Jet4.sub, Jet4.mul,
      Jet4.scalar, Jet4.fixed]
    ring
  · intro σ k _
    dsimp [d, n, t, oneJet4, zJet4, Jet4.add, Jet4.sub, Jet4.mul,
      Jet4.scalar, Jet4.fixed, kernelPoint4]
    ring
  · intro k _
    dsimp [d, n, t, oneJet4, zJet4, Jet4.add, Jet4.sub, Jet4.mul,
      Jet4.scalar, Jet4.fixed, kernelPoint4]
    ring

private lemma shear_second (P : PhysicalParams) (V : TrapParams)
    (ψ : H1State3D) (hE : InEnergySpace V ψ) :
    deriv (deriv (shearEnergy P V ψ)) 1 =
      2 * kinetic P ψ + 6 * trapZ P V ψ + quadrupoleDipolarR P ψ := by
  have h₁ := (twice_inv_one.mul_const (kineticPerp P ψ)).add
    ((twice_sq 1).mul_const (kineticZ P ψ))
  have h₂ := (h₁.add ((twice_id 1).mul_const (trapPerp P V ψ))).add
    (twice_inv_sq_one.mul_const (trapZ P V ψ))
  have h₃ := (h₂.add (Twice.const 1 (contactEnergy P ψ))).add
    (Twice.const 1 (lhyEnergy P ψ))
  have h₄ := h₃.add (((shear_integral_second ψ).div_const
    ((2 * Real.pi) ^ 3)).const_mul (P.Cdd / 2))
  have h := h₄.congr (g := shearEnergy P V ψ) (by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with σ hσ
    exact shearEnergy_explicit P V ψ hE hσ)
  rw [h.deriv_eq]
  change _ = 2 * (kineticPerp P ψ + kineticZ P ψ) +
    6 * trapZ P V ψ + quadrupoleDipolarR P ψ
  unfold quadrupoleDipolarR
  ring

theorem theorem_4_a_breathing_bounds_proof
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
            (c1 ^ 2 * mPerp + c2 ^ 2 * mZ) = ωPlusSq)) := by
  refine ⟨monopole_result P V ψ0 hE, shear_second P V ψ0 hE, ?_, ?_, rayleigh_two⟩
  · intro u hu hu'
    exact mul_pos (mul_pos hu (by linarith)) (by linarith)
  · intro u hu hu'
    exact mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)

private abbrev SpectralPoint := ℝ × ℝ × ℝ

private noncomputable def spectralPoint (k : Vec3) : SpectralPoint :=
  (kHatXSq k, kHatYSq k, kHatZSq k)

private noncomputable def spectralBox : Set SpectralPoint :=
  Set.Icc (0, 0, 0) (1, 1, 1)

private lemma spectralPoint_mem (k : Vec3) : spectralPoint k ∈ spectralBox := by
  have hxy : kHatXSq k + kHatYSq k ≤ 1 := by
    rw [kHatXSq_add_kHatYSq]
    by_cases hk : k = 0
    · subst k
      simp [kHatPerpSq, rSq]
    · rw [kHatPerpSq_eq_one_sub hk]
      linarith [kHatZSq_nonneg k]
  have hx : kHatXSq k ≤ 1 := by linarith [kHatYSq_nonneg k]
  have hy : kHatYSq k ≤ 1 := by linarith [kHatXSq_nonneg k]
  exact ⟨⟨kHatXSq_nonneg k, kHatYSq_nonneg k, kHatZSq_nonneg k⟩,
    hx, hy, kHatZSq_le_one k⟩

private lemma spectralPoint_measurable : Measurable spectralPoint := by
  have hr : Measurable rSq := by
    unfold rSq
    fun_prop
  have hcoord (j : Fin 3) : Measurable (fun k : Vec3 => (k j) ^ 2 / rSq k) := by
    fun_prop
  have hx : Measurable kHatXSq := by
    have he : kHatXSq = (fun k : Vec3 => (k 0) ^ 2 / rSq k) := by
      funext k
      unfold kHatXSq
      split
      · next h => simp [h]
      · rfl
    rw [he]
    exact hcoord 0
  have hy : Measurable kHatYSq := by
    have he : kHatYSq = (fun k : Vec3 => (k 1) ^ 2 / rSq k) := by
      funext k
      unfold kHatYSq
      split
      · next h => simp [h]
      · rfl
    rw [he]
    exact hcoord 1
  have hz : Measurable kHatZSq := by
    have he : kHatZSq = (fun k : Vec3 => (k 2) ^ 2 / rSq k) := by
      funext k
      unfold kHatZSq
      split
      · next h => simp [h]
      · rfl
    rw [he]
    exact hcoord 2
  exact hx.prodMk (hy.prodMk hz)

private noncomputable def spectralIntegral (ψ : H1State3D) (f : SpectralPoint → ℝ) : ℝ :=
  ∫ k : Vec3, f (spectralPoint k) * ‖rhoHat ψ k‖ ^ 2

private lemma spectral_integrable (ψ : H1State3D) {f : SpectralPoint → ℝ}
    (hf : Continuous f) :
    Integrable (fun k : Vec3 => f (spectralPoint k) * ‖rhoHat ψ k‖ ^ 2) volume := by
  have hbox : IsCompact spectralBox := isCompact_Icc
  obtain ⟨C, hC⟩ := hbox.exists_bound_of_continuousOn hf.continuousOn
  have hw := (plancherel3_rho ψ).1
  apply (hw.const_mul C).mono'
  · exact (hf.measurable.comp spectralPoint_measurable).aestronglyMeasurable.mul
      hw.aestronglyMeasurable
  · exact Eventually.of_forall fun k => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg ‖rhoHat ψ k‖)]
      exact mul_le_mul_of_nonneg_right
        (by simpa only [Real.norm_eq_abs] using hC _ (spectralPoint_mem k))
        (sq_nonneg _)

private lemma spectral_add (ψ : H1State3D) {f g : SpectralPoint → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    spectralIntegral ψ (fun p => f p + g p) =
      spectralIntegral ψ f + spectralIntegral ψ g := by
  unfold spectralIntegral
  simp only [add_mul]
  exact integral_add (spectral_integrable ψ hf) (spectral_integrable ψ hg)

private lemma spectral_sub (ψ : H1State3D) {f g : SpectralPoint → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    spectralIntegral ψ (fun p => f p - g p) =
      spectralIntegral ψ f - spectralIntegral ψ g := by
  unfold spectralIntegral
  simp only [sub_mul]
  exact integral_sub (spectral_integrable ψ hf) (spectral_integrable ψ hg)

private lemma spectral_smul (ψ : H1State3D) (c : ℝ) (f : SpectralPoint → ℝ) :
    spectralIntegral ψ (fun p => c * f p) = c * spectralIntegral ψ f := by
  unfold spectralIntegral
  simp only [mul_assoc]
  rw [integral_const_mul]

private lemma spectral_congr (ψ : H1State3D) {f g : SpectralPoint → ℝ}
    (h : ∀ k : Vec3, k ≠ 0 → f (spectralPoint k) = g (spectralPoint k)) :
    spectralIntegral ψ f = spectralIntegral ψ g := by
  apply integral_congr_ae
  have hn : ∀ᵐ k : Vec3 ∂volume, k ≠ 0 := by simp [ae_iff]
  filter_upwards [hn] with k hk
  rw [h k hk]

private lemma spectral_axis_reduce (ψ : H1State3D) (hs : IsAxisymmetricSpectral ψ)
    (f g : SpectralPoint → ℝ) (hg : Continuous g) (a b c : ℝ)
    (he : ∀ x y z : ℝ, x + y = 1 - z →
      f (x, y, z) = g (x, y, z) + a * (x - y) +
        b * (x * z - y * z) + c * (x * z ^ 2 - y * z ^ 2)) :
    spectralIntegral ψ f = spectralIntegral ψ g := by
  let d₀ : SpectralPoint → ℝ := fun p => p.1 - p.2.1
  let d₁ : SpectralPoint → ℝ := fun p => p.1 * p.2.2 - p.2.1 * p.2.2
  let d₂ : SpectralPoint → ℝ := fun p => p.1 * p.2.2 ^ 2 - p.2.1 * p.2.2 ^ 2
  have hd₀ : Continuous d₀ := by unfold d₀; fun_prop
  have hd₁ : Continuous d₁ := by unfold d₁; fun_prop
  have hd₂ : Continuous d₂ := by unfold d₂; fun_prop
  have h₀ : spectralIntegral ψ d₀ = 0 := by
    unfold d₀
    rw [spectral_sub ψ (f := fun p => p.1) (g := fun p => p.2.1)
      (by fun_prop) (by fun_prop)]
    exact sub_eq_zero.mpr hs.1
  have h₁ : spectralIntegral ψ d₁ = 0 := by
    unfold d₁
    rw [spectral_sub ψ (f := fun p => p.1 * p.2.2)
      (g := fun p => p.2.1 * p.2.2) (by fun_prop) (by fun_prop)]
    exact sub_eq_zero.mpr hs.2.1
  have h₂ : spectralIntegral ψ d₂ = 0 := by
    unfold d₂
    rw [spectral_sub ψ (f := fun p => p.1 * p.2.2 ^ 2)
      (g := fun p => p.2.1 * p.2.2 ^ 2) (by fun_prop) (by fun_prop)]
    exact sub_eq_zero.mpr hs.2.2
  have ha : Continuous (fun p => a * d₀ p) := continuous_const.mul hd₀
  have hb : Continuous (fun p => b * d₁ p) := continuous_const.mul hd₁
  have hc : Continuous (fun p => c * d₂ p) := continuous_const.mul hd₂
  calc
    spectralIntegral ψ f =
        spectralIntegral ψ (fun p =>
          g p + a * d₀ p + b * d₁ p + c * d₂ p) := by
      apply spectral_congr
      intro k hk
      exact he (kHatXSq k) (kHatYSq k) (kHatZSq k)
        ((kHatXSq_add_kHatYSq k).trans (kHatPerpSq_eq_one_sub hk))
    _ = spectralIntegral ψ g := by
      rw [spectral_add ψ
          (f := fun p => g p + a * d₀ p + b * d₁ p)
          (g := fun p => c * d₂ p) ((hg.add ha).add hb) hc,
        spectral_add ψ (f := fun p => g p + a * d₀ p)
          (g := fun p => b * d₁ p) (hg.add ha) hb,
        spectral_add ψ (f := g) (g := fun p => a * d₀ p) hg ha,
        spectral_smul ψ a d₀, spectral_smul ψ b d₁, spectral_smul ψ c d₂,
        h₀, h₁, h₂]
      ring

private lemma kappa_axis (P : PhysicalParams) (ψ : H1State3D)
    (hs : IsAxisymmetricSpectral ψ) :
    kappaDipolar P ψ = -3 * dipolarEnergy P ψ := by
  have h := spectral_axis_reduce ψ hs
    (fun p => p.1 - p.2.2)
    (fun p => (-3 / 2) * (p.2.2 - 1 / 3))
    (by fun_prop) (1 / 2) 0 0 (by
      intro x y z h
      dsimp
      linarith)
  rw [spectral_smul] at h
  change P.Cdd * (spectralIntegral ψ (fun p => p.1 - p.2.2) /
      (2 * Real.pi) ^ 3) =
    -3 * (P.Cdd / 2 *
      (spectralIntegral ψ (fun p => p.2.2 - 1 / 3) / (2 * Real.pi) ^ 3))
  rw [h]
  ring

private lemma rotate_integral_second (ψ : H1State3D) :
    Twice
      (fun θ : ℝ => ∫ k : Vec3,
        ((Real.cos θ * k 2 - Real.sin θ * k 0) ^ 2 /
          (if rSq k = 0 then 1 else rSq k) - 1 / 3) * ‖rhoHat ψ k‖ ^ 2) 0
      (2 * ∫ k : Vec3, (kHatXSq k - kHatZSq k) * ‖rhoHat ψ k‖ ^ 2) := by
  let s := Jet4.scalar Real.sin Real.cos (fun t => -Real.sin t)
    Real.hasDerivAt_sin Real.hasDerivAt_cos (by fun_prop)
  let c := Jet4.scalar Real.cos (fun t => -Real.sin t) (fun t => -Real.cos t)
    Real.hasDerivAt_cos (fun t => (Real.hasDerivAt_sin t).neg) (by fun_prop)
  let n := (((c.mul c).mul zJet4).add ((s.mul s).mul xJet4)).sub
    (((scalarJet4 2).mul (s.mul c)).mul crossJet4)
  refine kernel_quotient4 ψ 0 2 n oneJet4 (fun _ => rfl)
    (fun θ k => (Real.cos θ * k 2 - Real.sin θ * k 0) ^ 2 /
      (if rSq k = 0 then 1 else rSq k))
    (fun k => kHatXSq k - kHatZSq k) ?_ ?_
  · intro θ k hk
    have hr := (rSq_pos_of_ne_zero hk).ne'
    dsimp [n, s, c, oneJet4, zJet4, xJet4, crossJet4, scalarJet4,
      Jet4.add, Jet4.sub, Jet4.mul, Jet4.scalar, Jet4.fixed, kernelPoint4]
    simp only [kHatXSq, kHatZSq, if_neg hr, div_one]
    field_simp
    <;> ring
  · intro k _
    simp [n, s, c, oneJet4, zJet4, xJet4, crossJet4, scalarJet4,
      Jet4.add, Jet4.sub, Jet4.mul, Jet4.scalar, Jet4.fixed, kernelPoint4]
    <;> ring

private lemma rotate_second (P : PhysicalParams) (V : TrapParams) (haxi : V.IsAxisym)
    (ψ : H1State3D) (hE : InEnergySpace V ψ) :
    Twice (rotateYEnergy P V ψ) 0
      ((if V.IsFree then 0 else kappaTrap P V ψ) + kappaDipolar P ψ) := by
  have ht : Twice
      (fun θ : ℝ => if V.IsFree then 0 else
        trapEnergy P V ψ + Real.sin θ ^ 2 * (1 / 2) * kappaTrap P V ψ +
          Real.sin θ * Real.cos θ * P.mass * (V.omegaX ^ 2 - V.omegaZ ^ 2) *
            densityMoment ψ (fun r => r 0 * r 2)) 0
      (if V.IsFree then 0 else kappaTrap P V ψ) := by
    by_cases hf : V.IsFree
    · simpa only [if_pos hf] using Twice.const 0 0
    · simp only [if_neg hf]
      have h := ((Twice.const 0 (trapEnergy P V ψ)).add
        ((twice_sin_sq.mul_const (1 / 2)).mul_const (kappaTrap P V ψ))).add
          (((twice_sin_cos.mul_const P.mass).mul_const
            (V.omegaX ^ 2 - V.omegaZ ^ 2)).mul_const
              (densityMoment ψ (fun r => r 0 * r 2)))
      convert h using 1
      <;> ring
  have h₁ := (((Twice.const 0 (kinetic P ψ)).add ht).add
    (Twice.const 0 (contactEnergy P ψ))).add (Twice.const 0 (lhyEnergy P ψ))
  have h₂ := h₁.add (((rotate_integral_second ψ).div_const
    ((2 * Real.pi) ^ 3)).const_mul (P.Cdd / 2))
  have h₃ := h₂.congr (g := rotateYEnergy P V ψ)
    (Eventually.of_forall fun θ => rotateYEnergy_explicit P V haxi ψ hE θ)
  convert h₃ using 1
  <;> unfold kappaDipolar
  <;> ring

private lemma no_min_of_negative_second {f : ℝ → ℝ} {b : ℝ}
    (hf : Twice f 0 b) (hb : b < 0) : ¬ IsLocalMin f 0 := by
  intro hmin
  have hzero : deriv f 0 = 0 :=
    hmin.hasDerivAt_eq_zero hf.1.self_of_nhds.hasDerivAt
  have hs := (hasDerivAt_iff_tendsto_slope.mp hf.2).eventually (gt_mem_nhds hb)
  have hneg : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → deriv f t < 0 := by
    rw [eventually_nhdsWithin_iff] at hs
    filter_upwards [hs] with t ht
    intro htpos
    have htn : t ∈ ({0} : Set ℝ)ᶜ := by simpa using htpos.ne'
    have hst : slope (deriv f) 0 t < 0 := ht htn
    rw [slope_def_field, hzero, sub_zero, sub_zero] at hst
    by_contra! hn
    exact (not_lt_of_ge (div_nonneg hn htpos.le)) hst
  have hlocal : ∀ᶠ t in 𝓝 (0 : ℝ),
      DifferentiableAt ℝ f t ∧ (0 < t → deriv f t < 0) ∧ f 0 ≤ f t :=
    hf.1.and (hneg.and hmin)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hlocal
  let y := ε / 2
  have hy : 0 < y := by dsimp [y]; linarith
  have hyε : y < ε := by dsimp [y]; linarith
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) y,
      DifferentiableAt ℝ f t ∧ (0 < t → deriv f t < 0) ∧ f 0 ≤ f t := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt hyε
  have hc : ContinuousOn f (Set.Icc 0 y) :=
    fun t ht => (hseg t ht).1.continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ f (Set.Ioo 0 y) :=
    fun t ht => (hseg t ⟨ht.1.le, ht.2.le⟩).1.differentiableWithinAt
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope f hy hc hd
  have hn := (hseg t ⟨ht.1.le, ht.2.le⟩).2.1 ht.1
  have hfy := (hseg y ⟨hy.le, le_rfl⟩).2.2
  rw [he] at hn
  exact (not_lt_of_ge (div_nonneg (sub_nonneg.mpr hfy)
    (sub_nonneg.mpr hy.le))) hn

private lemma sigma_moment_integrable (ψ : H1State3D)
    (hr : MemLp (fun r : Vec3 => (‖r‖ : ℂ) * ψ.psi r) 2 volume) :
    Integrable (fun r : Vec3 => ‖r‖ ^ 2 * rho ψ r) volume := by
  have h := (memLp_two_iff_integrable_sq_norm hr.aestronglyMeasurable).mp hr
  simpa only [rho, rhoFun, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_norm, mul_pow] using h

private lemma coordinate_bound (r : Vec3) (j : Fin 3) : |r j| ≤ ‖r‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le r j

private lemma moment_integrable (ψ : H1State3D)
    (hr : MemLp (fun r : Vec3 => (‖r‖ : ℂ) * ψ.psi r) 2 volume)
    (j : Fin 3) :
    Integrable (fun r : Vec3 => (r j) ^ 2 * rho ψ r) volume := by
  apply (sigma_moment_integrable ψ hr).mono'
  · exact (show Measurable (fun r : Vec3 => (r j) ^ 2) by
      fun_prop).aestronglyMeasurable.mul (rho_integrable ψ).aestronglyMeasurable
  · exact Eventually.of_forall fun r => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (rho_nonneg ψ r))]
      apply mul_le_mul_of_nonneg_right _ (rho_nonneg ψ r)
      have h := coordinate_bound r j
      nlinarith [sq_abs (r j), abs_nonneg (r j), norm_nonneg r]

private lemma moment_add (ψ : H1State3D)
    (hr : MemLp (fun r : Vec3 => (‖r‖ : ℂ) * ψ.psi r) 2 volume) :
    densityMoment ψ (fun r => (r 0) ^ 2 + (r 2) ^ 2) =
      densityMoment ψ (fun r => (r 0) ^ 2) +
      densityMoment ψ (fun r => (r 2) ^ 2) := by
  unfold densityMoment
  simp only [add_mul]
  exact integral_add (moment_integrable ψ hr 0) (moment_integrable ψ hr 2)

private noncomputable def direction4 (χ : Vec3 → ℝ) (j : Fin 3) (r : Vec3) : ℝ :=
  fderiv ℝ χ r (EuclideanSpace.single j 1)

private noncomputable def trialLinear (ψ : H1State3D) (χ : Vec3 → ℝ) (r : Vec3) : ℝ :=
  rho ψ r * (r 2 * direction4 χ 0 r - r 0 * direction4 χ 2 r)

private noncomputable def trialQuadratic (ψ : H1State3D) (χ : Vec3 → ℝ) (r : Vec3) : ℝ :=
  rho ψ r * ((direction4 χ 0 r) ^ 2 + (direction4 χ 1 r) ^ 2 +
    (direction4 χ 2 r) ^ 2)

private noncomputable def trialValue (P : PhysicalParams) (ψ : H1State3D)
    (χ : Vec3 → ℝ) : ℝ :=
  P.mass * (2 * (∫ r, trialLinear ψ χ r) - (∫ r, trialQuadratic ψ χ r))

private noncomputable def trialValues (P : PhysicalParams) (ψ : H1State3D) : Set ℝ :=
  {v | ∃ χ : Vec3 → ℝ, ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧ v = trialValue P ψ χ}

private lemma trialValues_nonempty (P : PhysicalParams) (ψ : H1State3D) :
    (trialValues P ψ).Nonempty := by
  refine ⟨trialValue P ψ (fun _ => 0), fun _ => 0, contDiff_const, ?_, rfl⟩
  simp [HasCompactSupport, tsupport, Function.support]

private lemma direction_bound4 (χ : Vec3 → ℝ) (hc : ContDiff ℝ 1 χ)
    (hs : HasCompactSupport χ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r j, |direction4 χ j r| ≤ M := by
  have hcont : Continuous (fderiv ℝ χ) := hc.continuous_fderiv (by norm_num)
  have hsup : HasCompactSupport (fderiv ℝ χ) := by
    apply HasCompactSupport.fderiv
    exact hs
  have hcompact : IsCompact (tsupport (fderiv ℝ χ)) := hsup
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro r j
  have hnorm : ‖fderiv ℝ χ r‖ ≤ max C 0 := by
    by_cases h : fderiv ℝ χ r = 0
    · rw [h, norm_zero]
      exact le_max_right _ _
    · exact (hC r (subset_closure (show r ∈ Function.support (fderiv ℝ χ) from h))).trans
        (le_max_left _ _)
  unfold direction4
  rw [← Real.norm_eq_abs]
  apply ((fderiv ℝ χ r).le_opNorm _).trans
  simpa using hnorm

private lemma trial_measurable4 (ψ : H1State3D) (χ : Vec3 → ℝ)
    (hc : ContDiff ℝ 1 χ) :
    AEStronglyMeasurable (trialLinear ψ χ) volume ∧
      AEStronglyMeasurable (trialQuadratic ψ χ) volume := by
  have hd (j : Fin 3) : Continuous (direction4 χ j) :=
    (hc.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hl : Continuous (fun r : Vec3 =>
      r 2 * direction4 χ 0 r - r 0 * direction4 χ 2 r) := by
    exact ((show Continuous (fun r : Vec3 => r 2) by fun_prop).mul
      (hd 0)).sub ((show Continuous (fun r : Vec3 => r 0) by fun_prop).mul (hd 2))
  have hq : Continuous (fun r : Vec3 =>
      (direction4 χ 0 r) ^ 2 + (direction4 χ 1 r) ^ 2 +
        (direction4 χ 2 r) ^ 2) :=
    (((hd 0).pow 2).add ((hd 1).pow 2)).add ((hd 2).pow 2)
  exact ⟨(rho_integrable ψ).aestronglyMeasurable.mul hl.aestronglyMeasurable,
    (rho_integrable ψ).aestronglyMeasurable.mul hq.aestronglyMeasurable⟩

private noncomputable def trialMajorant4 (ψ : H1State3D) (M : ℝ) (r : Vec3) : ℝ :=
  (6 * (M + 1) ^ 2) * (rho ψ r + ‖r‖ ^ 2 * rho ψ r)

private lemma majorant_integrable4 (ψ : H1State3D)
    (hr : MemLp (fun r : Vec3 => (‖r‖ : ℂ) * ψ.psi r) 2 volume) (M : ℝ) :
    Integrable (trialMajorant4 ψ M) volume :=
  ((rho_integrable ψ).add (sigma_moment_integrable ψ hr)).const_mul _

private lemma trial_domination4 (ψ : H1State3D) (χ : Vec3 → ℝ)
    (M : ℝ) (hM : 0 ≤ M) (r : Vec3)
    (hd : ∀ j, |direction4 χ j r| ≤ M * (1 + ‖r‖)) :
    ‖trialLinear ψ χ r‖ ≤ trialMajorant4 ψ M r ∧
      ‖trialQuadratic ψ χ r‖ ≤ trialMajorant4 ψ M r := by
  let B := (M + 1) * (1 + ‖r‖)
  have hn := norm_nonneg r
  have hρ := rho_nonneg ψ r
  have hb : 0 ≤ B := by unfold B; positivity
  have hB (j : Fin 3) : |direction4 χ j r| ≤ B := by
    unfold B
    linarith [hd j]
  have hcoord (j : Fin 3) : |r j| ≤ B := by
    unfold B
    nlinarith [coordinate_bound r j, mul_nonneg hM hn]
  have hs (j : Fin 3) : (direction4 χ j r) ^ 2 ≤ B ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hB j) 2
    simpa only [sq_abs] using h
  have hp (i j : Fin 3) : |r i * direction4 χ j r| ≤ B ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul (hcoord i) (hB j) (abs_nonneg _) hb
  have hmajor : rho ψ r * (3 * B ^ 2) ≤ trialMajorant4 ψ M r := by
    have haux : (1 + ‖r‖) ^ 2 ≤ 2 * (1 + ‖r‖ ^ 2) := by
      nlinarith [sq_nonneg (‖r‖ - 1)]
    have h := mul_le_mul_of_nonneg_left haux
      (show 0 ≤ 3 * (M + 1) ^ 2 * rho ψ r by positivity)
    unfold trialMajorant4 B
    linarith only [h]
  constructor
  · unfold trialLinear
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hρ]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hρ) hmajor
    rw [sub_eq_add_neg]
    apply (abs_add_le _ _).trans
    rw [abs_neg]
    linarith [hp 2 0, hp 0 2, sq_nonneg B]
  · unfold trialQuadratic
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hρ) hmajor
    linarith [hs 0, hs 1, hs 2]

private lemma trial_integrable (ψ : H1State3D)
    (hr : MemLp (fun r : Vec3 => (‖r‖ : ℂ) * ψ.psi r) 2 volume)
    (χ : Vec3 → ℝ) (hc : ContDiff ℝ 1 χ) (hs : HasCompactSupport χ) :
    Integrable (trialLinear ψ χ) volume ∧ Integrable (trialQuadratic ψ χ) volume := by
  obtain ⟨M, hM, hd⟩ := direction_bound4 χ hc hs
  have hb (r : Vec3) := trial_domination4 ψ χ M hM r (fun j =>
    (hd r j).trans (by nlinarith [mul_nonneg hM (norm_nonneg r)]))
  obtain ⟨hl, hq⟩ := trial_measurable4 ψ χ hc
  have hi := majorant_integrable4 ψ hr M
  exact ⟨hi.mono' hl (Eventually.of_forall fun r => (hb r).1),
    hi.mono' hq (Eventually.of_forall fun r => (hb r).2)⟩

private lemma trial_upper_bound (P : PhysicalParams) (ψ : H1State3D)
    (hr : MemLp (fun r : Vec3 => (‖r‖ : ℂ) * ψ.psi r) 2 volume)
    (χ : Vec3 → ℝ) (hc : ContDiff ℝ 1 χ) (hs : HasCompactSupport χ) :
    trialValue P ψ χ ≤ inertiaRigidY P ψ := by
  obtain ⟨hl, hq⟩ := trial_integrable ψ hr χ hc hs
  have hi : Integrable
      (fun r : Vec3 => ((r 0) ^ 2 + (r 2) ^ 2) * rho ψ r) volume := by
    simp only [add_mul]
    exact (moment_integrable ψ hr 0).add (moment_integrable ψ hr 2)
  have hpoint : ∀ r : Vec3,
      2 * trialLinear ψ χ r - trialQuadratic ψ χ r ≤
        ((r 0) ^ 2 + (r 2) ^ 2) * rho ψ r := by
    intro r
    have hsq :
        2 * (r 2 * direction4 χ 0 r - r 0 * direction4 χ 2 r) -
          ((direction4 χ 0 r) ^ 2 + (direction4 χ 1 r) ^ 2 +
            (direction4 χ 2 r) ^ 2) ≤ (r 0) ^ 2 + (r 2) ^ 2 := by
      nlinarith [sq_nonneg (direction4 χ 0 r - r 2),
        sq_nonneg (direction4 χ 1 r), sq_nonneg (direction4 χ 2 r + r 0)]
    unfold trialLinear trialQuadratic
    linarith only [mul_le_mul_of_nonneg_right hsq (rho_nonneg ψ r)]
  have hm := integral_mono ((hl.const_mul 2).sub hq) hi hpoint
  change (∫ r, 2 * trialLinear ψ χ r - trialQuadratic ψ χ r) ≤
    densityMoment ψ (fun r => (r 0) ^ 2 + (r 2) ^ 2) at hm
  rw [integral_sub (hl.const_mul 2) hq, integral_const_mul] at hm
  exact mul_le_mul_of_nonneg_left hm P.hmass.le

private lemma trial_bddAbove (P : PhysicalParams) (ψ : H1State3D)
    (hr : MemLp (fun r : Vec3 => (‖r‖ : ℂ) * ψ.psi r) 2 volume) :
    BddAbove (trialValues P ψ) := by
  refine ⟨inertiaRigidY P ψ, ?_⟩
  rintro v ⟨χ, hc, hs, rfl⟩
  exact trial_upper_bound P ψ hr χ hc hs

private noncomputable def quadTrial4 (α : ℝ) (r : Vec3) : ℝ :=
  α * r 0 * r 2

private lemma quad_direction4 (α : ℝ) (r : Vec3) :
    direction4 (quadTrial4 α) 0 r = α * r 2 ∧
    direction4 (quadTrial4 α) 1 r = 0 ∧
    direction4 (quadTrial4 α) 2 r = α * r 0 := by
  let X : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let Z : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj 2
  have h := ((α • X).hasFDerivAt (x := r)).mul (Z.hasFDerivAt (x := r))
  have he : fderiv ℝ (quadTrial4 α) r =
      (α • X) r • Z + Z r • (α • X) := h.fderiv
  have hd (j : Fin 3) :
      direction4 (quadTrial4 α) j r =
        α * r 0 * (EuclideanSpace.single j (1 : ℝ) : Vec3) 2 +
        r 2 * (α * (EuclideanSpace.single j (1 : ℝ) : Vec3) 0) := by
    unfold direction4
    rw [he]
    rfl
  simp [hd, EuclideanSpace.single]
  <;> ring

private lemma compact_of_ball4 (f : Vec3 → ℝ) (R : ℝ)
    (h : ∀ r, R ≤ ‖r‖ → f r = 0) : HasCompactSupport f := by
  have hs : Function.support f ⊆ Metric.closedBall 0 R := by
    intro r hr
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_ge fun hr' => hr (h r hr')
  exact (isCompact_closedBall (0 : Vec3) R).of_isClosed_subset isClosed_closure
    (closure_minimal hs Metric.isClosed_closedBall)

private noncomputable def rescaleTrial4 (g : Vec3 → ℝ) (R : ℝ) (r : Vec3) : ℝ :=
  R ^ 2 * g (R⁻¹ • r)

private lemma rescale_direction4 (g : Vec3 → ℝ) (hg : ContDiff ℝ 1 g)
    {R : ℝ} (hR : 0 < R) (r : Vec3) (j : Fin 3) :
    direction4 (rescaleTrial4 g R) j r = R * direction4 g j (R⁻¹ • r) := by
  let S : Vec3 →L[ℝ] Vec3 := R⁻¹ • ContinuousLinearMap.id ℝ Vec3
  let T : ℝ →L[ℝ] ℝ := R ^ 2 • ContinuousLinearMap.id ℝ ℝ
  have hd := (hg.differentiable (by norm_num) (S r)).hasFDerivAt
  have h := T.hasFDerivAt.comp r (hd.comp r S.hasFDerivAt)
  unfold direction4
  change fderiv ℝ (T ∘ g ∘ S) r (EuclideanSpace.single j 1) = _
  rw [h.fderiv]
  simp [T, S, smul_eq_mul, map_smul]
  <;> field_simp
  <;> ring

private lemma cutoff_family4 (α : ℝ) :
    ∃ (χ : ℕ → Vec3 → ℝ) (M : ℝ), 0 ≤ M ∧
      (∀ n, ContDiff ℝ 1 (χ n) ∧ HasCompactSupport (χ n)) ∧
      (∀ n r j, |direction4 (χ n) j r| ≤ M * (1 + ‖r‖)) ∧
      ∀ r, ∀ᶠ n in atTop, ∀ j,
        direction4 (χ n) j r = direction4 (quadTrial4 α) j r := by
  let b : ContDiffBump (0 : Vec3) := ⟨1, 2, by norm_num, by norm_num⟩
  let g : Vec3 → ℝ := fun r => quadTrial4 α r * b r
  have hb : ContDiff ℝ 1 (fun r => b r) := b.contDiff
  have hq : ContDiff ℝ 1 (quadTrial4 α) := by
    let X : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj 0
    let Z : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj 2
    exact (contDiff_const.mul X.contDiff).mul Z.contDiff
  have hg : ContDiff ℝ 1 g := hq.mul hb
  have hg0 (r : Vec3) (hr : 2 ≤ ‖r‖) : g r = 0 := by
    have h : b.rOut ≤ dist r 0 := by
      rw [dist_zero_right]
      exact hr
    unfold g
    rw [b.zero_of_le_dist h, mul_zero]
  have hgs := compact_of_ball4 g 2 hg0
  obtain ⟨C, hC, hbound⟩ := direction_bound4 g hg hgs
  let R : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hR (n : ℕ) : 0 < R n := by unfold R; positivity
  let χ : ℕ → Vec3 → ℝ := fun n => rescaleTrial4 g (R n)
  have hχ (n : ℕ) : ContDiff ℝ 1 (χ n) ∧ HasCompactSupport (χ n) := by
    constructor
    · let S : Vec3 →L[ℝ] Vec3 := (R n)⁻¹ • ContinuousLinearMap.id ℝ Vec3
      exact contDiff_const.mul (hg.comp S.contDiff)
    · apply compact_of_ball4 _ (2 * R n)
      intro r hr
      have hnr : 2 ≤ ‖(R n)⁻¹ • r‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hR n)),
          ← div_eq_inv_mul, le_div_iff₀ (hR n)]
        exact hr
      dsimp only [χ, rescaleTrial4]
      rw [hg0 _ hnr, mul_zero]
  have he (n : ℕ) (r : Vec3) (hr : ‖r‖ < R n) :
      χ n r = quadTrial4 α r := by
    have hnr : (R n)⁻¹ • r ∈ Metric.closedBall (0 : Vec3) b.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (hR n)), ← div_eq_inv_mul]
      change ‖r‖ / R n ≤ 1
      exact (div_le_one (hR n)).mpr hr.le
    dsimp only [χ, rescaleTrial4, g]
    rw [b.one_of_mem_closedBall hnr, mul_one]
    simp only [quadTrial4, PiLp.smul_apply, smul_eq_mul]
    have hn := (hR n).ne'
    field_simp
    <;> ring
  have he' (n : ℕ) (r : Vec3) (hr : ‖r‖ < R n) (j : Fin 3) :
      direction4 (χ n) j r = direction4 (quadTrial4 α) j r := by
    have hev : χ n =ᶠ[𝓝 r] quadTrial4 α := by
      filter_upwards [continuous_norm.continuousAt.eventually
        (gt_mem_nhds hr)] with u hu
      exact he n u hu
    unfold direction4
    rw [hev.fderiv_eq]
  let M := C + |α|
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨χ, M, hM, hχ, ?_, ?_⟩
  · intro n r j
    by_cases hr : ‖r‖ < R n
    · rw [he' n r hr j]
      obtain ⟨hx, hy, hz⟩ := quad_direction4 α r
      have haux (i : Fin 3) : |α * r i| ≤ M * (1 + ‖r‖) := by
        rw [abs_mul]
        exact mul_le_mul (by unfold M; linarith)
          (by linarith [coordinate_bound r i]) (abs_nonneg _) hM
      have hj : j = 0 ∨ j = 1 ∨ j = 2 := by
        have h := j.isLt
        omega
      rcases hj with rfl | rfl | rfl
      · rw [hx]
        exact haux 2
      · rw [hy, abs_zero]
        positivity
      · rw [hz]
        exact haux 0
    · change |direction4 (rescaleTrial4 g (R n)) j r| ≤ _
      rw [rescale_direction4 g hg (hR n), abs_mul, abs_of_pos (hR n)]
      calc
        _ ≤ R n * C := mul_le_mul_of_nonneg_left (hbound _ _) (hR n).le
        _ ≤ (1 + ‖r‖) * M := mul_le_mul (by linarith)
          (by unfold M; linarith [abs_nonneg α]) hC (by positivity)
        _ = _ := mul_comm _ _
  · intro r
    obtain ⟨N, hN⟩ := exists_nat_gt ‖r‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact he' n r (by unfold R; linarith)

private lemma cutoff_trial_limit (P : PhysicalParams) (ψ : H1State3D)
    (hr : MemLp (fun r : Vec3 => (‖r‖ : ℂ) * ψ.psi r) 2 volume)
    (α : ℝ) :
    ∃ χ : ℕ → Vec3 → ℝ,
      (∀ n, ContDiff ℝ 1 (χ n) ∧ HasCompactSupport (χ n)) ∧
      Tendsto (fun n => trialValue P ψ (χ n)) atTop
        (𝓝 (P.mass *
          (2 * α * (densityMoment ψ (fun r => (r 2) ^ 2) -
            densityMoment ψ (fun r => (r 0) ^ 2)) -
           α ^ 2 * (densityMoment ψ (fun r => (r 2) ^ 2) +
            densityMoment ψ (fun r => (r 0) ^ 2))))) := by
  obtain ⟨χ, M, hM, hχ, hd, he⟩ := cutoff_family4 α
  refine ⟨χ, hχ, ?_⟩
  let l : Vec3 → ℝ := fun r =>
    α * ((r 2) ^ 2 * rho ψ r - (r 0) ^ 2 * rho ψ r)
  let q : Vec3 → ℝ := fun r =>
    α ^ 2 * ((r 2) ^ 2 * rho ψ r + (r 0) ^ 2 * rho ψ r)
  have hi := majorant_integrable4 ψ hr M
  have hb (n : ℕ) (r : Vec3) :=
    trial_domination4 ψ (χ n) M hM r (hd n r)
  have hmeas (n : ℕ) := trial_measurable4 ψ (χ n) (hχ n).1
  have heq (r : Vec3) : ∀ᶠ n in atTop,
      trialLinear ψ (χ n) r = l r ∧ trialQuadratic ψ (χ n) r = q r := by
    filter_upwards [he r] with n hn
    obtain ⟨hx, hy, hz⟩ := quad_direction4 α r
    unfold trialLinear trialQuadratic l q
    rw [hn 0, hn 1, hn 2, hx, hy, hz]
    constructor <;> ring
  have hl : Tendsto (fun n => ∫ r, trialLinear ψ (χ n) r) atTop (𝓝 (∫ r, l r)) := by
    apply tendsto_integral_of_dominated_convergence (trialMajorant4 ψ M)
      (fun n => (hmeas n).1) hi
    · exact fun n => Eventually.of_forall fun r => (hb n r).1
    · exact Eventually.of_forall fun r =>
        tendsto_const_nhds.congr' ((heq r).mono fun _ h => h.1.symm)
  have hq : Tendsto (fun n => ∫ r, trialQuadratic ψ (χ n) r) atTop
      (𝓝 (∫ r, q r)) := by
    apply tendsto_integral_of_dominated_convergence (trialMajorant4 ψ M)
      (fun n => (hmeas n).2) hi
    · exact fun n => Eventually.of_forall fun r => (hb n r).2
    · exact Eventually.of_forall fun r =>
        tendsto_const_nhds.congr' ((heq r).mono fun _ h => h.2.symm)
  have hl' : (∫ r, l r) = α * (densityMoment ψ (fun r => (r 2) ^ 2) -
      densityMoment ψ (fun r => (r 0) ^ 2)) := by
    unfold l densityMoment
    rw [integral_const_mul, integral_sub (moment_integrable ψ hr 2)
      (moment_integrable ψ hr 0)]
  have hq' : (∫ r, q r) = α ^ 2 * (densityMoment ψ (fun r => (r 2) ^ 2) +
      densityMoment ψ (fun r => (r 0) ^ 2)) := by
    unfold q densityMoment
    rw [integral_const_mul, integral_add (moment_integrable ψ hr 2)
      (moment_integrable ψ hr 0)]
  rw [hl'] at hl
  rw [hq'] at hq
  unfold trialValue
  simpa only [mul_assoc] using
    (((hl.const_mul (2 : ℝ)).sub hq).const_mul P.mass)

private lemma thomson_bounds (P : PhysicalParams) (ψ : H1State3D)
    (hr : MemLp (fun r : Vec3 => (‖r‖ : ℂ) * ψ.psi r) 2 volume)
    (hm : 0 < densityMoment ψ (fun r => (r 0) ^ 2 + (r 2) ^ 2)) :
    inertiaIrrotY P ψ ≤ thomsonSusceptibilityY P ψ ∧
      thomsonSusceptibilityY P ψ ≤ inertiaRigidY P ψ := by
  change inertiaIrrotY P ψ ≤ sSup (trialValues P ψ) ∧
    sSup (trialValues P ψ) ≤ inertiaRigidY P ψ
  constructor
  · let mx := densityMoment ψ (fun r => (r 0) ^ 2)
    let mz := densityMoment ψ (fun r => (r 2) ^ 2)
    let α := (mz - mx) / (mz + mx)
    have hpos : 0 < mz + mx := by
      rw [moment_add ψ hr] at hm
      dsimp [mz, mx]
      linarith
    obtain ⟨χ, hχ, ht⟩ := cutoff_trial_limit P ψ hr α
    have hle : ∀ n, trialValue P ψ (χ n) ≤ sSup (trialValues P ψ) := by
      intro n
      exact le_csSup (trial_bddAbove P ψ hr)
        ⟨χ n, (hχ n).1, (hχ n).2, rfl⟩
    have hlim := le_of_tendsto ht (Eventually.of_forall hle)
    have he : inertiaIrrotY P ψ =
        P.mass * (2 * α * (mz - mx) - α ^ 2 * (mz + mx)) := by
      change P.mass * (mz - mx) ^ 2 / (mz + mx) = _
      unfold α
      field_simp
      <;> ring
    rw [he]
    exact hlim
  · apply csSup_le (trialValues_nonempty P ψ)
    rintro v ⟨χ, hc, hs, rfl⟩
    exact trial_upper_bound P ψ hr χ hc hs

theorem theorem_4_b_compass_tilt_and_inertia_proof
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
      thomsonSusceptibilityY P ψ0 ≤ inertiaRigidY P ψ0) := by
  have h := rotate_second P V haxi ψ0 hE
  refine ⟨h.deriv_eq, ?_, thomson_bounds P ψ0⟩
  intro hs
  have hk := kappa_axis P ψ0 hs
  refine ⟨hk, ?_⟩
  intro ht
  apply no_min_of_negative_second h
  linarith

private noncomputable def scissorsPoly (u : ℝ) : ℝ :=
  1 - 9 * u + 22 * u ^ 2 - 16 * u ^ 3

private lemma scissors_poly_bound {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    |scissorsPoly u - (1 - 3 * u)| ≤ 22 * u := by
  have h₁ : -22 ≤ -6 + 22 * u - 16 * u ^ 2 := by
    nlinarith [mul_nonneg hu (sub_nonneg.mpr hu')]
  have h₂ : -6 + 22 * u - 16 * u ^ 2 ≤ 22 := by
    nlinarith [sq_nonneg u]
  have he : scissorsPoly u - (1 - 3 * u) = u * (-6 + 22 * u - 16 * u ^ 2) := by
    unfold scissorsPoly
    ring
  rw [he, abs_mul, abs_of_nonneg hu]
  calc
    _ ≤ u * 22 := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨h₁, h₂⟩) hu
    _ = 22 * u := mul_comm _ _

private lemma scissors_axis (P : PhysicalParams) (ψ : H1State3D)
    (hs : IsAxisymmetricSpectral ψ) :
    scissorsDipolarS P ψ =
      (P.Cdd / 2) *
        ((∫ k : Vec3,
          (1 - 9 * kHatZSq k + 22 * (kHatZSq k) ^ 2 - 16 * (kHatZSq k) ^ 3) *
            ‖rhoHat ψ k‖ ^ 2) / (2 * Real.pi) ^ 3) := by
  have h := spectral_axis_reduce ψ hs
    (fun p => (1 - 2 * p.2.2) * (p.1 + p.2.2 - 8 * p.1 * p.2.2))
    (fun p => (1 / 2) * scissorsPoly p.2.2)
    (by unfold scissorsPoly; fun_prop) (1 / 2) (-5) 8 (by
      intro x y z he
      dsimp [scissorsPoly]
      linear_combination (1 / 2 - 5 * z + 8 * z ^ 2) * he)
  rw [spectral_smul] at h
  change P.Cdd *
    (spectralIntegral ψ
      (fun p => (1 - 2 * p.2.2) * (p.1 + p.2.2 - 8 * p.1 * p.2.2)) /
      (2 * Real.pi) ^ 3) =
    P.Cdd / 2 * (spectralIntegral ψ (fun p => scissorsPoly p.2.2) /
      (2 * Real.pi) ^ 3)
  rw [h]
  ring

private lemma spectral_scissors_error (ψ : H1State3D) :
    |spectralIntegral ψ (fun p => scissorsPoly p.2.2) -
      spectralIntegral ψ (fun p => 1 - 3 * p.2.2)| ≤
      22 * spectralIntegral ψ (fun p => p.2.2) := by
  have hf : Continuous (fun p : SpectralPoint => scissorsPoly p.2.2) := by
    unfold scissorsPoly
    fun_prop
  have hg : Continuous (fun p : SpectralPoint => 1 - 3 * p.2.2) := by fun_prop
  have hz : Continuous (fun p : SpectralPoint => p.2.2) := by fun_prop
  rw [← spectral_sub ψ hf hg, ← spectral_smul ψ 22]
  unfold spectralIntegral
  refine abs_integral_le_integral_abs.trans ?_
  apply integral_mono (spectral_integrable ψ
    (f := fun p => scissorsPoly p.2.2 - (1 - 3 * p.2.2)) (hf.sub hg)).abs
    (spectral_integrable ψ (f := fun p => 22 * p.2.2) (continuous_const.mul hz))
  intro k
  change |(scissorsPoly (kHatZSq k) - (1 - 3 * kHatZSq k)) *
      ‖rhoHat ψ k‖ ^ 2| ≤ 22 * kHatZSq k * ‖rhoHat ψ k‖ ^ 2
  rw [abs_mul, abs_of_nonneg (sq_nonneg ‖rhoHat ψ k‖)]
  exact mul_le_mul_of_nonneg_right
    (scissors_poly_bound (kHatZSq_nonneg k) (kHatZSq_le_one k)) (sq_nonneg _)

private lemma spectral_dipolar_identity (P : PhysicalParams) (ψ : H1State3D) :
    -3 * dipolarEnergy P ψ =
      (P.Cdd / 2) * (spectralIntegral ψ (fun p => 1 - 3 * p.2.2) /
        (2 * Real.pi) ^ 3) := by
  have he : spectralIntegral ψ (fun p => 1 - 3 * p.2.2) =
      -3 * spectralIntegral ψ (fun p => p.2.2 - 1 / 3) := by
    rw [← spectral_smul]
    apply spectral_congr
    intro k _
    ring
  rw [he]
  change -3 * (P.Cdd / 2 *
    (spectralIntegral ψ (fun p => p.2.2 - 1 / 3) / (2 * Real.pi) ^ 3)) = _
  ring

private lemma spectral_fraction_identity (ψ : H1State3D) (hm : 0 < mass ψ) :
    spectralIntegral ψ (fun p => p.2.2) =
      axialSpectralFraction ψ * spectralIntegral ψ (fun _ => 1) ∧
    spectralIntegral ψ (fun p => 1 - 3 * p.2.2) =
      (1 - 3 * axialSpectralFraction ψ) * spectralIntegral ψ (fun _ => 1) ∧
    0 < spectralIntegral ψ (fun _ => 1) := by
  have hπ : 0 < (2 * Real.pi) ^ 3 := by positivity
  have hρ := rhoL2Sq_pos_of_mass_pos hm
  have h₀ : spectralIntegral ψ (fun _ => 1) = rhoL2Sq ψ * (2 * Real.pi) ^ 3 := by
    unfold spectralIntegral
    simp only [one_mul]
    exact (div_eq_iff hπ.ne').mp (plancherel3_rho ψ).2
  have h₁ : spectralIntegral ψ (fun p => p.2.2) =
      axialSpectralFraction ψ * spectralIntegral ψ (fun _ => 1) := by
    rw [h₀]
    change spectralIntegral ψ (fun p => p.2.2) =
      ((spectralIntegral ψ (fun p => p.2.2) / (2 * Real.pi) ^ 3) / rhoL2Sq ψ) *
        (rhoL2Sq ψ * (2 * Real.pi) ^ 3)
    field_simp
  refine ⟨h₁, ?_, h₀.symm ▸ mul_pos hρ hπ⟩
  rw [spectral_sub ψ (f := fun _ => 1) (g := fun p => 3 * p.2.2)
    continuous_const (by fun_prop), spectral_smul, h₁]
  ring

private lemma scissors_prolate (P : PhysicalParams) (ψ : H1State3D)
    (hm : 0 < mass ψ) (hc : 0 < P.Cdd) (hs : IsAxisymmetricSpectral ψ)
    (hη : axialSpectralFraction ψ < 1 / 3) :
    |scissorsDipolarS P ψ / (-3 * dipolarEnergy P ψ) - 1| ≤
      22 * axialSpectralFraction ψ / (1 - 3 * axialSpectralFraction ψ) := by
  let A := spectralIntegral ψ (fun p => scissorsPoly p.2.2)
  let B := spectralIntegral ψ (fun p => 1 - 3 * p.2.2)
  let M := spectralIntegral ψ (fun _ => 1)
  let η := axialSpectralFraction ψ
  have hp : 0 < (2 * Real.pi) ^ 3 := by positivity
  obtain ⟨hz, hB, hM⟩ := spectral_fraction_identity ψ hm
  change B = (1 - 3 * η) * M at hB
  change 0 < M at hM
  have hη' : 0 < 1 - 3 * η := by dsimp [η]; linarith
  have hBp : 0 < B := hB.symm ▸ mul_pos hη' hM
  have herr : |A - B| ≤ 22 * η * M := by
    have h := spectral_scissors_error ψ
    rw [hz] at h
    change |A - B| ≤ 22 * (η * M) at h
    simpa only [mul_assoc] using h
  rw [scissors_axis P ψ hs, spectral_dipolar_identity P ψ]
  change |(P.Cdd / 2 * (A / (2 * Real.pi) ^ 3)) /
    (P.Cdd / 2 * (B / (2 * Real.pi) ^ 3)) - 1| ≤ 22 * η / (1 - 3 * η)
  have he : (P.Cdd / 2 * (A / (2 * Real.pi) ^ 3)) /
      (P.Cdd / 2 * (B / (2 * Real.pi) ^ 3)) - 1 = (A - B) / B := by
    field_simp
    <;> ring
  rw [he, abs_div, abs_of_pos hBp]
  apply (div_le_iff₀ hBp).mpr
  calc
    |A - B| ≤ 22 * η * M := herr
    _ = 22 * η / (1 - 3 * η) * B := by
      rw [hB, ← mul_assoc, div_mul_cancel₀ _ hη'.ne']

private lemma normalized_quotient4 (a b r : ℝ) (hr : r ≠ 0) :
    a / b = (a / r) / (b / r) := by
  by_cases hb : b = 0
  · simp [hb]
  · field_simp

private lemma hyp_integral_second (ψ : H1State3D) :
    Twice
      (fun η : ℝ => ∫ k : Vec3,
        (((-Real.sinh η * k 0 + Real.cosh η * k 2) ^ 2 /
          ((Real.cosh η * k 0 - Real.sinh η * k 2) ^ 2 + (k 1) ^ 2 +
            (-Real.sinh η * k 0 + Real.cosh η * k 2) ^ 2)) - 1 / 3) *
          ‖rhoHat ψ k‖ ^ 2) 0
      (2 * ∫ k : Vec3, (1 - 2 * kHatZSq k) *
        (kHatXSq k + kHatZSq k - 8 * kHatXSq k * kHatZSq k) *
          ‖rhoHat ψ k‖ ^ 2) := by
  let s := Jet4.scalar Real.sinh Real.cosh Real.sinh
    deriv_sinh4 deriv_cosh4 Real.continuous_sinh
  let c := Jet4.scalar Real.cosh Real.sinh Real.cosh
    deriv_cosh4 deriv_sinh4 Real.continuous_cosh
  let n := (((s.mul s).mul xJet4).add ((c.mul c).mul zJet4)).sub
    (((scalarJet4 2).mul (s.mul c)).mul crossJet4)
  let d := (oneJet4.add
    ((((c.mul c).add (s.mul s)).sub oneJet4).mul (xJet4.add zJet4))).sub
      (((scalarJet4 4).mul (s.mul c)).mul crossJet4)
  refine kernel_quotient4 ψ 0 2 n d ?_
    (fun η k => (-Real.sinh η * k 0 + Real.cosh η * k 2) ^ 2 /
      ((Real.cosh η * k 0 - Real.sinh η * k 2) ^ 2 + (k 1) ^ 2 +
        (-Real.sinh η * k 0 + Real.cosh η * k 2) ^ 2))
    (fun k => (1 - 2 * kHatZSq k) *
      (kHatXSq k + kHatZSq k - 8 * kHatXSq k * kHatZSq k)) ?_ ?_
  · intro p
    simp [d, s, c, oneJet4, zJet4, xJet4, crossJet4, scalarJet4,
      Jet4.add, Jet4.sub, Jet4.mul, Jet4.scalar, Jet4.fixed]
  · intro η k hk
    have hr := (rSq_pos_of_ne_zero hk).ne'
    rw [normalized_quotient4 _ _ (rSq k) hr]
    dsimp [n, d, s, c, oneJet4, zJet4, xJet4, crossJet4, scalarJet4,
      Jet4.add, Jet4.sub, Jet4.mul, Jet4.scalar, Jet4.fixed, kernelPoint4]
    simp only [kHatXSq, kHatZSq, if_neg hr]
    congr 1
    · field_simp
      <;> ring
    · field_simp
      <;> unfold rSq
      <;> ring
  · intro k hk
    have hr := (rSq_pos_of_ne_zero hk).ne'
    have hw : (k 0 * k 2 / rSq k) ^ 2 = kHatXSq k * kHatZSq k := by
      simp only [kHatXSq, kHatZSq, if_neg hr]
      ring
    simp only [n, d, s, c, oneJet4, zJet4, xJet4, crossJet4, scalarJet4,
      Jet4.add, Jet4.sub, Jet4.mul, Jet4.scalar, Jet4.fixed, kernelPoint4,
      Real.sinh_zero, Real.cosh_zero]
    linear_combination (32 * kHatZSq k - 16) * hw

private lemma hyp_second (P : PhysicalParams) (V : TrapParams) (haxi : V.IsAxisym)
    (ψ : SigmaState3D) :
    deriv (deriv (hypShearEnergy P V ψ.toH1State3D)) 0 =
      (V.omegaPerp ^ 2 + V.omegaZ ^ 2) * inertiaRigidY P ψ.toH1State3D +
        4 * (kineticJ P ψ.toH1State3D 0 + kineticJ P ψ.toH1State3D 2) +
        scissorsDipolarS P ψ.toH1State3D := by
  let φ := ψ.toH1State3D
  let mx := densityMoment φ (fun r => (r 0) ^ 2)
  let my := densityMoment φ (fun r => (r 1) ^ 2)
  let mz := densityMoment φ (fun r => (r 2) ^ 2)
  let mxz := densityMoment φ (fun r => r 0 * r 2)
  let G := ∫ r : Vec3, (ψ.grad r 0 * star (ψ.grad r 2)).re
  have hk := (Twice.const 0 (kineticJ P φ 1)).add
    ((twice_cosh_sq.add twice_sinh_sq).mul_const
      (kineticJ P φ 0 + kineticJ P φ 2))
  have hk' := hk.sub
    ((twice_two_sinh_cosh.mul_const (P.hbar ^ 2 / P.mass)).mul_const G)
  have hx := ((twice_cosh_sq.const_mul (V.omegaX ^ 2)).add
    (twice_sinh_sq.const_mul (V.omegaZ ^ 2))).mul_const mx
  have hz := ((twice_sinh_sq.const_mul (V.omegaX ^ 2)).add
    (twice_cosh_sq.const_mul (V.omegaZ ^ 2))).mul_const mz
  have hxz := (twice_two_sinh_cosh.mul_const
    (V.omegaX ^ 2 + V.omegaZ ^ 2)).mul_const mxz
  have hv := ((hx.add hz).add hxz).const_mul (P.mass / 2)
  have h₁ := (hk'.add (Twice.const 0 (P.mass / 2 * V.omegaY ^ 2 * my))).add hv
  have h₂ := (h₁.add (Twice.const 0 (contactEnergy P φ))).add
    (Twice.const 0 (lhyEnergy P φ))
  have h₃ := h₂.add (((hyp_integral_second φ).div_const
    ((2 * Real.pi) ^ 3)).const_mul (P.Cdd / 2))
  have h := h₃.congr (g := hypShearEnergy P V φ)
    (Eventually.of_forall fun η => (hypShearEnergy_explicit P V haxi ψ η).2.2)
  change deriv (deriv (hypShearEnergy P V φ)) 0 = _
  rw [h.deriv_eq]
  unfold inertiaRigidY TrapParams.omegaPerp scissorsDipolarS
  rw [moment_add ψ.toH1State3D ψ.memLp_r]
  dsimp [mx, mz, φ]
  ring

theorem theorem_4_c_hyperbolic_scissors_proof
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
          (1 - 3 * axialSpectralFraction ψ0.toH1State3D)) := by
  refine ⟨?_, hyp_second P V haxi ψ0, scissors_axis P ψ0.toH1State3D,
    scissors_prolate P ψ0.toH1State3D hmass⟩
  intro η
  have h := hypShearEnergy_explicit P V haxi ψ0 η
  exact ⟨h.1, h.2.1⟩

end DipolarFluid
