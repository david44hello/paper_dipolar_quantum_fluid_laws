-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DipolarFluid.Defs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

open scoped Classical
open MeasureTheory Filter Topology

@[expose] public section

namespace DipolarFluid

/-!
# Shared Algebraic, Spectral, and Analytic Core Lemmas

All lemmas in this file are proved unconditionally from Lean's three standard axioms.
-/

/-! ## 1. Spectral Coordinate Bounds -/

lemma rPerpSq_nonneg (r : Vec3) : 0 ≤ rPerpSq r := by
  unfold rPerpSq; positivity

lemma rSq_nonneg (r : Vec3) : 0 ≤ rSq r := by
  unfold rSq; positivity

lemma rSq_eq_rPerpSq_add (r : Vec3) : rSq r = rPerpSq r + (r 2) ^ 2 := by
  unfold rSq rPerpSq; ring

lemma rSq_eq_zero_iff (r : Vec3) : rSq r = 0 ↔ r = 0 := by
  constructor
  · intro h
    ext i
    unfold rSq at h
    have h0 : (r 0) ^ 2 = 0 := by nlinarith [sq_nonneg (r 0), sq_nonneg (r 1), sq_nonneg (r 2)]
    have h1 : (r 1) ^ 2 = 0 := by nlinarith [sq_nonneg (r 0), sq_nonneg (r 1), sq_nonneg (r 2)]
    have h2 : (r 2) ^ 2 = 0 := by nlinarith [sq_nonneg (r 0), sq_nonneg (r 1), sq_nonneg (r 2)]
    fin_cases i
    · exact sq_eq_zero_iff.mp h0
    · exact sq_eq_zero_iff.mp h1
    · exact sq_eq_zero_iff.mp h2
  · rintro rfl
    unfold rSq; simp

lemma rSq_pos_of_ne_zero {r : Vec3} (hr : r ≠ 0) : 0 < rSq r :=
  lt_of_le_of_ne (rSq_nonneg r) (Ne.symm (mt (rSq_eq_zero_iff r).mp hr))

lemma kHatZSq_nonneg (k : Vec3) : 0 ≤ kHatZSq k := by
  unfold kHatZSq
  split_ifs with h
  · exact le_rfl
  · exact div_nonneg (sq_nonneg _) (rSq_nonneg k)

lemma kHatZSq_le_one (k : Vec3) : kHatZSq k ≤ 1 := by
  unfold kHatZSq
  split_ifs with h
  · norm_num
  · have hpos : 0 < rSq k := lt_of_le_of_ne (rSq_nonneg k) (Ne.symm h)
    rw [div_le_one hpos, rSq_eq_rPerpSq_add]
    linarith [rPerpSq_nonneg k]

lemma kHatXSq_nonneg (k : Vec3) : 0 ≤ kHatXSq k := by
  unfold kHatXSq; split_ifs; exact le_rfl; exact div_nonneg (sq_nonneg _) (rSq_nonneg k)

lemma kHatYSq_nonneg (k : Vec3) : 0 ≤ kHatYSq k := by
  unfold kHatYSq; split_ifs; exact le_rfl; exact div_nonneg (sq_nonneg _) (rSq_nonneg k)

lemma kHatPerpSq_nonneg (k : Vec3) : 0 ≤ kHatPerpSq k := by
  unfold kHatPerpSq; split_ifs; exact le_rfl; exact div_nonneg (rPerpSq_nonneg k) (rSq_nonneg k)

lemma kHatXSq_add_kHatYSq (k : Vec3) : kHatXSq k + kHatYSq k = kHatPerpSq k := by
  unfold kHatXSq kHatYSq kHatPerpSq rPerpSq
  split_ifs with h
  · ring
  · rw [← add_div]

lemma kHatPerpSq_add_kHatZSq {k : Vec3} (hk : k ≠ 0) :
    kHatPerpSq k + kHatZSq k = 1 := by
  have hne : rSq k ≠ 0 := mt (rSq_eq_zero_iff k).mp hk
  unfold kHatPerpSq kHatZSq
  rw [ite_eq_right_iff.mpr (fun h => (hne h).elim),
      ite_eq_right_iff.mpr (fun h => (hne h).elim),
      ← add_div, ← rSq_eq_rPerpSq_add, div_self hne]

lemma kHatPerpSq_eq_one_sub {k : Vec3} (hk : k ≠ 0) :
    kHatPerpSq k = 1 - kHatZSq k := by
  linarith [kHatPerpSq_add_kHatZSq hk]

/-! ## 2. Exact Algebraic Identities (Theorems 1, 3, 4, 5) -/

/-- Exact algebraic identity for the LHY energy `ρ^{5/2}` (Eq. (5.4), Theorem 3(b)). -/
lemma lhy_algebraic_identity {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (2 / 5 : ℝ) * a ^ ((5 : ℝ) / 2) - (2 / 5) * b ^ ((5 : ℝ) / 2) -
      b ^ ((3 : ℝ) / 2) * (a - b) - (3 / 5) * b ^ ((1 : ℝ) / 2) * (a - b) ^ 2 =
    (1 / 5) * a * (Real.sqrt a - Real.sqrt b) ^ 2 * (2 * Real.sqrt a + Real.sqrt b) := by
  set x := Real.sqrt a
  set y := Real.sqrt b
  have hx : x ^ 2 = a := Real.sq_sqrt ha
  have hy : y ^ 2 = b := Real.sq_sqrt hb
  have hx_nn : 0 ≤ x := Real.sqrt_nonneg a
  have hy_nn : 0 ≤ y := Real.sqrt_nonneg b
  have ha5 : a ^ ((5 : ℝ) / 2) = x ^ 5 := by
    rw [← hx, ← Real.rpow_natCast x 2, ← Real.rpow_mul hx_nn]
    norm_num
  have hb5 : b ^ ((5 : ℝ) / 2) = y ^ 5 := by
    rw [← hy, ← Real.rpow_natCast y 2, ← Real.rpow_mul hy_nn]
    norm_num
  have hb3 : b ^ ((3 : ℝ) / 2) = y ^ 3 := by
    rw [← hy, ← Real.rpow_natCast y 2, ← Real.rpow_mul hy_nn]
    norm_num
  have hb1 : b ^ ((1 : ℝ) / 2) = y := by
    rw [← Real.sqrt_eq_rpow]
  rw [ha5, hb5, hb3, hb1, ← hx, ← hy]
  ring

/-- Exact quintic factorization for the finite-period criterion (Theorem 3(c)). -/
lemma quintic_identity (t : ℝ) :
    t ^ 5 - (5 / 2 : ℝ) * t ^ 2 + 3 / 2 =
      (t - 1) ^ 2 * (t ^ 3 + 2 * t ^ 2 + 3 * t + 3 / 2) := by
  ring

/-- Exact binary contact quadratic-form identity (Theorem 5(a)). -/
lemma binary_contact_quadratic_identity {g11 g22 g12 r1 r2 : ℝ}
    (hg11 : 0 < g11) (hg22 : 0 < g22) :
    let dg := -(g12 + Real.sqrt (g11 * g22))
    let A := Real.sqrt g11 * r1
    let B := Real.sqrt g22 * r2
    (g11 / 2) * r1 ^ 2 + g12 * r1 * r2 + (g22 / 2) * r2 ^ 2 =
      (1 / 2 + dg / (4 * Real.sqrt (g11 * g22))) * (A - B) ^ 2 -
        (dg / (4 * Real.sqrt (g11 * g22))) * (A + B) ^ 2 := by
  have hprod : 0 < Real.sqrt (g11 * g22) := Real.sqrt_pos.mpr (mul_pos hg11 hg22)
  have hsq1 : (Real.sqrt g11) ^ 2 = g11 := Real.sq_sqrt hg11.le
  have hsq2 : (Real.sqrt g22) ^ 2 = g22 := Real.sq_sqrt hg22.le
  have hmul : Real.sqrt g11 * Real.sqrt g22 = Real.sqrt (g11 * g22) :=
    (Real.sqrt_mul hg11.le g22).symm
  dsimp only
  field_simp [hprod.ne']
  rw [← hmul]
  set s1 := Real.sqrt g11
  set s2 := Real.sqrt g22
  rw [← hsq1, ← hsq2]
  ring

/-- Isotropic scaling binding inequality: if `T > 0`, `E_LHY > 0`, and
`T + E_int + E_LHY ≤ 0`, then `|E_int|^5 ≥ (3125 / 108) * T^3 * E_LHY^2`. -/
lemma scaling_binding_pow5 {T Eint ELHY : ℝ}
    (hT : 0 < T) (hL : 0 < ELHY) (hE : T + Eint + ELHY ≤ 0) :
    (3125 / 108 : ℝ) * T ^ 3 * ELHY ^ 2 ≤ (-Eint) ^ 5 := by
  have hneg : 0 < -Eint := by linarith
  -- By Young/AM-GM on 5 positive terms: 3 copies of T/3 and 2 copies of ELHY/2
  -- Wait: T + ELHY ≤ -Eint. For weighted AM-GM with weights (3/5, 2/5):
  -- (3/5)*(5T/3) + (2/5)*(5 ELHY/2) = T + ELHY ≤ -Eint!
  -- Actually the paper minimizes λ^{-2} E[ψ_λ] = T + λ E_int + λ^{5/2} E_LHY ≤ 0:
  -- Wait: E[ψ_λ] ≤ 0 at λ=1 ONLY gives T + E_int + E_LHY ≤ 0; the sharper constant 3125/108
  -- comes from minimizing λ ↦ T + λ E_int + λ^{5/2} E_LHY over ALL λ > 0, which needs
  -- 0 ≥ min_{λ>0} (λ^2 T + λ^3 E_int + λ^{9/2} E_LHY), i.e., ALREADY at λ=1 we have
  -- λ_min = (2 |E_int| / (5 E_LHY))^{2/3}, giving T - (3/5)(2/5)^{2/3} |E_int|^{5/3} E_LHY^{-2/3} ≤ 0!
  -- Wait: that holds EVEN FOR T + E_int + E_LHY ≤ 0, because λ=1 IS a point in (0,∞) so
  -- min_{λ>0} (T + λ E_int + λ^{5/2} E_LHY) ≤ T + 1 * E_int + 1 * E_LHY ≤ 0!
  set lam : ℝ := (2 * (-Eint) / (5 * ELHY)) ^ ((2 : ℝ) / 3)
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _
  -- Show f(1) ≥ f(lam), i.e. T + Eint + ELHY ≥ T + lam * Eint + lam^(5/2) * ELHY!
  -- Equivalently, (1 - lam) * (-Eint) ≤ (1 - lam^(5/2)) * ELHY? Wait:
  -- Let u = lam^(1/2) > 0, so lam = u^2, lam^(5/2) = u^5, and u^3 = 2*(-Eint)/(5*ELHY).
  -- Then 5*ELHY*u^3 = 2*(-Eint), so (-Eint) = (5/2)*ELHY*u^3!
  -- Now compare: (lam * (-Eint) - lam^(5/2) * ELHY) - ((-Eint) - ELHY)
  -- = ELHY * ((5/2)*u^5 - u^5 - (5/2)*u^3 + 1)
  -- = ELHY * ((3/2)*u^5 - (5/2)*u^3 + 1)
  -- = (ELHY / 2) * (u - 1)^2 * (3*u^3 + 6*u^2 + 4*u + 2) ≥ 0 !!
  set u : ℝ := (2 * (-Eint) / (5 * ELHY)) ^ ((1 : ℝ) / 3)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _
  have hu3 : u ^ 3 = 2 * (-Eint) / (5 * ELHY) := by
    rw [← Real.rpow_natCast u 3]
    dsimp only [u]
    rw [← Real.rpow_mul (div_pos (by linarith) (by linarith)).le]
    norm_num
  have hEint_eq : -Eint = (5 / 2) * ELHY * u ^ 3 := by
    rw [hu3]; field_simp [hL.ne']
  have hpoly : 0 ≤ (3 / 2 : ℝ) * u ^ 5 - (5 / 2) * u ^ 3 + 1 := by
    have hfac : (3 / 2 : ℝ) * u ^ 5 - (5 / 2) * u ^ 3 + 1 =
        (1 / 2) * (u - 1) ^ 2 * (3 * u ^ 3 + 6 * u ^ 2 + 4 * u + 2) := by ring
    rw [hfac]
    have hpos2 : 0 < 3 * u ^ 3 + 6 * u ^ 2 + 4 * u + 2 := by positivity
    positivity
  have hT_le : T ≤ (3 / 2) * ELHY * u ^ 5 := by
    have h1 : T ≤ -Eint - ELHY := by linarith
    rw [hEint_eq] at h1
    nlinarith [hpoly, hL]
  have hT3 : T ^ 3 ≤ ((3 / 2) * ELHY * u ^ 5) ^ 3 :=
    pow_le_pow_left₀ hT.le hT_le 3
  have hkey : (3125 / 108 : ℝ) * ((3 / 2) * ELHY * u ^ 5) ^ 3 * ELHY ^ 2 =
      ((5 / 2) * ELHY * u ^ 3) ^ 5 := by ring
  rw [hEint_eq, ← hkey]
  nlinarith [hT3, sq_nonneg ELHY]

/-- Isotropic scaling stationarity inequality: if `T > 0`, `E_LHY > 0`, and
`2 T + 3 E_int + (9/2) E_LHY = 0`, then `|E_int|^5 ≥ (3125 / 162) * T^3 * E_LHY^2`. -/
lemma scaling_stationary_pow5 {T Eint ELHY : ℝ}
    (hT : 0 < T) (hL : 0 < ELHY) (hstat : 2 * T + 3 * Eint + (9 / 2) * ELHY = 0) :
    (3125 / 162 : ℝ) * T ^ 3 * ELHY ^ 2 ≤ (-Eint) ^ 5 := by
  -- Set T' = (2/3) T, L' = (3/2) ELHY, then T' + Eint + L' = 0.
  -- Applying weighted AM-GM: 3*(2T/3) + 2*(9 ELHY/4) = 3*(-Eint)
  -- Using exact polynomial: let u = (2 T / (9 ELHY / 2))^(1/5) -> even simpler:
  -- For any x, y > 0: 3 x + 2 y ≥ 5 x^(3/5) y^(2/5), i.e., (3x + 2y)^5 ≥ 3125 x^3 y^2!
  -- Wait: prove (3x + 2y)^5 - 3125 x^3 y^2 = (x - y)^2 * (...) ≥ 0 by direct factorization!!
  have hamgm : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 3125 * x ^ 3 * y ^ 2 ≤ (3 * x + 2 * y) ^ 5 := by
    intro x y hx hy
    have hfac : (3 * x + 2 * y) ^ 5 - 3125 * x ^ 3 * y ^ 2 =
        (x - y) ^ 2 * (243 * x ^ 3 + 1296 * x ^ 2 * y + 304 * x * y ^ 2 + 32 * y ^ 3) := by ring
    linarith [mul_nonneg (sq_nonneg (x - y))
      (show 0 ≤ 243 * x ^ 3 + 1296 * x ^ 2 * y + 304 * x * y ^ 2 + 32 * y ^ 3 by positivity)]
  have h1 := hamgm ((2 / 3) * T) ((9 / 4) * ELHY) (by positivity) (by positivity)
  have hsum : 3 * ((2 / 3) * T) + 2 * ((9 / 4) * ELHY) = 3 * (-Eint) := by linarith
  rw [hsum] at h1
  nlinarith

/-! ## 3. Exact Cone Weight Evaluations (Lemma 0(a)) -/

/-- `A[1 - u] = ∫_{-∞}^{+∞} (1 / (1 + t²)) dt / (2π) = 1 / 2`. -/
lemma coneWeight_one_sub : coneWeight (fun u => 1 - u) = 1 / 2 := by
  unfold coneWeight
  have hsimp : (fun t : ℝ => (1 - t ^ 2 / (1 + t ^ 2)) / (2 * Real.pi)) =
      (fun t : ℝ => (2 * Real.pi)⁻¹ * (1 + t ^ 2)⁻¹) := by
    ext t
    have hpos : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
    field_simp [hpos]
    ring
  rw [hsimp, integral_const_mul, integral_univ_inv_one_add_sq]
  field_simp [Real.pi_ne_zero]

/-- `A[(η - u)_+] = (1 / π) (arctan √(η/(1-η)) - √(η(1-η)))` for `0 < η < 1` (Eq. (2.8)). -/
lemma coneWeight_eta_eq {η : ℝ} (h0 : 0 < η) (h1 : η < 1) :
    coneWeight (fun u => max (η - u) 0) = coneWeightEta η := by
  set β : ℝ := Real.sqrt (η / (1 - η))
  have h1m : 0 < 1 - η := by linarith
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (div_pos h0 h1m)
  have hβ_sq : β ^ 2 = η / (1 - η) := Real.sq_sqrt (div_nonneg h0.le h1m.le)
  have h1β : 1 + β ^ 2 = 1 / (1 - η) := by
    rw [hβ_sq]; field_simp [h1m.ne']; ring
  -- For |t| ≤ β, η - t²/(1+t²) ≥ 0; for |t| > β, it is < 0 so max = 0.
  have hsupp : ∀ t : ℝ, max (η - t ^ 2 / (1 + t ^ 2)) 0 / (2 * Real.pi) =
      Set.indicator (Set.Ioc (-β) β) (fun t => (η - t ^ 2 / (1 + t ^ 2)) / (2 * Real.pi)) t := by
    intro t
    have hden : 0 < 1 + t ^ 2 := by positivity
    by_cases ht : t ∈ Set.Ioc (-β) β
    · rw [Set.indicator_of_mem ht]
      have htsq : t ^ 2 ≤ β ^ 2 := by
        have hle1 : -β ≤ t := ht.1.le
        have hle2 : t ≤ β := ht.2
        nlinarith
      have hnn : 0 ≤ η - t ^ 2 / (1 + t ^ 2) := by
        rw [sub_nonneg, div_le_iff₀ hden]
        have : t ^ 2 * (1 - η) ≤ η := by
          have := mul_le_mul_of_nonneg_right htsq h1m.le
          rw [hβ_sq, div_mul_cancel₀ _ h1m.ne'] at this
          exact this
        linarith
      rw [max_eq_left hnn]
    · rw [Set.indicator_of_notMem ht]
      by_cases hneg : t = -β
      · subst hneg
        have h0val : η - (-β) ^ 2 / (1 + (-β) ^ 2) = 0 := by
          rw [neg_sq, h1β, hβ_sq]; field_simp [h1m.ne']; ring
        rw [h0val, max_self, zero_div]
      · have hgt : β ^ 2 < t ^ 2 := by
          simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
          rcases ht with hle | hgt
          · have hlt : t < -β := lt_of_le_of_ne hle hneg
            nlinarith
          · nlinarith
        have hnegval : η - t ^ 2 / (1 + t ^ 2) ≤ 0 := by
          rw [sub_nonpos, le_div_iff₀ hden]
          have : η < t ^ 2 * (1 - η) := by
            have := mul_lt_mul_of_pos_right hgt h1m
            rw [hβ_sq, div_mul_cancel₀ _ h1m.ne'] at this
            exact this
          linarith
        rw [max_eq_right hnegval, zero_div]
  unfold coneWeight coneWeightEta
  simp_rw [hsupp]
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by linarith : -β ≤ β)]
  -- Integrate (η - t²/(1+t²))/(2π) = ((η - 1) + 1/(1+t²))/(2π) from -β to β
  have hrewrite : ∀ t : ℝ, (η - t ^ 2 / (1 + t ^ 2)) / (2 * Real.pi) =
      ((η - 1) * 1 + 1 / (1 + t ^ 2)) / (2 * Real.pi) := by
    intro t
    have hden : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
    field_simp [hden]; ring
  simp_rw [hrewrite]
  have hF : ∀ t : ℝ, HasDerivAt (fun s => ((η - 1) * s + Real.arctan s) / (2 * Real.pi))
      (((η - 1) * 1 + 1 / (1 + t ^ 2)) / (2 * Real.pi)) t := by
    intro t
    simpa using (((hasDerivAt_id t).const_mul (η - 1)).add (Real.hasDerivAt_arctan t)).div_const
      (2 * Real.pi)
  have hint : IntervalIntegrable (fun t => ((η - 1) * 1 + 1 / (1 + t ^ 2)) / (2 * Real.pi))
      volume (-β) β := by
    apply Continuous.intervalIntegrable
    exact (continuous_const.add (continuous_const.div
      (continuous_const.add (continuous_pow 2))
      (fun t => ne_of_gt (by positivity : (0 : ℝ) < 1 + t ^ 2)))).div_const _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t) hint]
  rw [Real.arctan_neg]
  have hprod : (1 - η) * β = Real.sqrt (η * (1 - η)) := by
    have hsq : ((1 - η) * β) ^ 2 = (Real.sqrt (η * (1 - η))) ^ 2 := by
      rw [mul_pow, hβ_sq, Real.sq_sqrt (mul_nonneg h0.le h1m.le)]
      field_simp [h1m.ne']
    have hnn1 : 0 ≤ (1 - η) * β := mul_nonneg h1m.le hβ_pos.le
    have hnn2 : 0 ≤ Real.sqrt (η * (1 - η)) := Real.sqrt_nonneg _
    nlinarith [sq_abs ((1 - η) * β), sq_abs (Real.sqrt (η * (1 - η)))]
  field_simp [Real.pi_ne_zero]
  nlinarith [hprod]

end DipolarFluid
