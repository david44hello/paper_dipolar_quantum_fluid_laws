-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DipolarFluid.Proofs.FourierCore
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FinCases

open scoped Classical
open Filter Topology MeasureTheory

@[expose] public section

namespace DipolarFluid

/-! ## Proofs of Theorem 5(a)--(c) -/

private lemma binary_kinetic_pos (B : BinaryParams) (x y : H1State3D)
    (hm : 0 < mass x + mass y) : 0 < binaryKinetic B x y := by
  have hb := B.hhbar
  have hm1 := B.hm1
  have hm2 := B.hm2
  have hx := gradFullNormSq_nonneg x
  have hy := gradFullNormSq_nonneg y
  change 0 < B.hbar ^ 2 / (2 * B.m1) * gradFullNormSq x +
    B.hbar ^ 2 / (2 * B.m2) * gradFullNormSq y
  rcases lt_or_ge 0 (mass x) with h | h
  · have hx' := gradFullNormSq_pos_of_mass_pos h
    positivity
  · have hy' := gradFullNormSq_pos_of_mass_pos (ψ := y) (by linarith)
    positivity

private noncomputable def overlap (x y : H1State3D) : ℝ :=
  ∫ r : Vec3, rho x r * rho y r

private lemma overlap_integrable (x y : H1State3D) :
    Integrable (fun r : Vec3 => rho x r * rho y r) volume := by
  refine ((rho_sq_integrable x).add (rho_sq_integrable y)).mono'
    ((rho_integrable x).aestronglyMeasurable.mul
      (rho_integrable y).aestronglyMeasurable) ?_
  filter_upwards with r
  change ‖rho x r * rho y r‖ ≤ rho x r ^ 2 + rho y r ^ 2
  rw [Real.norm_of_nonneg (mul_nonneg (rho_nonneg x r) (rho_nonneg y r))]
  nlinarith [sq_nonneg (rho x r - rho y r),
    sq_nonneg (rho x r), sq_nonneg (rho y r)]

private lemma overlap_nonneg (x y : H1State3D) : 0 ≤ overlap x y := by
  exact integral_nonneg fun r => mul_nonneg (rho_nonneg x r) (rho_nonneg y r)

private lemma integral_density_quadratic (x y : H1State3D) (a b c : ℝ) :
    (∫ r : Vec3, a * rho x r ^ 2 + b * rho x r * rho y r + c * rho y r ^ 2) =
      a * rhoL2Sq x + b * overlap x y + c * rhoL2Sq y := by
  have ha : Integrable (fun r : Vec3 => a * rho x r ^ 2) volume :=
    (rho_sq_integrable x).const_mul a
  have hb : Integrable (fun r : Vec3 => b * (rho x r * rho y r)) volume :=
    (overlap_integrable x y).const_mul b
  have hc : Integrable (fun r : Vec3 => c * rho y r ^ 2) volume :=
    (rho_sq_integrable y).const_mul c
  simp_rw [mul_assoc b]
  have hab : Integrable (fun r : Vec3 =>
      a * rho x r ^ 2 + b * (rho x r * rho y r)) volume := ha.add hb
  rw [integral_add hab hc, integral_add ha hb,
    integral_const_mul, integral_const_mul, integral_const_mul]
  <;> rfl

private lemma integral_density_square (x y : H1State3D) (a b : ℝ) :
    (∫ r : Vec3, (a * rho x r + b * rho y r) ^ 2) =
      a ^ 2 * rhoL2Sq x + (2 * a * b) * overlap x y + b ^ 2 * rhoL2Sq y := by
  rw [← integral_density_quadratic]
  apply integral_congr_ae
  filter_upwards with r
  ring

private lemma contact_formula (B : BinaryParams) (x y : H1State3D) :
    binaryContactInt B x y =
      B.g11 / 2 * rhoL2Sq x + B.g12 * overlap x y + B.g22 / 2 * rhoL2Sq y :=
  integral_density_quadratic x y (B.g11 / 2) B.g12 (B.g22 / 2)

private lemma zero_mass_density {x : H1State3D} (h : mass x = 0) :
    ∀ᵐ r : Vec3 ∂volume, rho x r = 0 := by
  exact (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (rho_nonneg x)) (rho_integrable x)).mp h

private lemma masses_of_overlap {x y : H1State3D} (h : 0 < overlap x y) :
    0 < mass x ∧ 0 < mass y := by
  constructor
  · by_contra! hn
    have hz := zero_mass_density (le_antisymm hn (mass_nonneg x))
    have hi : overlap x y = 0 := by
      unfold overlap
      calc
        _ = ∫ _r : Vec3, (0 : ℝ) := by
          apply integral_congr_ae
          filter_upwards [hz] with r hr
          simp [hr]
        _ = 0 := integral_zero _ _
    exact h.ne' hi
  · by_contra! hn
    have hz := zero_mass_density (le_antisymm hn (mass_nonneg y))
    have hi : overlap x y = 0 := by
      unfold overlap
      calc
        _ = ∫ _r : Vec3, (0 : ℝ) := by
          apply integral_congr_ae
          filter_upwards [hz] with r hr
          simp [hr]
        _ = 0 := integral_zero _ _
    exact h.ne' hi

private lemma overlap_sq_le (x y : H1State3D) (hy : 0 < mass y) :
    overlap x y ^ 2 ≤ rhoL2Sq x * rhoL2Sq y := by
  have hp := rhoL2Sq_pos_of_mass_pos hy
  have hn : 0 ≤ ∫ r : Vec3,
      (rhoL2Sq y * rho x r + (-overlap x y) * rho y r) ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  rw [integral_density_square] at hn
  apply le_of_mul_le_mul_right _ hp
  nlinarith only [hn]

private lemma density_minus_formula (B : BinaryParams) (x y : H1State3D)
    (ha : 0 < B.g11) (hc : 0 < B.g22) :
    (∫ r : Vec3, (Real.sqrt B.g11 * rho x r - Real.sqrt B.g22 * rho y r) ^ 2) =
      B.g11 * rhoL2Sq x - 2 * Real.sqrt (B.g11 * B.g22) * overlap x y +
        B.g22 * rhoL2Sq y := by
  simp_rw [sub_eq_add_neg, ← neg_mul]
  rw [integral_density_square, neg_sq, Real.sq_sqrt ha.le, Real.sq_sqrt hc.le,
    Real.sqrt_mul ha.le]
  ring

private lemma density_plus_formula (B : BinaryParams) (x y : H1State3D)
    (ha : 0 < B.g11) (hc : 0 < B.g22) :
    (∫ r : Vec3, (Real.sqrt B.g11 * rho x r + Real.sqrt B.g22 * rho y r) ^ 2) =
      B.g11 * rhoL2Sq x + 2 * Real.sqrt (B.g11 * B.g22) * overlap x y +
        B.g22 * rhoL2Sq y := by
  rw [integral_density_square, Real.sq_sqrt ha.le, Real.sq_sqrt hc.le,
    Real.sqrt_mul ha.le]
  ring

private lemma contact_bound (B : BinaryParams) (ha : 0 < B.g11)
    (hc : 0 < B.g22) (hd : binaryDeltaG B < 0) (x y : H1State3D) :
    -binaryContactInt B x y ≤ |binaryDeltaG B| * overlap x y := by
  have h : 0 ≤ ∫ r : Vec3,
      (Real.sqrt B.g11 * rho x r - Real.sqrt B.g22 * rho y r) ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  rw [density_minus_formula B x y ha hc] at h
  rw [contact_formula, abs_of_neg hd]
  unfold binaryDeltaG
  linarith

private lemma contact_negative_data (B : BinaryParams) (ha : 0 < B.g11)
    (hc : 0 < B.g22) (hd : binaryDeltaG B < 0) (x y : H1State3D)
    (he : binaryContactInt B x y < 0) :
    0 < overlap x y ∧ 0 < mass x ∧ 0 < mass y := by
  have hb := contact_bound B ha hc hd x y
  have hi : 0 < overlap x y := by
    by_contra! hi
    have hz := le_antisymm hi (overlap_nonneg x y)
    rw [hz, mul_zero] at hb
    linarith
  exact ⟨hi, masses_of_overlap hi⟩

theorem theorem_5_a_density_lock_proof
    (B : BinaryParams) (hg11 : 0 < B.g11) (hg22 : 0 < B.g22) (hdg : binaryDeltaG B < 0)
    (ELHY : ℝ) (hELHY : 0 ≤ ELHY)
    (ψ1 ψ2 : H1State3D) (hnonzero : 0 < mass ψ1 + mass ψ2)
    (hbind : binaryKinetic B ψ1 ψ2 + binaryContactInt B ψ1 ψ2 + ELHY ≤ 0) :
    0 < mass ψ1 ∧
    0 < mass ψ2 ∧
    (∫ r : Vec3, (Real.sqrt B.g11 * rho ψ1 r - Real.sqrt B.g22 * rho ψ2 r) ^ 2) /
      (∫ r : Vec3, (Real.sqrt B.g11 * rho ψ1 r + Real.sqrt B.g22 * rho ψ2 r) ^ 2) <
      |binaryDeltaG B| / (2 * Real.sqrt (B.g11 * B.g22) + |binaryDeltaG B|) := by
  have ht := binary_kinetic_pos B ψ1 ψ2 hnonzero
  have he : binaryContactInt B ψ1 ψ2 < 0 := by linarith
  obtain ⟨hi, hx, hy⟩ := contact_negative_data B hg11 hg22 hdg ψ1 ψ2 he
  refine ⟨hx, hy, ?_⟩
  have hs : 0 < Real.sqrt (B.g11 * B.g22) := by positivity
  have hx' := rhoL2Sq_pos_of_mass_pos hx
  have hy' := rhoL2Sq_pos_of_mass_pos hy
  have hd : 0 < |binaryDeltaG B| := abs_pos.mpr hdg.ne
  rw [density_minus_formula B ψ1 ψ2 hg11 hg22,
    density_plus_formula B ψ1 ψ2 hg11 hg22]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  rw [abs_of_neg hdg]
  unfold binaryDeltaG
  rw [contact_formula] at he
  have h := mul_neg_of_pos_of_neg hs he
  nlinarith only [h]

private noncomputable def petrovDensity (B : BinaryParams) (x y : H1State3D)
    (r : Vec3) : ℝ :=
  (B.g11 * rho x r + B.g22 * rho y r) ^ ((5 : ℝ) / 2)

private noncomputable def petrovIntegral (B : BinaryParams) (x y : H1State3D) : ℝ :=
  ∫ r : Vec3, petrovDensity B x y r

private lemma petrov_formula (B : BinaryParams) (x y : H1State3D) :
    binaryPetrovLHY B x y = (2 / 5) * B.gammaB * petrovIntegral B x y := rfl

private lemma petrov_nonneg (B : BinaryParams) (ha : 0 < B.g11)
    (hc : 0 < B.g22) (x y : H1State3D) (r : Vec3) :
    0 ≤ petrovDensity B x y r := by
  have hx := rho_nonneg x r
  have hy := rho_nonneg y r
  unfold petrovDensity
  positivity

private lemma petrov_integrable (B : BinaryParams) (ha : 0 < B.g11)
    (hc : 0 < B.g22) (x y : H1State3D) :
    Integrable (petrovDensity B x y) volume := by
  have hm : Measurable (fun t : ℝ => t ^ ((5 : ℝ) / 2)) := by fun_prop
  have hs : Integrable (fun r : Vec3 => B.g11 * rho x r + B.g22 * rho y r) volume :=
    ((rho_integrable x).const_mul B.g11).add ((rho_integrable y).const_mul B.g22)
  have hm' : AEStronglyMeasurable (petrovDensity B x y) volume :=
    (hm.comp_aemeasurable hs.aemeasurable).aestronglyMeasurable
  refine (((rho_lhy_integrable x).const_mul ((2 * B.g11) ^ ((5 : ℝ) / 2))).add
    ((rho_lhy_integrable y).const_mul ((2 * B.g22) ^ ((5 : ℝ) / 2)))).mono' hm' ?_
  filter_upwards with r
  change ‖petrovDensity B x y r‖ ≤
    (2 * B.g11) ^ ((5 : ℝ) / 2) * rho x r ^ ((5 : ℝ) / 2) +
    (2 * B.g22) ^ ((5 : ℝ) / 2) * rho y r ^ ((5 : ℝ) / 2)
  rw [Real.norm_of_nonneg (petrov_nonneg B ha hc x y r)]
  have hx := rho_nonneg x r
  have hy := rho_nonneg y r
  unfold petrovDensity
  rw [← Real.mul_rpow (by positivity : 0 ≤ 2 * B.g11) hx,
    ← Real.mul_rpow (by positivity : 0 ≤ 2 * B.g22) hy]
  rcases le_total (B.g11 * rho x r) (B.g22 * rho y r) with h | h
  · exact le_add_of_nonneg_of_le (by positivity)
      (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))
  · exact le_add_of_le_of_nonneg
      (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)) (by positivity)

private lemma petrov_integral_pos (B : BinaryParams) (ha : 0 < B.g11)
    (hc : 0 < B.g22) (x y : H1State3D) (hx : 0 < mass x) :
    0 < petrovIntegral B x y := by
  have hn : 0 ≤ petrovIntegral B x y := integral_nonneg (petrov_nonneg B ha hc x y)
  refine lt_of_le_of_ne hn ?_
  intro he
  have hz : ∀ᵐ r : Vec3 ∂volume, petrovDensity B x y r = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall (petrov_nonneg B ha hc x y))
      (petrov_integrable B ha hc x y)).mp he.symm
  have hxz : ∀ᵐ r : Vec3 ∂volume, rho x r = 0 := by
    filter_upwards [hz] with r hr
    have hxr := rho_nonneg x r
    have hyr := rho_nonneg y r
    by_contra hne
    have hp := lt_of_le_of_ne hxr (Ne.symm hne)
    have hp' : 0 < petrovDensity B x y r := by
      unfold petrovDensity
      positivity
    exact hp'.ne' hr
  have hm : mass x = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall (rho_nonneg x)) (rho_integrable x)).mpr hxz
  exact hx.ne' hm

private lemma petrov_energy_nonneg (B : BinaryParams) (ha : 0 < B.g11)
    (hc : 0 < B.g22) (x y : H1State3D) : 0 ≤ binaryPetrovLHY B x y := by
  have hg := B.hgammaB
  have hi : 0 ≤ petrovIntegral B x y := integral_nonneg (petrov_nonneg B ha hc x y)
  rw [petrov_formula]
  positivity

private lemma rpow_sq_five_fourths (u : ℝ) (hu : 0 ≤ u) :
    (u ^ 2) ^ ((5 : ℝ) / 4) = u ^ ((5 : ℝ) / 2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
  norm_num

private lemma rpow_five_halves_sqrt (u : ℝ) (hu : 0 ≤ u) :
    u ^ ((5 : ℝ) / 2) = Real.sqrt u ^ 5 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hu]
  norm_num

private lemma mixed_young_point {a c k p x y : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hk : 0 < k) (hp : 0 < p)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    3 * p * (x * y) ≤
      p ^ 3 * ((k * x + y / k) / 2) +
        2 * ((a * x + c * y) ^ ((5 : ℝ) / 2) /
          (4 * a * c) ^ ((5 : ℝ) / 4)) ∧
    (3 * p * (x * y) =
      p ^ 3 * ((k * x + y / k) / 2) +
        2 * ((a * x + c * y) ^ ((5 : ℝ) / 2) /
          (4 * a * c) ^ ((5 : ℝ) / 4)) →
      x = 0 ∨ x = p ^ 2 / k) := by
  let f := Real.sqrt (x * y)
  let u := (k * x + y / k) / 2
  let z := Real.sqrt f
  let v := (a * x + c * y) ^ ((5 : ℝ) / 2) / (4 * a * c) ^ ((5 : ℝ) / 4)
  have hf : 0 ≤ f := Real.sqrt_nonneg _
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hf2 : f ^ 2 = x * y := Real.sq_sqrt (mul_nonneg hx hy)
  have hz2 : z ^ 2 = f := Real.sq_sqrt hf
  have hu : 0 ≤ u := by unfold u; positivity
  have hid : u ^ 2 - f ^ 2 = (k * x - y / k) ^ 2 / 4 := by
    rw [hf2]
    unfold u
    field_simp
    <;> ring
  have hfu : f ≤ u := by
    nlinarith [sq_nonneg (k * x - y / k)]
  have hv : z ^ 5 ≤ v := by
    have hsq : (4 * a * c) * f ^ 2 ≤ (a * x + c * y) ^ 2 := by
      rw [hf2]
      nlinarith [sq_nonneg (a * x - c * y)]
    have hr := Real.rpow_le_rpow (by positivity : 0 ≤ (4 * a * c) * f ^ 2)
      hsq (by norm_num : (0 : ℝ) ≤ 5 / 4)
    rw [Real.mul_rpow (by positivity) (sq_nonneg f),
      rpow_sq_five_fourths f hf, rpow_sq_five_fourths _ (by positivity),
      rpow_five_halves_sqrt f hf] at hr
    unfold v z
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact hr
  have hxy : x * y = z ^ 4 := by
    rw [← hf2, ← hz2]
    ring
  have hyoung : 3 * p * (x * y) ≤ p ^ 3 * f + 2 * z ^ 5 := by
    rw [hxy, ← hz2]
    have h := mul_nonneg (sq_nonneg (p - z))
      (mul_nonneg (sq_nonneg z) (show 0 ≤ p + 2 * z by positivity))
    nlinarith only [h]
  have hpu := mul_le_mul_of_nonneg_left hfu (pow_nonneg hp.le 3)
  change 3 * p * (x * y) ≤ p ^ 3 * u + 2 * v ∧
    (3 * p * (x * y) = p ^ 3 * u + 2 * v → _)
  constructor
  · linarith
  intro he
  have huf : u = f := by
    by_contra hne
    have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_ne hfu (Ne.symm hne))
      (pow_pos hp 3)
    linarith
  have hbal : k * x = y / k := by
    rw [huf] at hid
    nlinarith [sq_nonneg (k * x - y / k)]
  have hkx : k * x = f := by
    unfold u at huf
    linarith
  have hzero : (p - z) ^ 2 * (z ^ 2 * (p + 2 * z)) = 0 := by
    have he' : 3 * p * (x * y) = p ^ 3 * f + 2 * z ^ 5 := by linarith
    rw [hxy, ← hz2] at he'
    nlinarith only [he']
  rcases eq_or_lt_of_le hz with hz0 | hzp
  · left
    have : k * x = 0 := by rw [hkx, ← hz2, ← hz0]; ring
    exact (mul_eq_zero.mp this).resolve_left hk.ne'
  · right
    have hpz : p = z := by
      by_contra hne
      have hpos : 0 < (p - z) ^ 2 * (z ^ 2 * (p + 2 * z)) :=
        mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by positivity)
      exact hpos.ne' hzero
    apply (eq_div_iff hk.ne').mpr
    rw [mul_comm, hkx, hpz, hz2]

private lemma mass_balance {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    (Real.sqrt (n / m) * m + n / Real.sqrt (n / m)) / 2 =
      Real.sqrt (m * n) := by
  have hsm := Real.sqrt_pos.2 hm
  have hsn := Real.sqrt_pos.2 hn
  rw [Real.sqrt_div hn.le, Real.sqrt_mul hm.le]
  have hm' := Real.sq_sqrt hm.le
  have hn' := Real.sq_sqrt hn.le
  field_simp
  <;> nlinarith [congrArg (fun t : ℝ => t * Real.sqrt n ^ 2) hm',
    congrArg (fun t : ℝ => t * Real.sqrt m ^ 2) hn']

private lemma mixed_holder (B : BinaryParams) (ha : 0 < B.g11)
    (hc : 0 < B.g22) (x y : H1State3D)
    (hx : 0 < mass x) (hy : 0 < mass y) (hi : 0 < overlap x y) :
    let K := (4 * B.g11 * B.g22) ^ ((5 : ℝ) / 4)
    let J := petrovIntegral B x y / K
    overlap x y ^ 3 ≤ Real.sqrt (mass x * mass y) * J ^ 2 ∧
    (overlap x y ^ 3 = Real.sqrt (mass x * mass y) * J ^ 2 →
      ∃ c : ℝ, ∀ᵐ r ∂volume, rho x r = 0 ∨ rho x r = c) := by
  let K := (4 * B.g11 * B.g22) ^ ((5 : ℝ) / 4)
  let J := petrovIntegral B x y / K
  let I := overlap x y
  let N := Real.sqrt (mass x * mass y)
  let k := Real.sqrt (mass y / mass x)
  let p := J / I
  let u : Vec3 → ℝ := fun r => (k * rho x r + rho y r / k) / 2
  let v : Vec3 → ℝ := fun r => petrovDensity B x y r / K
  let D : Vec3 → ℝ := fun r =>
    (p ^ 3 * u r + 2 * v r) - 3 * p * (rho x r * rho y r)
  have hK : 0 < K := by unfold K; positivity
  have hL := petrov_integral_pos B ha hc x y hx
  have hJ : 0 < J := div_pos hL hK
  have hI : 0 < I := hi
  have hk : 0 < k := by unfold k; positivity
  have hp : 0 < p := div_pos hJ hI
  have hu : Integrable u volume :=
    (((rho_integrable x).const_mul k).add ((rho_integrable y).div_const k)).div_const 2
  have hv : Integrable v volume := (petrov_integrable B ha hc x y).div_const K
  have hd : Integrable D volume :=
    ((hu.const_mul (p ^ 3)).add (hv.const_mul 2)).sub
      ((overlap_integrable x y).const_mul (3 * p))
  have hdn : ∀ r, 0 ≤ D r := by
    intro r
    exact sub_nonneg.mpr
      (mixed_young_point ha hc hk hp (rho_nonneg x r) (rho_nonneg y r)).1
  have hui : (∫ r : Vec3, u r) = N := by
    unfold u
    rw [integral_div, integral_add ((rho_integrable x).const_mul k)
      ((rho_integrable y).div_const k), integral_const_mul, integral_div]
    exact mass_balance hx hy
  have hvi : (∫ r : Vec3, v r) = J := by
    unfold v
    rw [integral_div]
    rfl
  have hdi : (∫ r : Vec3, D r) = p / I ^ 2 * (N * J ^ 2 - I ^ 3) := by
    unfold D
    have huv : Integrable (fun r : Vec3 => p ^ 3 * u r + 2 * v r) volume :=
      (hu.const_mul (p ^ 3)).add (hv.const_mul 2)
    rw [integral_sub huv ((overlap_integrable x y).const_mul (3 * p)),
      integral_add (hu.const_mul (p ^ 3)) (hv.const_mul 2),
      integral_const_mul, integral_const_mul, integral_const_mul, hui, hvi]
    change p ^ 3 * N + 2 * J - 3 * p * I = _
    unfold p
    field_simp
    <;> ring
  have hn : 0 ≤ ∫ r : Vec3, D r := integral_nonneg hdn
  rw [hdi] at hn
  change I ^ 3 ≤ N * J ^ 2 ∧ (I ^ 3 = N * J ^ 2 → _)
  constructor
  · by_contra! h
    exact (mul_neg_of_pos_of_neg (by positivity : 0 < p / I ^ 2)
      (sub_neg.mpr h)).not_ge hn
  intro he
  have hz : (∫ r : Vec3, D r) = 0 := by rw [hdi, ← he, sub_self, mul_zero]
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall hdn) hd).mp hz
  refine ⟨p ^ 2 / k, ?_⟩
  filter_upwards [hae] with r hr
  apply (mixed_young_point ha hc hk hp (rho_nonneg x r) (rho_nonneg y r)).2
  exact (sub_eq_zero.mp hr).symm

private lemma sqrt_gradient_power {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ^ ((3 : ℝ) / 2) * v ^ ((3 : ℝ) / 2) = Real.sqrt (u * v) ^ 3 := by
  rw [← Real.mul_rpow hu hv, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (mul_nonneg hu hv)]
  norm_num

private lemma kinetic_geometric (B : BinaryParams) (x y : H1State3D) :
    B.hbar ^ 2 / Real.sqrt (B.m1 * B.m2) *
      Real.sqrt (gradFullNormSq x * gradFullNormSq y) ≤ binaryKinetic B x y := by
  have hm := B.hm1
  have hn := B.hm2
  have hb := B.hhbar
  have hx := gradFullNormSq_nonneg x
  have hy := gradFullNormSq_nonneg y
  let u := B.hbar ^ 2 / (2 * B.m1) * gradFullNormSq x
  let v := B.hbar ^ 2 / (2 * B.m2) * gradFullNormSq y
  let w := B.hbar ^ 2 / Real.sqrt (B.m1 * B.m2) *
    Real.sqrt (gradFullNormSq x * gradFullNormSq y)
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  have hw : 0 ≤ w := by unfold w; positivity
  have hsq : w ^ 2 = 4 * u * v := by
    unfold w u v
    rw [mul_pow, div_pow, Real.sq_sqrt (mul_pos hm hn).le,
      Real.sq_sqrt (mul_nonneg hx hy)]
    field_simp
    <;> ring
  change w ≤ u + v
  nlinarith [sq_nonneg (u - v)]

private lemma mixed_weinstein_strict (B : BinaryParams) (ha : 0 < B.g11)
    (hc : 0 < B.g22) {Q : ℝ} (hw : SharpWeinstein3D Q)
    (x y : H1State3D) (hx : 0 < mass x) (hy : 0 < mass y)
    (hi : 0 < overlap x y) :
    overlap x y ^ 5 * (B.hbar ^ 2 / Real.sqrt (B.m1 * B.m2)) ^ 3 *
        ((4 * B.g11 * B.g22) ^ ((5 : ℝ) / 4)) ^ 2 <
      constCW3 Q ^ 2 * Real.sqrt (mass x * mass y) ^ 2 *
        binaryKinetic B x y ^ 3 * petrovIntegral B x y ^ 2 := by
  let C := constCW3 Q
  let N := Real.sqrt (mass x * mass y)
  let G := Real.sqrt (gradFullNormSq x * gradFullNormSq y)
  let K := (4 * B.g11 * B.g22) ^ ((5 : ℝ) / 4)
  let J := petrovIntegral B x y / K
  let A := B.hbar ^ 2 / Real.sqrt (B.m1 * B.m2)
  let U := C * Real.sqrt (mass x) * gradFullNormSq x ^ ((3 : ℝ) / 2)
  let V := C * Real.sqrt (mass y) * gradFullNormSq y ^ ((3 : ℝ) / 2)
  have hq := hw.hQ3D_pos
  have hC : 0 < C := by unfold C constCW3; positivity
  have hN : 0 < N := by unfold N; positivity
  have hK : 0 < K := by unfold K; positivity
  have hL := petrov_integral_pos B ha hc x y hx
  have hJ : 0 < J := div_pos hL hK
  have hm := B.hm1
  have hn := B.hm2
  have hb := B.hhbar
  have hA : 0 < A := by unfold A; positivity
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hU : rhoL2Sq x ≤ U := hw.bound x
  have hV : rhoL2Sq y ≤ V := hw.bound y
  have hX := rhoL2Sq_pos_of_mass_pos hx
  have hY := rhoL2Sq_pos_of_mass_pos hy
  have hUp := hX.trans_le hU
  have hVp := hY.trans_le hV
  have hcs := overlap_sq_le x y hy
  have h2 : overlap x y ^ 2 ≤ U * V :=
    hcs.trans (mul_le_mul hU hV hY.le hUp.le)
  obtain ⟨h3, heq⟩ := mixed_holder B ha hc x y hx hy hi
  change overlap x y ^ 3 ≤ N * J ^ 2 at h3
  have h5 : overlap x y ^ 5 < U * V * (N * J ^ 2) := by
    rw [show overlap x y ^ 5 = overlap x y ^ 2 * overlap x y ^ 3 by ring]
    rcases lt_or_eq_of_le hU with hs | hs
    · have h2' : overlap x y ^ 2 < U * V :=
        hcs.trans_lt ((mul_lt_mul_of_pos_right hs hY).trans_le
          (mul_le_mul_of_nonneg_left hV hUp.le))
      exact (mul_lt_mul_of_pos_right h2' (pow_pos hi 3)).trans_le
        (mul_le_mul_of_nonneg_left h3 (mul_pos hUp hVp).le)
    · have h3' : overlap x y ^ 3 < N * J ^ 2 := by
        refine lt_of_le_of_ne h3 ?_
        intro he
        exact hw.eq_not_const_on_support x hx hs (heq he)
      exact (mul_le_mul_of_nonneg_right h2 (pow_pos hi 3).le).trans_lt
        (mul_lt_mul_of_pos_left h3' (mul_pos hUp hVp))
  have huv : U * V = C ^ 2 * N * G ^ 3 := by
    unfold U V N G
    rw [Real.sqrt_mul hx.le, ← sqrt_gradient_power
      (gradFullNormSq_nonneg x) (gradFullNormSq_nonneg y)]
    ring
  rw [huv] at h5
  have hkin : A * G ≤ binaryKinetic B x y := kinetic_geometric B x y
  have hkin3 := pow_le_pow_left₀ (mul_nonneg hA.le hG) hkin 3
  change overlap x y ^ 5 * A ^ 3 * K ^ 2 <
    C ^ 2 * N ^ 2 * binaryKinetic B x y ^ 3 * petrovIntegral B x y ^ 2
  calc
    _ < C ^ 2 * N * G ^ 3 * (N * J ^ 2) * A ^ 3 * K ^ 2 :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h5 (pow_pos hA 3))
        (pow_pos hK 2)
    _ = C ^ 2 * N ^ 2 * (A * G) ^ 3 * petrovIntegral B x y ^ 2 := by
      unfold J
      field_simp
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hkin3 (by positivity)) (sq_nonneg _)

private lemma rpow_half_nat_sq (u : ℝ) (hu : 0 ≤ u) (n : ℕ) :
    (u ^ ((n : ℝ) / 2)) ^ 2 = u ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hu,
    show (n : ℝ) / 2 * (↑(2 : ℕ) : ℝ) = (n : ℝ) by norm_num,
    Real.rpow_natCast]

private lemma nCritBin_sq (B : BinaryParams) (ha : 0 < B.g11)
    (hc : 0 < B.g22) (hd : binaryDeltaG B < 0)
    {Q : ℝ} (hw : SharpWeinstein3D Q) :
    nCritBin B Q ^ 2 * (constCW3 Q ^ 2 * |binaryDeltaG B| ^ 5) =
      (125 / 27) * B.gammaB ^ 2 *
        ((4 * B.g11 * B.g22) ^ ((5 : ℝ) / 4)) ^ 2 *
        (B.hbar ^ 2 / Real.sqrt (B.m1 * B.m2)) ^ 3 := by
  let A := B.hbar ^ 2 / Real.sqrt (B.m1 * B.m2)
  have hm := B.hm1
  have hn := B.hm2
  have hb := B.hhbar
  have hA : 0 ≤ A := by unfold A; positivity
  have hq := hw.hQ3D_pos
  have hC : 0 < constCW3 Q := by unfold constCW3; positivity
  have hd' : 0 < |binaryDeltaG B| := abs_pos.mpr hd.ne
  have h3 : (A ^ ((3 : ℝ) / 2)) ^ 2 = A ^ 3 := by
    simpa using rpow_half_nat_sq A hA 3
  have h5 : (|binaryDeltaG B| ^ ((5 : ℝ) / 2)) ^ 2 = |binaryDeltaG B| ^ 5 := by
    simpa using rpow_half_nat_sq _ hd'.le 5
  unfold nCritBin
  rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5),
    mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    div_pow, mul_pow, mul_pow, h5]
  change _ * (_ * (A ^ ((3 : ℝ) / 2)) ^ 2 / _) * _ = _
  rw [h3]
  unfold A
  field_simp
  <;> ring

private lemma binary_floor_from_scaling (B : BinaryParams)
    (ha : 0 < B.g11) (hc : 0 < B.g22) (hd : binaryDeltaG B < 0)
    {Q : ℝ} (hw : SharpWeinstein3D Q) (x y : H1State3D)
    (ht : 0 < binaryKinetic B x y) (he : binaryContactInt B x y < 0)
    (w : ℝ)
    (hscale : (125 / 27) * w ^ 2 * binaryKinetic B x y ^ 3 *
        B.gammaB ^ 2 * petrovIntegral B x y ^ 2 ≤ (-binaryContactInt B x y) ^ 5) :
    w * nCritBin B Q < Real.sqrt (mass x * mass y) := by
  obtain ⟨hi, hx, hy⟩ := contact_negative_data B ha hc hd x y he
  let A := B.hbar ^ 2 / Real.sqrt (B.m1 * B.m2)
  let K := (4 * B.g11 * B.g22) ^ ((5 : ℝ) / 4)
  let T := binaryKinetic B x y
  let L := petrovIntegral B x y
  let N := Real.sqrt (mass x * mass y)
  let C := constCW3 Q
  let d := |binaryDeltaG B|
  have hq := hw.hQ3D_pos
  have hC : 0 < C := by unfold C constCW3; positivity
  have hd' : 0 < d := abs_pos.mpr hd.ne
  have hN : 0 < N := by unfold N; positivity
  have hT : 0 < T := ht
  have hL : 0 < L := petrov_integral_pos B ha hc x y hx
  have hm := B.hm1
  have hn := B.hm2
  have hb := B.hhbar
  have hA : 0 < A := by unfold A; positivity
  have hK : 0 < K := by unfold K; positivity
  have hbound := pow_le_pow_left₀ (neg_pos.mpr he).le (contact_bound B ha hc hd x y) 5
  have hstrict := mixed_weinstein_strict B ha hc hw x y hx hy hi
  have hcrit := nCritBin_sq B ha hc hd hw
  change nCritBin B Q ^ 2 * (C ^ 2 * d ^ 5) =
    125 / 27 * B.gammaB ^ 2 * K ^ 2 * A ^ 3 at hcrit
  change overlap x y ^ 5 * A ^ 3 * K ^ 2 < C ^ 2 * N ^ 2 * T ^ 3 * L ^ 2 at hstrict
  have h₁ : 125 / 27 * w ^ 2 * T ^ 3 * B.gammaB ^ 2 * L ^ 2 ≤
      (d * overlap x y) ^ 5 := hscale.trans hbound
  have h₂ : (w * nCritBin B Q) ^ 2 * (C ^ 2 * d ^ 5 * T ^ 3 * L ^ 2) <
      N ^ 2 * (C ^ 2 * d ^ 5 * T ^ 3 * L ^ 2) := by
    calc
      _ = w ^ 2 * (nCritBin B Q ^ 2 * (C ^ 2 * d ^ 5)) * T ^ 3 * L ^ 2 := by ring
      _ = (125 / 27 * w ^ 2 * T ^ 3 * B.gammaB ^ 2 * L ^ 2) * A ^ 3 * K ^ 2 := by
        rw [hcrit]
        ring
      _ ≤ (d * overlap x y) ^ 5 * A ^ 3 * K ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h₁ (by positivity)) (by positivity)
      _ = d ^ 5 * (overlap x y ^ 5 * A ^ 3 * K ^ 2) := by ring
      _ < d ^ 5 * (C ^ 2 * N ^ 2 * T ^ 3 * L ^ 2) :=
        mul_lt_mul_of_pos_left hstrict (pow_pos hd' 5)
      _ = _ := by ring
  have h₃ := lt_of_mul_lt_mul_right h₂ (by positivity)
  change w * nCritBin B Q < N
  nlinarith

private lemma binary_stationary_identity (B : BinaryParams) (x y : H1State3D)
    (h : IsBinaryScalingStationary B x y) :
    2 * binaryKinetic B x y + 3 * binaryContactInt B x y +
      (9 / 2) * binaryPetrovLHY B x y = 0 := by
  let F : ℝ → ℝ := fun t =>
    t ^ 2 * binaryKinetic B x y + t ^ 3 * binaryContactInt B x y +
      t ^ ((9 : ℝ) / 2) * binaryPetrovLHY B x y
  have he : binaryIsoEnergyPetrov B x y =ᶠ[𝓝 (1 : ℝ)] F := by
    filter_upwards [lt_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
    exact binaryIsoEnergyPetrov_explicit B x y ht
  have h0 : HasDerivAt F 0 1 := HasDerivAt.congr_of_eventuallyEq h he.symm
  have hid := hasDerivAt_id' (1 : ℝ)
  have hr := hid.rpow_const (p := (9 : ℝ) / 2) (by norm_num)
  have hd := (((hid.pow 2).mul_const (binaryKinetic B x y)).add
    ((hid.pow 3).mul_const (binaryContactInt B x y))).add
      (hr.mul_const (binaryPetrovLHY B x y))
  have hu := hd.unique h0
  norm_num at hu
  linarith

private lemma mass_ratio_identity {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    (Real.sqrt (m / n) + (Real.sqrt (m / n))⁻¹) * Real.sqrt (m * n) = m + n := by
  have hsm := Real.sqrt_pos.2 hm
  have hsn := Real.sqrt_pos.2 hn
  rw [Real.sqrt_div hm.le, Real.sqrt_mul hm.le, inv_div]
  calc
    _ = Real.sqrt m ^ 2 + Real.sqrt n ^ 2 := by
      field_simp
      <;> ring
    _ = _ := by rw [Real.sq_sqrt hm.le, Real.sq_sqrt hn.le]

private lemma binary_symmetric_identity (B : BinaryParams) (hd : binaryDeltaG B < 0)
    (Q g m : ℝ) (hg : 0 < g) (hm : 0 < m)
    (h1 : B.g11 = g) (h2 : B.g22 = g) (h3 : B.m1 = m) (h4 : B.m2 = m) :
    2 * nCritBin B Q = nBindIso (mkEffBinaryParams B g m hg hm) Q := by
  have hd' : 0 < |binaryDeltaG B| := abs_pos.mpr hd.ne
  have hs : Real.sqrt (500 / 27) =
      2 * (5 * Real.sqrt 5 / (3 * Real.sqrt 3)) := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 500),
      show (500 : ℝ) = 10 ^ 2 * 5 by norm_num,
      show (27 : ℝ) = 3 ^ 2 * 3 by norm_num,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  have halpha : alphaEff (mkEffBinaryParams B g m hg hm) = |binaryDeltaG B| / 2 := by
    simp [alphaEff, mkEffBinaryParams]
  unfold nCritBin nBindIso
  rw [halpha, h1, h2, h3, h4, hs,
    show 4 * g * g = (2 * g) ^ 2 by ring,
    rpow_sq_five_fourths _ (by positivity),
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hg.le,
    Real.div_rpow hd'.le (by norm_num : (0 : ℝ) ≤ 2),
    ← sq, Real.sqrt_sq hm.le]
  simp only [mkEffBinaryParams]
  rw [div_div_eq_mul_div]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem theorem_5_b_binary_floor_proof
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
      2 * nCritBin B Q3D_L2Sq = nBindIso (mkEffBinaryParams B g0 m0 hg0 hm0) Q3D_L2Sq) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hm he
    change binaryKinetic B x y + binaryContactInt B x y + binaryPetrovLHY B x y ≤ 0 at he
    have ht := binary_kinetic_pos B x y hm
    have hl := petrov_energy_nonneg B hg11 hg22 x y
    have hc : binaryContactInt B x y < 0 := by linarith
    obtain ⟨_, hx, hy⟩ := contact_negative_data B hg11 hg22 hdg x y hc
    have hi := petrov_integral_pos B hg11 hg22 x y hx
    have hp : 0 < binaryPetrovLHY B x y := by
      rw [petrov_formula]
      positivity
    have hs := scaling_binding_pow5 ht hp he
    rw [petrov_formula] at hs
    have hfloor : nCritBin B Q3D_L2Sq < Real.sqrt (mass x * mass y) := by
      have h := binary_floor_from_scaling B hg11 hg22 hdg hW3D x y ht hc 1 (by
        convert hs using 1 <;> ring)
      simpa using h
    refine ⟨hfloor, ?_⟩
    dsimp only
    have hr : 0 < Real.sqrt (mass x / mass y) := by positivity
    calc
      _ < (Real.sqrt (mass x / mass y) + (Real.sqrt (mass x / mass y))⁻¹) *
          Real.sqrt (mass x * mass y) :=
        mul_lt_mul_of_pos_left hfloor (by positivity)
      _ = _ := mass_ratio_identity hx hy
  · intro x y hm hstat
    have ht := binary_kinetic_pos B x y hm
    have hl := petrov_energy_nonneg B hg11 hg22 x y
    have he := binary_stationary_identity B x y hstat
    have hc : binaryContactInt B x y < 0 := by linarith
    obtain ⟨_, hx, _⟩ := contact_negative_data B hg11 hg22 hdg x y hc
    have hi := petrov_integral_pos B hg11 hg22 x y hx
    have hp : 0 < binaryPetrovLHY B x y := by
      rw [petrov_formula]
      positivity
    have hs := scaling_stationary_pow5 ht hp he
    rw [petrov_formula] at hs
    apply binary_floor_from_scaling B hg11 hg22 hdg hW3D x y ht hc
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    convert hs using 1 <;> ring
  · intro g m hg hm h1 h2 h3 h4
    exact binary_symmetric_identity B hdg Q3D_L2Sq g m hg hm h1 h2 h3 h4

private noncomputable def binaryFourierForm (B : BinaryParams) (t : ℝ) (z w : ℂ) : ℝ :=
  (B.g11 + (t - 1 / 3) * B.d1 ^ 2) * ‖z‖ ^ 2 +
    2 * (B.g12 + (t - 1 / 3) * B.d1 * B.d2) * (z * star w).re +
    (B.g22 + (t - 1 / 3) * B.d2 ^ 2) * ‖w‖ ^ 2

private lemma real_quadratic_nonneg {a b c : ℝ} (ha : 0 ≤ a)
    (hc : 0 ≤ c) (hb : b ^ 2 ≤ a * c) (x y : ℝ) :
    0 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
  rcases eq_or_lt_of_le ha with ha0 | hap
  · have hb0 : b = 0 := by nlinarith
    rw [← ha0, hb0]
    simpa using mul_nonneg hc (sq_nonneg y)
  · have h := mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg y)
    apply le_of_mul_le_mul_left _ hap
    nlinarith only [h, sq_nonneg (a * x + b * y)]

private lemma complex_quadratic_nonneg {a b c : ℝ} (ha : 0 ≤ a)
    (hc : 0 ≤ c) (hb : b ^ 2 ≤ a * c) (z w : ℂ) :
    0 ≤ a * ‖z‖ ^ 2 + 2 * b * (z * star w).re + c * ‖w‖ ^ 2 := by
  have hr := real_quadratic_nonneg ha hc hb z.re w.re
  have hi := real_quadratic_nonneg ha hc hb z.im w.im
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith only [hr, hi]

private lemma binary_fourier_decomposition (B : BinaryParams) (t : ℝ) (z w : ℂ) :
    binaryFourierForm B t z w =
      gTilde11 B * ‖z‖ ^ 2 + 2 * gTilde12 B * (z * star w).re +
        gTilde22 B * ‖w‖ ^ 2 +
        t * ((B.d1 * z.re + B.d2 * w.re) ^ 2 +
          (B.d1 * z.im + B.d2 * w.im) ^ 2) := by
  unfold binaryFourierForm gTilde11 gTilde12 gTilde22
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma binary_fourier_nonneg (B : BinaryParams)
    (ha : 0 ≤ gTilde11 B) (hc : 0 ≤ gTilde22 B)
    (hb : gTilde12 B ^ 2 ≤ gTilde11 B * gTilde22 B)
    {t : ℝ} (ht : 0 ≤ t) (z w : ℂ) : 0 ≤ binaryFourierForm B t z w := by
  rw [binary_fourier_decomposition]
  exact add_nonneg (complex_quadratic_nonneg ha hc hb z w)
    (mul_nonneg ht (add_nonneg (sq_nonneg _) (sq_nonneg _)))

private lemma binary_free_psd (B : BinaryParams)
    (ha : 0 ≤ gTilde11 B) (hc : 0 ≤ gTilde22 B)
    (hb : gTilde12 B ^ 2 ≤ gTilde11 B * gTilde22 B)
    (x y : H1State3D) : 0 ≤ binaryDipolarInt B x y := by
  change 0 ≤ (1 / 2 : ℝ) * ((∫ k : Vec3,
    binaryFourierForm B (kHatZSq k) (rhoHat x k) (rhoHat y k)) / (2 * Real.pi) ^ 3)
  exact mul_nonneg (by norm_num) (div_nonneg
    (integral_nonneg fun k => binary_fourier_nonneg B ha hc hb (kHatZSq_nonneg k) _ _)
    (by positivity))

private lemma box_vol_pos (L : BoxParams) : 0 < L.vol := by
  exact mul_pos (mul_pos L.hLx L.hLy) L.hLz

private lemma torus_integral_one (L : BoxParams) :
    (∫ _r in L.domain, (1 : ℝ)) = L.vol := by
  obtain ⟨x, hx, _, hm⟩ := torus_uniform_exists L (rhoBar := 1) (by norm_num)
  unfold torusMass at hm
  simpa [hx] using hm

private lemma torus_constant_mass {L : BoxParams} (x : TorusState3D L) (c : ℂ)
    (hc : ∀ᵐ r ∂(volume.restrict L.domain), x.psi r = c) :
    torusMass x = ‖c‖ ^ 2 * L.vol := by
  calc
    torusMass x = ∫ _r in L.domain, ‖c‖ ^ 2 * (1 : ℝ) := by
      apply integral_congr_ae
      filter_upwards [hc] with r hr
      simp [hr]
    _ = _ := by rw [integral_const_mul, torus_integral_one]

private lemma torus_constant_phase {L : BoxParams} (x : TorusState3D L)
    (ρ : ℝ) (hm : torusMass x = ρ * L.vol) :
    (∃ c : ℂ, ∀ᵐ r ∂(volume.restrict L.domain), x.psi r = c) ↔
      ∃ θ : ℝ, ∀ᵐ r ∂(volume.restrict L.domain),
        x.psi r = Complex.exp (Complex.I * (θ : ℂ)) * ((Real.sqrt ρ : ℝ) : ℂ) := by
  constructor
  · rintro ⟨c, hc⟩
    have he := torus_constant_mass x c hc
    have hs : ‖c‖ ^ 2 = ρ := mul_right_cancel₀ (box_vol_pos L).ne' (he.symm.trans hm)
    refine ⟨Complex.arg c, ?_⟩
    filter_upwards [hc] with r hr
    rw [hr, ← hs, Real.sqrt_sq (norm_nonneg _), mul_comm Complex.I,
      mul_comm _ ((‖c‖ : ℝ) : ℂ), Complex.norm_mul_exp_arg_mul_I]
  · rintro ⟨θ, hθ⟩
    exact ⟨_, hθ⟩

private noncomputable def firstPhysical (B : BinaryParams) : PhysicalParams :=
  ⟨B.hbar, B.m1, B.g11, 0, 0, B.hhbar, B.hm1, le_rfl, le_rfl⟩

private noncomputable def secondPhysical (B : BinaryParams) : PhysicalParams :=
  ⟨B.hbar, B.m2, B.g22, 0, 0, B.hhbar, B.hm2, le_rfl, le_rfl⟩

private lemma torus_kinetic_nonneg {L : BoxParams} (P : PhysicalParams)
    (x : TorusState3D L) : 0 ≤ torusKinetic P x := by
  have hp := P.hmass
  unfold torusKinetic
  apply mul_nonneg (by positivity)
  exact add_nonneg (add_nonneg
    (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _))
    (integral_nonneg fun _ => sq_nonneg _)

private lemma torus_constant_modes {L : BoxParams} (P : PhysicalParams)
    (x : TorusState3D L) (hx : torusKinetic P x = 0)
    (n : Fin 3 → ℤ) (hn : n ≠ 0) : torusRhoHat L x.psi n = 0 := by
  obtain ⟨_, _, hs, hr, _⟩ := torus_parseval_and_rigidity P x
  obtain ⟨c, hc⟩ := hr.mp hx
  have hm := torus_constant_mass x c hc
  have hv := box_vol_pos L
  have hz : (∫ r in L.domain, (‖x.psi r‖ ^ 2 - torusMass x / L.vol) ^ 2) = 0 := by
    calc
      _ = ∫ _r in L.domain, (0 : ℝ) := by
        apply integral_congr_ae
        filter_upwards [hc] with r hr
        rw [hr, hm, mul_div_cancel_right₀ _ hv.ne']
        ring
      _ = 0 := integral_zero _ _
  have hnn : ∀ i : Fin 3 → ℤ, (0 : ℝ) ≤
      if i = 0 then 0 else ‖torusRhoHat L x.psi i‖ ^ 2 / L.vol := by
    intro i
    split
    · exact le_rfl
    · exact div_nonneg (sq_nonneg _) hv.le
  have hn' := hs.summable.le_tsum n (fun i _ => hnn i)
  rw [hs.tsum_eq, hz, if_neg hn] at hn'
  by_contra hne
  have hp := norm_pos_iff.mpr hne
  exact (show 0 < ‖torusRhoHat L x.psi n‖ ^ 2 / L.vol by positivity).not_ge hn'

private lemma binary_torus_lower {L : BoxParams} (B : BinaryParams)
    (ha : 0 ≤ gTilde11 B) (hc : 0 ≤ gTilde22 B)
    (hb : gTilde12 B ^ 2 ≤ gTilde11 B * gTilde22 B)
    (c : ℝ) (x y : TorusState3D L) :
    c ≤ binaryTorusDipolarInt B c x y := by
  have hv := box_vol_pos L
  unfold binaryTorusDipolarInt
  apply le_add_of_nonneg_left
  apply mul_nonneg (by positivity)
  apply tsum_nonneg
  intro n
  split
  · exact le_rfl
  · exact binary_fourier_nonneg B ha hc hb (kHatZSq_nonneg (L.kVec n)) _ _

private lemma binary_torus_constant {L : BoxParams} (B : BinaryParams)
    (c : ℝ) (x y : TorusState3D L)
    (hx : torusKinetic (firstPhysical B) x = 0)
    (hy : torusKinetic (secondPhysical B) y = 0) :
    binaryTorusDipolarInt B c x y = c := by
  unfold binaryTorusDipolarInt
  have hz : (∑' n : Fin 3 → ℤ, if n = 0 then (0 : ℝ) else
      (B.g11 + (kHatZSq (L.kVec n) - 1 / 3) * B.d1 ^ 2) * ‖torusRhoHat L x.psi n‖ ^ 2 +
      2 * (B.g12 + (kHatZSq (L.kVec n) - 1 / 3) * B.d1 * B.d2) *
        (torusRhoHat L x.psi n * star (torusRhoHat L y.psi n)).re +
      (B.g22 + (kHatZSq (L.kVec n) - 1 / 3) * B.d2 ^ 2) * ‖torusRhoHat L y.psi n‖ ^ 2) = 0 := by
    calc
      _ = ∑' _n : Fin 3 → ℤ, (0 : ℝ) := by
        apply tsum_congr
        intro n
        split
        · rfl
        next hn =>
          rw [torus_constant_modes _ x hx n hn, torus_constant_modes _ y hy n hn]
          simp
      _ = 0 := tsum_zero
  rw [hz, mul_zero, zero_add]

private lemma binary_torus_psd {L : BoxParams} (B : BinaryParams)
    (ha : 0 ≤ gTilde11 B) (hc : 0 ≤ gTilde22 B)
    (hb : gTilde12 B ^ 2 ≤ gTilde11 B * gTilde22 B)
    (c ρ σ : ℝ) (x y : TorusState3D L)
    (hx : torusMass x = ρ * L.vol) (hy : torusMass y = σ * L.vol) :
    c ≤ binaryTorusDipolarMF B c x y ∧
      (binaryTorusDipolarMF B c x y = c ↔
        (∃ θ : ℝ, ∀ᵐ r ∂(volume.restrict L.domain),
          x.psi r = Complex.exp (Complex.I * (θ : ℂ)) * ((Real.sqrt ρ : ℝ) : ℂ)) ∧
        (∃ θ : ℝ, ∀ᵐ r ∂(volume.restrict L.domain),
          y.psi r = Complex.exp (Complex.I * (θ : ℂ)) * ((Real.sqrt σ : ℝ) : ℂ))) := by
  have htx := torus_kinetic_nonneg (firstPhysical B) x
  have hty := torus_kinetic_nonneg (secondPhysical B) y
  have hi := binary_torus_lower B ha hc hb c x y
  have he : binaryTorusDipolarMF B c x y =
      torusKinetic (firstPhysical B) x + torusKinetic (secondPhysical B) y +
        binaryTorusDipolarInt B c x y := rfl
  have hxr := (torus_parseval_and_rigidity (firstPhysical B) x).2.2.2.1
  have hyr := (torus_parseval_and_rigidity (secondPhysical B) y).2.2.2.1
  rw [he, ← torus_constant_phase x ρ hx, ← torus_constant_phase y σ hy,
    ← hxr, ← hyr]
  constructor
  · linarith
  constructor
  · intro h
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    rw [binary_torus_constant B c x y h1 h2, h1, h2]
    ring

private lemma weak_test_memLp (φ : Vec3 → ℂ) (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (j : Fin 3) :
    MemLp φ 2 volume ∧
      MemLp (fun r => fderiv ℝ φ r (EuclideanSpace.single j 1)) 2 volume := by
  have hd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  have hd' : Continuous (fun r => fderiv ℝ φ r (EuclideanSpace.single j 1)) :=
    hd.clm_apply continuous_const
  have hs : HasCompactSupport (fderiv ℝ φ) := by
    apply HasCompactSupport.fderiv
    exact hc
  have hs' : HasCompactSupport
      (fun r => fderiv ℝ φ r (EuclideanSpace.single j 1)) := by
    exact hs.comp_left (g := fun L : Vec3 →L[ℝ] ℂ =>
      L (EuclideanSpace.single j 1)) rfl
  exact ⟨hφ.continuous.memLp_of_hasCompactSupport hc,
    hd'.memLp_of_hasCompactSupport hs'⟩

private noncomputable def h1Add (x y : H1State3D) : H1State3D where
  psi := fun r => x.psi r + y.psi r
  grad := fun r j => x.grad r j + y.grad r j
  memLp_psi := x.memLp_psi.add y.memLp_psi
  memLp_grad := fun j => (x.memLp_grad j).add (y.memLp_grad j)
  weakDeriv := by
    intro j φ hφ hc
    obtain ⟨ht, hd⟩ := weak_test_memLp φ hφ hc j
    have hi (z : H1State3D) : Integrable (fun r : Vec3 =>
        z.psi r * fderiv ℝ φ r (EuclideanSpace.single j 1)) volume :=
      z.memLp_psi.integrable_mul hd
    have hg (z : H1State3D) : Integrable (fun r : Vec3 =>
        z.grad r j * φ r) volume :=
      (z.memLp_grad j).integrable_mul ht
    simp only [add_mul]
    rw [integral_add (hi x) (hi y), integral_add (hg x) (hg y),
      x.weakDeriv j φ hφ hc, y.weakDeriv j φ hφ hc]
    ring
  memLp_four := x.memLp_four.add y.memLp_four
  memLp_five := x.memLp_five.add y.memLp_five

private noncomputable def h1Scale (c : ℂ) (x : H1State3D) : H1State3D where
  psi := fun r => c * x.psi r
  grad := fun r j => c * x.grad r j
  memLp_psi := x.memLp_psi.const_mul c
  memLp_grad := fun j => (x.memLp_grad j).const_mul c
  weakDeriv := by
    intro j φ hφ hc
    simp only [mul_assoc c, integral_const_mul, x.weakDeriv j φ hφ hc, mul_neg]
  memLp_four := x.memLp_four.const_mul c
  memLp_five := x.memLp_five.const_mul c

private lemma memLp_complex_star {p : ENNReal} {f : Vec3 → ℂ}
    (hf : MemLp f p volume) : MemLp (fun r => star (f r)) p volume := by
  refine hf.mono ?_ ?_
  · exact Complex.conjCLE.continuous.comp_aestronglyMeasurable
      hf.aestronglyMeasurable
  · filter_upwards with r
    simp

private noncomputable def h1Conj (x : H1State3D) : H1State3D where
  psi := fun r => star (x.psi r)
  grad := fun r j => star (x.grad r j)
  memLp_psi := memLp_complex_star x.memLp_psi
  memLp_grad := fun j => memLp_complex_star (x.memLp_grad j)
  weakDeriv := by
    intro j φ hφ hc
    let C : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
    have ht : ContDiff ℝ 1 (fun r => C (φ r)) := C.contDiff.comp hφ
    have hs : HasCompactSupport (fun r => C (φ r)) :=
      hc.comp_left (g := C) (map_zero C)
    have hd (r : Vec3) :
        fderiv ℝ (fun s => C (φ s)) r (EuclideanSpace.single j 1) =
          star (fderiv ℝ φ r (EuclideanSpace.single j 1)) := by
      have he := (C.hasFDerivAt.comp r
        (hφ.differentiable one_ne_zero r).hasFDerivAt).fderiv
      change fderiv ℝ (C ∘ φ) r _ = _
      rw [he]
      rfl
    have he := x.weakDeriv j (fun r => C (φ r)) ht hs
    simp_rw [hd] at he
    change (∫ r : Vec3, x.psi r *
      star (fderiv ℝ φ r (EuclideanSpace.single j 1))) =
        -(∫ r : Vec3, x.grad r j * star (φ r)) at he
    have hcint (f : Vec3 → ℂ) :
        star (∫ r : Vec3, f r) = ∫ r : Vec3, star (f r) :=
      (integral_conj (μ := volume) (f := f)).symm
    have he' := congrArg (fun z : ℂ => star z) he
    simp only [star_neg, hcint, star_mul, star_star] at he'
    simpa only [mul_comm] using he'
  memLp_four := memLp_complex_star x.memLp_four
  memLp_five := memLp_complex_star x.memLp_five

private lemma rho_fourier_integrable (x : H1State3D) (k : Vec3) :
    Integrable (fun r : Vec3 =>
      Complex.exp (-Complex.I * ((inner ℝ k r : ℝ) : ℂ)) *
        (rho x r : ℂ)) volume := by
  have h : Integrable (fun r : Vec3 => (rho x r : ℂ)) volume :=
    (rho_integrable x).ofReal
  have hc : Continuous (fun r : Vec3 =>
      Complex.exp (-Complex.I * ((inner ℝ k r : ℝ) : ℂ))) := by fun_prop
  refine h.mono (hc.aestronglyMeasurable.mul h.aestronglyMeasurable) ?_
  filter_upwards with r
  simp [norm_mul, Complex.norm_exp]

private lemma rhoHat_linear (x y z : H1State3D) (a b : ℝ)
    (h : ∀ r, rho z r = a * rho x r + b * rho y r) (k : Vec3) :
    rhoHat z k = (a : ℂ) * rhoHat x k + (b : ℂ) * rhoHat y k := by
  let E : Vec3 → ℂ := fun r =>
    Complex.exp (-Complex.I * ((inner ℝ k r : ℝ) : ℂ))
  change (∫ r : Vec3, E r * (rho z r : ℂ)) =
    (a : ℂ) * (∫ r : Vec3, E r * (rho x r : ℂ)) +
    (b : ℂ) * (∫ r : Vec3, E r * (rho y r : ℂ))
  have hx : Integrable (fun r => (a : ℂ) * (E r * (rho x r : ℂ))) volume :=
    (rho_fourier_integrable x k).const_mul (a : ℂ)
  have hy : Integrable (fun r => (b : ℂ) * (E r * (rho y r : ℂ))) volume :=
    (rho_fourier_integrable y k).const_mul (b : ℂ)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hx hy]
  apply integral_congr_ae
  filter_upwards with r
  rw [h]
  push_cast
  ring

private noncomputable def h1Real (x : H1State3D) : H1State3D :=
  h1Scale ((1 / 2 : ℝ) : ℂ) (h1Add x (h1Conj x))

private lemma h1Real_apply (x : H1State3D) (r : Vec3) :
    (h1Real x).psi r = ((x.psi r).re : ℂ) := by
  change ((1 / 2 : ℝ) : ℂ) * (x.psi r + star (x.psi r)) = _
  apply Complex.ext <;>
    simp [Complex.star_def, Complex.mul_re, Complex.mul_im] <;> ring

private lemma real_density_split (x : H1State3D) :
    ∃ u v : H1State3D,
      (∀ r, (u.psi r).im = 0) ∧ (∀ r, (v.psi r).im = 0) ∧
      ∀ k, rhoHat x k = rhoHat u k + rhoHat v k := by
  let u := h1Real x
  let v := h1Real (h1Scale Complex.I x)
  have hu (r : Vec3) : u.psi r = ((x.psi r).re : ℂ) := h1Real_apply x r
  have hv (r : Vec3) : v.psi r = ((-(x.psi r).im : ℝ) : ℂ) := by
    unfold v
    rw [h1Real_apply]
    change ((Complex.I * x.psi r).re : ℂ) = _
    simp
  refine ⟨u, v, fun r => by rw [hu]; simp, fun r => by rw [hv]; simp, ?_⟩
  intro k
  have hr (r : Vec3) : rho x r = 1 * rho u r + 1 * rho v r := by
    unfold rho rhoFun
    rw [hu, hv]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  simpa using rhoHat_linear u v x 1 1 hr k

private lemma real_quadrature_density (x y : H1State3D)
    (hx : ∀ r, (x.psi r).im = 0) (hy : ∀ r, (y.psi r).im = 0)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (r : Vec3) :
    rho (h1Add (h1Scale (Real.sqrt a : ℂ) x)
      (h1Scale (Complex.I * (Real.sqrt b : ℂ)) y)) r =
      a * rho x r + b * rho y r := by
  change ‖(Real.sqrt a : ℂ) * x.psi r +
    Complex.I * (Real.sqrt b : ℂ) * y.psi r‖ ^ 2 =
      a * ‖x.psi r‖ ^ 2 + b * ‖y.psi r‖ ^ 2
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, hx, hy]
  linear_combination (x.psi r).re ^ 2 * Real.sq_sqrt ha +
    (y.psi r).re ^ 2 * Real.sq_sqrt hb

private def positiveCross (x y : H1State3D) : Prop :=
  Integrable (fun k : Vec3 => (rhoHat x k * star (rhoHat y k)).re) volume ∧
    0 ≤ ∫ k : Vec3, (rhoHat x k * star (rhoHat y k)).re

private lemma real_positive_cross (x y : H1State3D)
    (hx : ∀ r, (x.psi r).im = 0) (hy : ∀ r, (y.psi r).im = 0) :
    positiveCross x y := by
  let z := h1Add (h1Scale (Real.sqrt 1 : ℂ) x)
    (h1Scale (Complex.I * (Real.sqrt 1 : ℂ)) y)
  have hr : ∀ r, rho z r = 1 * rho x r + 1 * rho y r :=
    real_quadrature_density x y hx hy 1 1 (by norm_num) (by norm_num)
  have hh (k : Vec3) : rhoHat z k = rhoHat x k + rhoHat y k := by
    simpa using rhoHat_linear x y z 1 1 hr k
  have he : (fun k : Vec3 => (rhoHat x k * star (rhoHat y k)).re) =
      fun k => (‖rhoHat z k‖ ^ 2 - ‖rhoHat x k‖ ^ 2 - ‖rhoHat y k‖ ^ 2) / 2 := by
    funext k
    rw [hh]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def,
      Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im]
    ring
  obtain ⟨ix, px⟩ := plancherel3_rho x
  obtain ⟨iy, py⟩ := plancherel3_rho y
  obtain ⟨iz, pz⟩ := plancherel3_rho z
  have izx : Integrable (fun k : Vec3 =>
      ‖rhoHat z k‖ ^ 2 - ‖rhoHat x k‖ ^ 2) volume := iz.sub ix
  have hρ : rhoL2Sq z = rhoL2Sq x + 2 * overlap x y + rhoL2Sq y := by
    change (∫ r : Vec3, rho z r ^ 2) = _
    simp_rw [hr]
    rw [integral_density_square]
    ring
  unfold positiveCross
  rw [he]
  refine ⟨(izx.sub iy).div_const 2, ?_⟩
  rw [integral_div, integral_sub izx iy, integral_sub iz ix]
  have hp : 0 < (2 * Real.pi) ^ 3 := by positivity
  rw [div_eq_iff hp.ne'] at px py pz
  rw [pz, px, py, hρ]
  nlinarith only [mul_nonneg (overlap_nonneg x y) hp.le]

private lemma positive_cross_symm {x y : H1State3D}
    (h : positiveCross x y) : positiveCross y x := by
  have he : (fun k : Vec3 => (rhoHat y k * star (rhoHat x k)).re) =
      fun k => (rhoHat x k * star (rhoHat y k)).re := by
    funext k
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  unfold positiveCross
  rw [he]
  exact h

private lemma positive_cross_add {x y u v : H1State3D}
    (hs : ∀ k, rhoHat x k = rhoHat u k + rhoHat v k)
    (hu : positiveCross u y) (hv : positiveCross v y) : positiveCross x y := by
  have he : (fun k : Vec3 => (rhoHat x k * star (rhoHat y k)).re) =
      fun k => (rhoHat u k * star (rhoHat y k)).re +
        (rhoHat v k * star (rhoHat y k)).re := by
    funext k
    rw [hs, add_mul, Complex.add_re]
  unfold positiveCross
  rw [he]
  refine ⟨hu.1.add hv.1, ?_⟩
  rw [integral_add hu.1 hv.1]
  exact add_nonneg hu.2 hv.2

private lemma mixed_plancherel_nonneg (x y : H1State3D) :
    Integrable (fun k : Vec3 => (rhoHat x k * star (rhoHat y k)).re) volume ∧
    0 ≤ ∫ k : Vec3, (rhoHat x k * star (rhoHat y k)).re := by
  obtain ⟨u, v, hu, hv, hs⟩ := real_density_split x
  obtain ⟨p, q, hp, hq, ht⟩ := real_density_split y
  have h (w : H1State3D) (hw : ∀ r, (w.psi r).im = 0) : positiveCross w y :=
    positive_cross_symm (positive_cross_add ht
      (real_positive_cross p w hp hw) (real_positive_cross q w hq hw))
  exact positive_cross_add hs (h u hu) (h v hv)

private lemma binary_free_copositive (B : BinaryParams)
    (ha : 0 ≤ gTilde11 B) (hc : 0 ≤ gTilde22 B) (hb : 0 ≤ gTilde12 B)
    (x y : H1State3D) : 0 ≤ binaryDipolarInt B x y := by
  let F : Vec3 → ℝ := fun k =>
    binaryFourierForm B (kHatZSq k) (rhoHat x k) (rhoHat y k)
  let H : Vec3 → ℝ := fun k =>
    gTilde11 B * ‖rhoHat x k‖ ^ 2 +
      2 * gTilde12 B * (rhoHat x k * star (rhoHat y k)).re +
      gTilde22 B * ‖rhoHat y k‖ ^ 2
  obtain ⟨hm, hp⟩ := mixed_plancherel_nonneg x y
  have h1 := (plancherel3_rho x).1.const_mul (gTilde11 B)
  have h2 := hm.const_mul (2 * gTilde12 B)
  have h3 := (plancherel3_rho y).1.const_mul (gTilde22 B)
  have hh : Integrable H volume := (h1.add h2).add h3
  have hhn : 0 ≤ ∫ k : Vec3, H k := by
    unfold H
    have h12 : Integrable (fun k : Vec3 =>
        gTilde11 B * ‖rhoHat x k‖ ^ 2 +
        2 * gTilde12 B * (rhoHat x k * star (rhoHat y k)).re) volume :=
      h1.add h2
    rw [integral_add h12 h3, integral_add h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul]
    exact add_nonneg (add_nonneg
      (mul_nonneg ha (integral_nonneg fun _ => sq_nonneg _))
      (mul_nonneg (by positivity) hp))
      (mul_nonneg hc (integral_nonneg fun _ => sq_nonneg _))
  have hfn : 0 ≤ ∫ k : Vec3, F k := by
    by_cases hf : Integrable F volume
    · refine hhn.trans (integral_mono hh hf ?_)
      intro k
      unfold F H
      rw [binary_fourier_decomposition]
      exact le_add_of_nonneg_right (mul_nonneg (kHatZSq_nonneg k)
        (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    · rw [integral_undef hf]
  change 0 ≤ (1 / 2 : ℝ) * ((∫ k : Vec3, F k) / (2 * Real.pi) ^ 3)
  exact mul_nonneg (by norm_num) (div_nonneg hfn (by positivity))

private lemma negative_mixed_direction {a b c : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : Real.sqrt (a * c) < b) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ a * x ^ 2 - 2 * b * x * y + c * y ^ 2 < 0 := by
  have hbp := (Real.sqrt_nonneg _).trans_lt hb
  have hdet : a * c < b ^ 2 := by
    nlinarith [Real.sq_sqrt (mul_nonneg ha hc), Real.sqrt_nonneg (a * c)]
  rcases eq_or_lt_of_le ha with h | h
  · subst a
    refine ⟨(c + 1) / (2 * b), 1, by positivity, by norm_num, ?_⟩
    have he : 2 * b * ((c + 1) / (2 * b)) = c + 1 := by
      field_simp
    nlinarith
  · refine ⟨b, a, hbp, h, ?_⟩
    have he := mul_neg_of_pos_of_neg h (sub_neg.mpr hdet)
    nlinarith only [he]

private lemma collapse_direction (B : BinaryParams)
    (h : gTilde11 B < 0 ∨ gTilde22 B < 0 ∨
      (0 ≤ gTilde11 B ∧ 0 ≤ gTilde22 B ∧
        gTilde12 B < -Real.sqrt (gTilde11 B * gTilde22 B))) :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧
      gTilde11 B * x ^ 2 + 2 * gTilde12 B * x * y + gTilde22 B * y ^ 2 < 0 := by
  rcases h with h | h | ⟨ha, hc, hb⟩
  · exact ⟨1, 0, by norm_num, le_rfl, by simpa using h⟩
  · exact ⟨0, 1, le_rfl, by norm_num, by simpa using h⟩
  · obtain ⟨x, y, hx, hy, he⟩ :=
      negative_mixed_direction (b := -gTilde12 B) ha hc (by linarith)
    exact ⟨x, y, hx.le, hy.le, by linarith⟩

private noncomputable def boxWave (L : BoxParams) (n : Fin 3 → ℤ)
    (r : Vec3) : ℂ :=
  Complex.exp (-Complex.I * ((inner ℝ (L.kVec n) r : ℝ) : ℂ))

private noncomputable def boxPhase (L : BoxParams) (n : Fin 3 → ℤ) :
    Vec3 →L[ℝ] ℂ :=
  (-Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ (L.kVec n)))

private lemma boxWave_smooth (L : BoxParams) (n : Fin 3 → ℤ) :
    ContDiff ℝ 1 (boxWave L n) := by
  change ContDiff ℝ 1 (fun r => Complex.exp (boxPhase L n r))
  fun_prop

private lemma boxWave_norm (L : BoxParams) (n : Fin 3 → ℤ) (r : Vec3) :
    ‖boxWave L n r‖ = 1 := by
  simp [boxWave, Complex.norm_exp]

private lemma boxWave_zero (L : BoxParams) (r : Vec3) :
    boxWave L 0 r = 1 := by
  have hk : L.kVec 0 = 0 := by
    ext j
    fin_cases j <;> simp [BoxParams.kVec]
  simp [boxWave, hk]

private lemma boxWave_add (L : BoxParams) (n m : Fin 3 → ℤ) (r : Vec3) :
    boxWave L (n + m) r = boxWave L n r * boxWave L m r := by
  have hk : L.kVec (n + m) = L.kVec n + L.kVec m := by
    ext j
    fin_cases j <;> simp [BoxParams.kVec, mul_add, add_div]
  unfold boxWave
  rw [hk, inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma boxWave_neg (L : BoxParams) (n : Fin 3 → ℤ) (r : Vec3) :
    boxWave L (-n) r = star (boxWave L n r) := by
  have hn : boxWave L n r ≠ 0 := Complex.exp_ne_zero _
  apply mul_left_cancel₀ hn
  rw [← boxWave_add, add_neg_cancel, boxWave_zero,
    Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, boxWave_norm]
  norm_num

private lemma boxWave_period (L : BoxParams) (n : Fin 3 → ℤ)
    (j : Fin 3) (d : ℝ)
    (h : d * (L.kVec n) j = 0 ∨ d * (L.kVec n) j = 2 * Real.pi) :
    ∀ r : Vec3, boxWave L n (r + d • EuclideanSpace.single j 1) =
      boxWave L n r := by
  intro r
  have hi : inner ℝ (L.kVec n) (d • EuclideanSpace.single j 1) =
      d * (L.kVec n) j := by
    simp [inner_smul_right, EuclideanSpace.inner_single_right]
    <;> ring
  unfold boxWave
  rw [inner_add_right, hi, Complex.ofReal_add, mul_add, Complex.exp_add]
  rcases h with h | h
  · simp [h]
  · have he : -Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
        -(2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [h, he, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]

private lemma box_continuous_integrable (L : BoxParams) {f : Vec3 → ℂ}
    (hf : Continuous f) : Integrable f (volume.restrict L.domain) := by
  let R := Real.sqrt (L.Lx ^ 2 + L.Ly ^ 2 + L.Lz ^ 2)
  have hi : IntegrableOn f (Metric.closedBall (0 : Vec3) R) volume :=
    hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  apply hi.mono_set
  intro r hr
  obtain ⟨hx, hx', hy, hy', hz, hz'⟩ := hr
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  unfold R
  apply Real.sqrt_le_sqrt
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  exact add_le_add (add_le_add (pow_le_pow_left₀ hx hx'.le 2)
    (pow_le_pow_left₀ hy hy'.le 2)) (pow_le_pow_left₀ hz hz'.le 2)

private lemma boxWave_integral (L : BoxParams) (n : Fin 3 → ℤ) :
    (∫ r in L.domain, boxWave L n r) =
      if n = 0 then (L.vol : ℂ) else 0 := by
  let P : PhysicalParams :=
    ⟨1, 1, 0, 0, 0, by norm_num, by norm_num, le_rfl, le_rfl⟩
  obtain ⟨u, hu, hg, hm⟩ :=
    torus_uniform_exists L (rhoBar := 1) (by norm_num)
  have ht : torusKinetic P u = 0 := by
    simp [torusKinetic, hg]
  have he : torusRhoHat L u.psi n = ∫ r in L.domain, boxWave L n r := by
    simp [torusRhoHat, hu, boxWave]
  rw [← he]
  split
  next hn =>
    rw [hn, (torus_parseval_and_rigidity P u).1, hm, one_mul]
  next hn =>
    exact torus_constant_modes P u ht n hn

private lemma box_smooth_weak (L : BoxParams) (u : Vec3 → ℂ)
    (hu : ContDiff ℝ 1 u)
    (hux : ∀ r : Vec3, u (r + L.Lx • EuclideanSpace.single 0 1) = u r)
    (huy : ∀ r : Vec3, u (r + L.Ly • EuclideanSpace.single 1 1) = u r)
    (huz : ∀ r : Vec3, u (r + L.Lz • EuclideanSpace.single 2 1) = u r)
    (j : Fin 3) (φ : Vec3 → ℂ) (hφ : ContDiff ℝ 1 φ)
    (hx : ∀ r : Vec3, φ (r + L.Lx • EuclideanSpace.single 0 1) = φ r)
    (hy : ∀ r : Vec3, φ (r + L.Ly • EuclideanSpace.single 1 1) = φ r)
    (hz : ∀ r : Vec3, φ (r + L.Lz • EuclideanSpace.single 2 1) = φ r) :
    (∫ r in L.domain, u r * fderiv ℝ φ r (EuclideanSpace.single j 1)) =
      -(∫ r in L.domain, fderiv ℝ u r (EuclideanSpace.single j 1) * φ r) := by
  obtain ⟨w, hw, hgw, _⟩ :=
    torus_uniform_exists L (rhoBar := 1) (by norm_num)
  have he := w.weakDeriv j (fun r => u r * φ r) (hu.mul hφ)
    (fun r => by rw [hux, hx])
    (fun r => by rw [huy, hy])
    (fun r => by rw [huz, hz])
  simp only [hw, hgw, Real.sqrt_one, Complex.ofReal_one, one_mul,
    zero_mul, integral_zero, neg_zero] at he
  have hd (r : Vec3) :
      fderiv ℝ (fun s => u s * φ s) r (EuclideanSpace.single j 1) =
        u r * fderiv ℝ φ r (EuclideanSpace.single j 1) +
          fderiv ℝ u r (EuclideanSpace.single j 1) * φ r := by
    change fderiv ℝ (u * φ) r (EuclideanSpace.single j 1) = _
    rw [((hu.differentiable one_ne_zero r).hasFDerivAt.mul
      (hφ.differentiable one_ne_zero r).hasFDerivAt).fderiv]
    change u r * fderiv ℝ φ r (EuclideanSpace.single j 1) +
      φ r * fderiv ℝ u r (EuclideanSpace.single j 1) = _
    rw [mul_comm (φ r)]
  have hi : Integrable (fun r : Vec3 =>
      u r * fderiv ℝ φ r (EuclideanSpace.single j 1))
      (volume.restrict L.domain) :=
    box_continuous_integrable L (hu.continuous.mul
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const))
  have hj : Integrable (fun r : Vec3 =>
      fderiv ℝ u r (EuclideanSpace.single j 1) * φ r)
      (volume.restrict L.domain) :=
    box_continuous_integrable L
      (((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        hφ.continuous)
  simp_rw [hd] at he
  rw [integral_add hi hj] at he
  exact eq_neg_iff_add_eq_zero.mpr he

private lemma boxWave_derivative (L : BoxParams) (m : Fin 3 → ℤ)
    (a d : ℝ) (r : Vec3) (j : Fin 3) :
    fderiv ℝ (fun s => (a : ℂ) + (d : ℂ) * boxWave L m s) r
        (EuclideanSpace.single j 1) =
      (d : ℂ) * ((-Complex.I * ((L.kVec m) j : ℂ)) * boxWave L m r) := by
  let A := boxPhase L m
  have hi : A (EuclideanSpace.single j 1) =
      -Complex.I * ((L.kVec m) j : ℂ) := by
    change -Complex.I *
      ((inner ℝ (L.kVec m) (EuclideanSpace.single j 1) : ℝ) : ℂ) = _
    simp [EuclideanSpace.inner_single_right]
  have hd := ((Complex.hasDerivAt_exp (A r)).hasFDerivAt.restrictScalars ℝ).comp
    r A.hasFDerivAt
  have hd' := (hd.const_smul (d : ℂ)).const_add (a : ℂ)
  change fderiv ℝ (fun s => (a : ℂ) + ((d : ℂ) • (Complex.exp ∘ A)) s) r
    (EuclideanSpace.single j 1) = _
  rw [hd'.fderiv]
  change (d : ℂ) * (A (EuclideanSpace.single j 1) * Complex.exp (A r)) = _
  rw [hi] <;> rfl

private lemma boxWave_state (L : BoxParams) (m : Fin 3 → ℤ)
    (hpx : ∀ r : Vec3, boxWave L m (r + L.Lx • EuclideanSpace.single 0 1) =
      boxWave L m r)
    (hpy : ∀ r : Vec3, boxWave L m (r + L.Ly • EuclideanSpace.single 1 1) =
      boxWave L m r)
    (hpz : ∀ r : Vec3, boxWave L m (r + L.Lz • EuclideanSpace.single 2 1) =
      boxWave L m r)
    (a d : ℝ) :
    ∃ u : TorusState3D L,
      (∀ r, u.psi r = (a : ℂ) + (d : ℂ) * boxWave L m r) ∧
      ∀ r j, u.grad r j =
        (d : ℂ) * ((-Complex.I * ((L.kVec m) j : ℂ)) * boxWave L m r) := by
  let p : Vec3 → ℂ := fun r => (a : ℂ) + (d : ℂ) * boxWave L m r
  let g : Vec3 → Fin 3 → ℂ := fun r j =>
    (d : ℂ) * ((-Complex.I * ((L.kVec m) j : ℂ)) * boxWave L m r)
  have hp : ContDiff ℝ 1 p := by
    unfold p
    exact contDiff_const.add (contDiff_const.mul (boxWave_smooth L m))
  have hx (r : Vec3) : p (r + L.Lx • EuclideanSpace.single 0 1) = p r := by
    unfold p
    rw [hpx]
  have hy (r : Vec3) : p (r + L.Ly • EuclideanSpace.single 1 1) = p r := by
    unfold p
    rw [hpy]
  have hz (r : Vec3) : p (r + L.Lz • EuclideanSpace.single 2 1) = p r := by
    unfold p
    rw [hpz]
  obtain ⟨w, hw, _, _⟩ :=
    torus_uniform_exists L (rhoBar := 1) (by norm_num)
  have hw' : w.psi = fun _ : Vec3 => (1 : ℂ) := by
    funext r
    simp [hw]
  have hwave {q : ENNReal} (hq : MemLp w.psi q (volume.restrict L.domain)) :
      MemLp (boxWave L m) q (volume.restrict L.domain) := by
    refine hq.mono (boxWave_smooth L m).continuous.aestronglyMeasurable ?_
    filter_upwards with r
    simp [hw, boxWave_norm]
  have hmem {q : ENNReal} (hq : MemLp w.psi q (volume.restrict L.domain)) :
      MemLp p q (volume.restrict L.domain) := by
    have hc : MemLp (fun _ : Vec3 => (a : ℂ)) q (volume.restrict L.domain) := by
      have h := hq.const_mul (a : ℂ)
      rw [hw'] at h
      simpa only [mul_one] using h
    exact hc.add ((hwave hq).const_mul (d : ℂ))
  have hgrad (j : Fin 3) :
      MemLp (fun r => g r j) 2 (volume.restrict L.domain) :=
    ((hwave w.memLp_psi).const_mul
      (-Complex.I * ((L.kVec m) j : ℂ))).const_mul (d : ℂ)
  have hd (r : Vec3) (j : Fin 3) :
      fderiv ℝ p r (EuclideanSpace.single j 1) = g r j :=
    boxWave_derivative L m a d r j
  let u : TorusState3D L := {
    psi := p
    grad := g
    periodic_x := hx
    periodic_y := hy
    periodic_z := hz
    memLp_psi := hmem w.memLp_psi
    memLp_grad := hgrad
    weakDeriv := by
      intro j φ hφ h1 h2 h3
      have he := box_smooth_weak L p hp hx hy hz j φ hφ h1 h2 h3
      simp_rw [hd] at he
      exact he
    memLp_four := hmem w.memLp_four
    memLp_five := hmem w.memLp_five
  }
  exact ⟨u, fun _ => rfl, fun _ _ => rfl⟩

private lemma boxWave_density (a d : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    ((‖(a : ℂ) + (d : ℂ) * z‖ ^ 2 : ℝ) : ℂ) =
      ((a ^ 2 + d ^ 2 : ℝ) : ℂ) + ((a * d : ℝ) : ℂ) * z +
        ((a * d : ℝ) : ℂ) * star z := by
  have hs : z.re * z.re + z.im * z.im = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) hz
    simpa only [Complex.sq_norm, Complex.normSq_apply, one_pow] using h
  apply Complex.ext
  · simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.sq_norm,
      Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    linear_combination d ^ 2 * hs
  · simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring

private lemma boxWave_coefficients (L : BoxParams) (m : Fin 3 → ℤ)
    (u : TorusState3D L) (a d : ℝ)
    (hu : ∀ r, u.psi r = (a : ℂ) + (d : ℂ) * boxWave L m r)
    (n : Fin 3 → ℤ) :
    torusRhoHat L u.psi n =
      ((a ^ 2 + d ^ 2 : ℝ) : ℂ) * (if n = 0 then (L.vol : ℂ) else 0) +
      ((a * d : ℝ) : ℂ) * (if n + m = 0 then (L.vol : ℂ) else 0) +
      ((a * d : ℝ) : ℂ) * (if n + -m = 0 then (L.vol : ℂ) else 0) := by
  let A : ℂ := ((a ^ 2 + d ^ 2 : ℝ) : ℂ)
  let D : ℂ := ((a * d : ℝ) : ℂ)
  have hi (c : ℂ) (k : Fin 3 → ℤ) :
      Integrable (fun r => c * boxWave L k r) (volume.restrict L.domain) :=
    box_continuous_integrable L
      (continuous_const.mul (boxWave_smooth L k).continuous)
  have h12 : Integrable (fun r => A * boxWave L n r + D * boxWave L (n + m) r)
      (volume.restrict L.domain) := (hi A n).add (hi D (n + m))
  calc
    _ = ∫ r in L.domain, A * boxWave L n r + D * boxWave L (n + m) r +
          D * boxWave L (n + -m) r := by
      apply integral_congr_ae
      filter_upwards with r
      change boxWave L n r * ((‖u.psi r‖ ^ 2 : ℝ) : ℂ) = _
      rw [hu, boxWave_density a d _ (boxWave_norm L m r),
        boxWave_add, boxWave_add, boxWave_neg]
      unfold A D
      ring
    _ = _ := by
      rw [integral_add h12 (hi D (n + -m)), integral_add (hi A n) (hi D (n + m)),
        integral_const_mul, integral_const_mul, integral_const_mul,
        boxWave_integral, boxWave_integral, boxWave_integral]
      <;> rfl

private lemma boxWave_kinetic (L : BoxParams) (P : PhysicalParams)
    (m : Fin 3 → ℤ) (u : TorusState3D L) (d : ℝ)
    (hg : ∀ r j, u.grad r j =
      (d : ℂ) * ((-Complex.I * ((L.kVec m) j : ℂ)) * boxWave L m r)) :
    torusKinetic P u =
      P.hbar ^ 2 / (2 * P.mass) * d ^ 2 * rSq (L.kVec m) * L.vol := by
  have hi (j : Fin 3) : (∫ r in L.domain, ‖u.grad r j‖ ^ 2) =
      d ^ 2 * ((L.kVec m) j) ^ 2 * L.vol := by
    rw [← torus_integral_one L, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with r
    rw [hg]
    simp only [norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, boxWave_norm, one_mul, mul_one, mul_pow, sq_abs]
  unfold torusKinetic
  rw [hi, hi, hi]
  unfold rSq
  ring

private lemma transverse_wave_index (L : BoxParams) :
    ∃ m : Fin 3 → ℤ, m ≠ 0 ∧ m ≠ -m ∧ m 2 = 0 ∧
      rSq (L.kVec m) = (2 * Real.pi / max L.Lx L.Ly) ^ 2 ∧
      (∀ r : Vec3, boxWave L m (r + L.Lx • EuclideanSpace.single 0 1) =
        boxWave L m r) ∧
      (∀ r : Vec3, boxWave L m (r + L.Ly • EuclideanSpace.single 1 1) =
        boxWave L m r) ∧
      (∀ r : Vec3, boxWave L m (r + L.Lz • EuclideanSpace.single 2 1) =
        boxWave L m r) := by
  rcases le_total L.Ly L.Lx with h | h
  · refine ⟨![1, 0, 0], ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
    · intro he
      have hh := congrFun he 0
      norm_num at hh
    · intro he
      have hh := congrFun he 0
      norm_num at hh
    · simp [rSq, BoxParams.kVec, max_eq_left h]
    · apply boxWave_period
      right
      simp [BoxParams.kVec]
      <;> field_simp [L.hLx.ne']
    · apply boxWave_period
      left
      simp [BoxParams.kVec]
    · apply boxWave_period
      left
      simp [BoxParams.kVec]
  · refine ⟨![0, 1, 0], ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
    · intro he
      have hh := congrFun he 1
      norm_num at hh
    · intro he
      have hh := congrFun he 1
      norm_num at hh
    · simp [rSq, BoxParams.kVec, max_eq_right h]
    · apply boxWave_period
      left
      simp [BoxParams.kVec]
    · apply boxWave_period
      right
      simp [BoxParams.kVec]
      <;> field_simp [L.hLy.ne']
    · apply boxWave_period
      left
      simp [BoxParams.kVec]

private lemma transverse_wave_sum (L : BoxParams) (m : Fin 3 → ℤ)
    (hm : m ≠ -m) :
    HasSum (fun n : Fin 3 → ℤ =>
      ‖(if n = m then ((L.vol / 2 : ℝ) : ℂ) else 0) +
        (if n = -m then ((L.vol / 2 : ℝ) : ℂ) else 0)‖ ^ 2)
      (L.vol ^ 2 / 2) := by
  have hs (p : Fin 3 → ℤ) :
      HasSum (fun n => if n = p then (L.vol / 2) ^ 2 else (0 : ℝ))
        ((L.vol / 2) ^ 2) := by
    simpa only [eq_comm] using (hasSum_ite_eq p ((L.vol / 2) ^ 2))
  have he : (fun n : Fin 3 → ℤ =>
      ‖(if n = m then ((L.vol / 2 : ℝ) : ℂ) else 0) +
        (if n = -m then ((L.vol / 2 : ℝ) : ℂ) else 0)‖ ^ 2) =
      fun n => (if n = m then (L.vol / 2) ^ 2 else (0 : ℝ)) +
        (if n = -m then (L.vol / 2) ^ 2 else (0 : ℝ)) := by
    funext n
    by_cases hn : n = m
    · have hn' : n ≠ -m := hn ▸ hm
      simp only [if_pos hn, if_neg hn', add_zero, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    · by_cases hn' : n = -m
      · simp only [if_neg hn, if_pos hn', zero_add, Complex.norm_real,
          Real.norm_eq_abs, sq_abs]
      · simp [hn, hn']
  rw [he, show L.vol ^ 2 / 2 = (L.vol / 2) ^ 2 + (L.vol / 2) ^ 2 by ring]
  exact (hs m).add (hs (-m))

private lemma torus_plane_wave_family (L : BoxParams) :
    ∃ f : (Fin 3 → ℤ) → ℂ,
      f 0 = 0 ∧
      (∀ n, f n ≠ 0 → kHatZSq (L.kVec n) = 0) ∧
      HasSum (fun n => ‖f n‖ ^ 2) (L.vol ^ 2 / 2) ∧
      ∀ (P : PhysicalParams) (ρ b : ℝ), 0 < ρ → |b| ≤ ρ →
        ∃ u : TorusState3D L,
          torusMass u = ρ * L.vol ∧
          (∀ r, u.grad r 2 = 0) ∧
          (∀ n, n ≠ 0 → torusRhoHat L u.psi n = (b : ℂ) * f n) ∧
          torusKinetic P u ≤
            P.hbar ^ 2 / (2 * P.mass) * ρ *
              (2 * Real.pi / max L.Lx L.Ly) ^ 2 * L.vol := by
  obtain ⟨m, hm, hm', hm2, hk, hpx, hpy, hpz⟩ := transverse_wave_index L
  let f : (Fin 3 → ℤ) → ℂ := fun n =>
    (if n = m then ((L.vol / 2 : ℝ) : ℂ) else 0) +
    (if n = -m then ((L.vol / 2 : ℝ) : ℂ) else 0)
  have hmneg : -m ≠ 0 := neg_ne_zero.mpr hm
  refine ⟨f, ?_, ?_, transverse_wave_sum L m hm', ?_⟩
  · simp [f, Ne.symm hm, Ne.symm hmneg]
  · intro n hn
    have hs : n = m ∨ n = -m := by
      by_contra! h
      exact hn (by simp [f, h.1, h.2])
    have h2 : n 2 = 0 := by
      rcases hs with h | h
      · rw [h, hm2]
      · simp [h, hm2]
    simp [kHatZSq, BoxParams.kVec, h2]
  intro P ρ b hρ hb
  have hb' := abs_le.mp hb
  have hp : 0 ≤ ρ + b := by linarith [hb'.1]
  have hn : 0 ≤ ρ - b := by linarith [hb'.2]
  let a := (Real.sqrt (ρ + b) + Real.sqrt (ρ - b)) / 2
  let d := (Real.sqrt (ρ + b) - Real.sqrt (ρ - b)) / 2
  have ha : a ^ 2 + d ^ 2 = ρ := by
    unfold a d
    nlinarith only [Real.sq_sqrt hp, Real.sq_sqrt hn]
  have hd : a * d = b / 2 := by
    unfold a d
    nlinarith only [Real.sq_sqrt hp, Real.sq_sqrt hn]
  have hdle : d ^ 2 ≤ ρ := by nlinarith [sq_nonneg a]
  obtain ⟨u, hu, hg⟩ := boxWave_state L m hpx hpy hpz a d
  have hF (n : Fin 3 → ℤ) := boxWave_coefficients L m u a d hu n
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · apply Complex.ofReal_injective
    rw [← (torus_parseval_and_rigidity P u).1, hF, ha]
    simp [hm, hmneg]
  · intro r
    rw [hg]
    simp [BoxParams.kVec, hm2]
  · intro n hn'
    rw [hF, hd, if_neg hn']
    simp only [show n + m = 0 ↔ n = -m from eq_neg_iff_add_eq_zero.symm,
      show n + -m = 0 ↔ n = m by rw [← sub_eq_add_neg, sub_eq_zero]]
    unfold f
    split_ifs <;> push_cast <;> ring
  · rw [boxWave_kinetic L P m u d hg, hk]
    have hmass := P.hmass
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdle (by positivity)) (sq_nonneg _))
      (box_vol_pos L).le

private lemma proportional_fourier_form (B : BinaryParams) (a b : ℝ) (z : ℂ) :
    binaryFourierForm B 0 ((a : ℂ) * z) ((b : ℂ) * z) =
      (gTilde11 B * a ^ 2 + 2 * gTilde12 B * a * b + gTilde22 B * b ^ 2) *
        ‖z‖ ^ 2 := by
  rw [binary_fourier_decomposition]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma torus_two_mode_interaction {L : BoxParams}
    (B : BinaryParams) (u v : TorusState3D L) (a b : ℝ)
    (f : (Fin 3 → ℤ) → ℂ) (hf : f 0 = 0)
    (hz : ∀ n, f n ≠ 0 → kHatZSq (L.kVec n) = 0)
    (hs : HasSum (fun n => ‖f n‖ ^ 2) (L.vol ^ 2 / 2))
    (hu : ∀ n, n ≠ 0 → torusRhoHat L u.psi n = (a : ℂ) * f n)
    (hv : ∀ n, n ≠ 0 → torusRhoHat L v.psi n = (b : ℂ) * f n) :
    binaryTorusDipolarInt B 0 u v =
      (gTilde11 B * a ^ 2 + 2 * gTilde12 B * a * b + gTilde22 B * b ^ 2) *
        L.vol / 4 := by
  let Q := gTilde11 B * a ^ 2 + 2 * gTilde12 B * a * b + gTilde22 B * b ^ 2
  have he : (fun n : Fin 3 → ℤ => if n = 0 then (0 : ℝ) else
      binaryFourierForm B (kHatZSq (L.kVec n))
        (torusRhoHat L u.psi n) (torusRhoHat L v.psi n)) =
      fun n => Q * ‖f n‖ ^ 2 := by
    funext n
    by_cases hn : n = 0
    · simp [hn, hf]
    rw [if_neg hn, hu n hn, hv n hn]
    by_cases h : f n = 0
    · simp [h, binaryFourierForm]
    rw [hz n h]
    exact proportional_fourier_form B a b (f n)
  change (1 / (2 * L.vol)) *
    (∑' n : Fin 3 → ℤ, if n = 0 then (0 : ℝ) else
      binaryFourierForm B (kHatZSq (L.kVec n))
        (torusRhoHat L u.psi n) (torusRhoHat L v.psi n)) + 0 = Q * L.vol / 4
  rw [he, tsum_mul_left, hs.tsum_eq]
  have hL := box_vol_pos L
  field_simp
  <;> ring

private lemma torus_transverse_trial (B : BinaryParams)
    (ρ σ x y : ℝ) (hρ : 0 < ρ) (hσ : 0 < σ) (hx : 0 < x) (hy : 0 < y)
    (hneg : gTilde11 B * x ^ 2 - 2 * gTilde12 B * x * y + gTilde22 B * y ^ 2 < 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ (L : BoxParams), R ≤ max L.Lx L.Ly →
      ∃ u v : TorusState3D L,
        torusMass u = ρ * L.vol ∧ torusMass v = σ * L.vol ∧
        (∀ r : Vec3, u.grad r 2 = 0 ∧ v.grad r 2 = 0) ∧
        binaryTorusDipolarMF B 0 u v < 0 := by
  let ε := min (ρ / x) (σ / y)
  let A := B.hbar ^ 2 / (2 * B.m1) * ρ
  let C := B.hbar ^ 2 / (2 * B.m2) * σ
  let K := (A + C) * (2 * Real.pi) ^ 2
  let Q := gTilde11 B * x ^ 2 - 2 * gTilde12 B * x * y + gTilde22 B * y ^ 2
  let δ := -(ε ^ 2 * Q / 4)
  have he : 0 < ε := by unfold ε; positivity
  have hq : Q < 0 := hneg
  have hd : 0 < δ := neg_pos.mpr
    (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos he) hq) (by norm_num))
  have hm1 := B.hm1
  have hm2 := B.hm2
  have hh := B.hhbar
  have hk : 0 < K := by unfold K A C; positivity
  have ha : |ε * x| ≤ ρ := by
    rw [abs_of_pos (mul_pos he hx)]
    exact (le_div_iff₀ hx).mp (min_le_left _ _)
  have hb : |-(ε * y)| ≤ σ := by
    rw [abs_neg, abs_of_pos (mul_pos he hy)]
    exact (le_div_iff₀ hy).mp (min_le_right _ _)
  refine ⟨K / δ + 1, by positivity, ?_⟩
  intro L hL
  let l := max L.Lx L.Ly
  have hl : 0 < l := lt_of_lt_of_le L.hLx (le_max_left _ _)
  have hl1 : 1 ≤ l := by
    change K / δ + 1 ≤ l at hL
    linarith [div_pos hk hd]
  have hkl : K / l ^ 2 < δ := by
    apply (div_lt_iff₀ (by positivity)).mpr
    have hlt : K / δ < l := by
      change K / δ + 1 ≤ l at hL
      linarith
    have hlt' := (div_lt_iff₀ hd).mp hlt
    have hs : l ≤ l ^ 2 := by nlinarith
    nlinarith only [hlt', mul_le_mul_of_nonneg_left hs hd.le]
  obtain ⟨f, hf, hz, hs, hfamily⟩ := torus_plane_wave_family L
  obtain ⟨u, hu, hgu, hfu, htu⟩ :=
    hfamily (firstPhysical B) ρ (ε * x) hρ ha
  obtain ⟨v, hv, hgv, hfv, htv⟩ :=
    hfamily (secondPhysical B) σ (-(ε * y)) hσ hb
  refine ⟨u, v, hu, hv, fun r => ⟨hgu r, hgv r⟩, ?_⟩
  have hi := torus_two_mode_interaction B u v (ε * x) (-(ε * y))
    f hf hz hs hfu hfv
  have hi' : binaryTorusDipolarInt B 0 u v = -δ * L.vol := by
    rw [hi]
    unfold δ Q
    ring
  change torusKinetic (firstPhysical B) u ≤
    A * (2 * Real.pi / l) ^ 2 * L.vol at htu
  change torusKinetic (secondPhysical B) v ≤
    C * (2 * Real.pi / l) ^ 2 * L.vol at htv
  have ht : binaryTorusKinetic B u v ≤ K / l ^ 2 * L.vol := by
    change torusKinetic (firstPhysical B) u + torusKinetic (secondPhysical B) v ≤ _
    refine (add_le_add htu htv).trans_eq ?_
    unfold K
    rw [div_pow]
    ring
  unfold binaryTorusDipolarMF
  rw [hi']
  linarith only [ht, mul_lt_mul_of_pos_right hkl (box_vol_pos L)]

private lemma binary_torus_immiscible (B : BinaryParams)
    (ha : 0 ≤ gTilde11 B) (hc : 0 ≤ gTilde22 B)
    (hb : Real.sqrt (gTilde11 B * gTilde22 B) < gTilde12 B)
    (c ρ σ Lz : ℝ) (hρ : 0 < ρ) (hσ : 0 < σ) (_hz : 0 < Lz) :
    ∃ R : ℝ, 0 < R ∧ ∀ L : BoxParams, R ≤ max L.Lx L.Ly → L.Lz = Lz →
      ∃ x y : TorusState3D L,
        torusMass x = ρ * L.vol ∧ torusMass y = σ * L.vol ∧
        (∀ r : Vec3, x.grad r 2 = 0 ∧ y.grad r 2 = 0) ∧
        binaryTorusDipolarMF B c x y < c := by
  obtain ⟨a, b, ha', hb', hq⟩ := negative_mixed_direction ha hc hb
  obtain ⟨R, hR, ht⟩ := torus_transverse_trial B ρ σ a b hρ hσ ha' hb' hq
  refine ⟨R, hR, ?_⟩
  intro L hL _
  obtain ⟨x, y, hx, hy, hg, he⟩ := ht L hL
  refine ⟨x, y, hx, hy, hg, ?_⟩
  unfold binaryTorusDipolarMF binaryTorusDipolarInt at he ⊢
  linarith

private lemma shape_factor_lower {α : ℝ} (ha : 0 < α) (ha1 : α ≤ 1) :
    1 - 6 * α ≤ fDip α := by
  let f : ℝ → ℝ := fun u => α ^ 2 * u ^ 2 / (1 + (α ^ 2 - 1) * u ^ 2)
  have hden (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      0 < 1 + (α ^ 2 - 1) * u ^ 2 := by
    have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
    have ha2 : α ^ 2 ≤ 1 := by nlinarith
    nlinarith only [sq_pos_of_pos ha,
      mul_nonneg (sub_nonneg.mpr ha2) (sub_nonneg.mpr hu2)]
  have hint (a b : ℝ) (ha' : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      IntervalIntegrable f volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    unfold f
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro u hu
    exact (hden u ⟨ha'.trans hu.1, hu.2.trans hb⟩).ne'
  have h0 : 0 ≤ 1 - α := by linarith
  have h1 : 1 - α ≤ 1 := by linarith
  have hi := hint 0 (1 - α) le_rfl h0 h1
  have hj := hint (1 - α) 1 h0 h1 le_rfl
  have hleft : (∫ u in (0 : ℝ)..(1 - α), f u) ≤
      ∫ _u in (0 : ℝ)..(1 - α), α := by
    apply intervalIntegral.integral_mono_on h0 hi intervalIntegrable_const
    intro u hu
    have hu1 := hu.2.trans h1
    have hu2 : u ^ 2 ≤ u := by nlinarith [hu.1]
    have hd : α ≤ 1 + (α ^ 2 - 1) * u ^ 2 := by
      nlinarith only [hu.2, hu2, mul_nonneg (sq_nonneg α) (sq_nonneg u)]
    apply (div_le_iff₀ (hden u ⟨hu.1, hu1⟩)).mpr
    have hu3 : u ^ 2 ≤ 1 := hu2.trans hu1
    nlinarith only [mul_le_mul_of_nonneg_left hu3 (sq_nonneg α),
      mul_le_mul_of_nonneg_left hd ha.le]
  have hright : (∫ u in (1 - α)..(1 : ℝ), f u) ≤
      ∫ _u in (1 - α)..(1 : ℝ), (1 : ℝ) := by
    apply intervalIntegral.integral_mono_on h1 hj intervalIntegrable_const
    intro u hu
    have hu0 := h0.trans hu.1
    apply (div_le_iff₀ (hden u ⟨hu0, hu.2⟩)).mpr
    nlinarith [hu.2]
  rw [intervalIntegral.integral_const, smul_eq_mul] at hleft hright
  change 1 - 6 * α ≤ 1 - 3 * (∫ u in (0 : ℝ)..1, f u)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj]
  nlinarith [sq_nonneg α]

private lemma negative_prolate_shape (g e : ℝ) (he : 0 ≤ e)
    (hg : g - e / 3 < 0) :
    ∃ α : ℝ, 0 < α ∧ g - fDip α / 3 * e < 0 := by
  let d := -(g - e / 3)
  have hd : 0 < d := neg_pos.mpr hg
  let α := min 1 (d / (2 * e + 1))
  have ha : 0 < α := by unfold α; positivity
  have ha1 : α ≤ 1 := min_le_left _ _
  have hle : α * (2 * e + 1) ≤ d :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hf := mul_le_mul_of_nonneg_right (shape_factor_lower ha ha1) he
  refine ⟨α, ha, ?_⟩
  unfold d at hle
  nlinarith only [hle, hf, ha]

private lemma cubic_below (T E C M : ℝ) (he : E < 0) :
    ∃ t : ℝ, 0 < t ∧ T * t ^ 2 + E * t ^ 3 + C < M := by
  let t := max 1 ((T + |C - M| + 1) / (-E))
  have ht : 1 ≤ t := le_max_left _ _
  have ht0 : 0 < t := by linarith
  have ht2 : 1 ≤ t ^ 2 := by nlinarith
  have hb : T + |C - M| + 1 ≤ t * (-E) :=
    (div_le_iff₀ (neg_pos.mpr he)).mp (le_max_right _ _)
  refine ⟨t, ht0, ?_⟩
  have h1 := mul_le_mul_of_nonneg_right hb (sq_nonneg t)
  have h2 := mul_le_mul_of_nonneg_left ht2 (abs_nonneg (C - M))
  nlinarith only [h1, h2, ht2, le_abs_self (C - M)]

private noncomputable def modeTerm (g e : ℝ) (f : Vec3 → ℝ) (k : Vec3) : ℝ :=
  (g + (kHatZSq k - 1 / 3) * e) * f k

private lemma mode_weight_abs (k : Vec3) : |kHatZSq k - 1 / 3| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [kHatZSq_nonneg k, kHatZSq_le_one k]

private lemma mode_weight_integrable {f : Vec3 → ℝ} (hf : Integrable f volume) :
    Integrable (fun k => (kHatZSq k - 1 / 3) * f k) volume := by
  have he : kHatZSq = fun k : Vec3 => (k 2) ^ 2 / rSq k := by
    funext k
    unfold kHatZSq
    split
    next h => simp [h]
    next => rfl
  have hm : Measurable (fun k : Vec3 => kHatZSq k - 1 / 3) := by
    rw [he]
    unfold rSq
    fun_prop
  refine hf.mono (hm.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards with k
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (mode_weight_abs k)

private lemma mode_term_eq (g e : ℝ) (f : Vec3 → ℝ) :
    modeTerm g e f = fun k => g * f k + e * ((kHatZSq k - 1 / 3) * f k) := by
  funext k
  unfold modeTerm
  ring

private lemma mode_term_integrable (g e : ℝ) {f : Vec3 → ℝ}
    (hf : Integrable f volume) : Integrable (modeTerm g e f) volume := by
  rw [mode_term_eq]
  exact (hf.const_mul g).add ((mode_weight_integrable hf).const_mul e)

private lemma mode_term_integral (g e : ℝ) {f : Vec3 → ℝ}
    (hf : Integrable f volume) :
    (∫ k : Vec3, modeTerm g e f k) =
      g * (∫ k : Vec3, f k) +
        e * (∫ k : Vec3, (kHatZSq k - 1 / 3) * f k) := by
  rw [mode_term_eq, integral_add (hf.const_mul g)
    ((mode_weight_integrable hf).const_mul e), integral_const_mul, integral_const_mul]

private noncomputable def prolateC (α : ℝ) : ℝ :=
  α / (2 * Real.pi) ^ ((3 : ℝ) / 2)

private lemma prolateC_pos {α : ℝ} (ha : 0 < α) : 0 < prolateC α := by
  unfold prolateC
  positivity

private lemma gaussian_profile (α t : ℝ) (ha : 0 < α) (ht : 0 < t) :
    ∃ x : H1State3D,
      mass x = 1 ∧
      (∀ r, (x.psi r).im = 0) ∧
      gradFullNormSq x = (1 + α ^ 2 / 2) * t ^ 2 ∧
      rhoL2Sq x = prolateC α * t ^ 3 ∧
      ∀ g e : ℝ,
        (∫ k : Vec3, modeTerm g e (fun k => ‖rhoHat x k‖ ^ 2) k) /
            (2 * Real.pi) ^ 3 =
          (g - fDip α / 3 * e) * rhoL2Sq x := by
  let P : PhysicalParams :=
    ⟨1, 1, 0, 1, 0, by norm_num, by norm_num, by norm_num, le_rfl⟩
  let s := t⁻¹
  let z := s / α
  have hs : 0 < s := inv_pos.mpr ht
  have hz : 0 < z := div_pos hs ha
  have h1 : (0 : ℝ) < 1 := by norm_num
  obtain ⟨ψ, hψ, hg⟩ := gaussTrial_exists_sigmaState h1 hs hz
  obtain ⟨hm, hp, hv, _, _, hr, _, hd⟩ :=
    gaussTrial_energy_evals P TrapParams.free rfl h1 hs hz
  let x := ψ.toH1State3D
  have hratio : s / z = α := by
    unfold z
    field_simp
  have hmass : mass x = 1 := by
    change massFun ψ.psi = 1
    rw [hψ, hm]
  have hreal (r : Vec3) : (x.psi r).im = 0 := by
    change (ψ.psi r).im = 0
    rw [hψ]
    rfl
  have hgrad : gradFullNormSq x = (1 + α ^ 2 / 2) * t ^ 2 := by
    change gradNormSqFun ψ.grad 0 + gradNormSqFun ψ.grad 1 +
      gradNormSqFun ψ.grad 2 = _
    rw [hg]
    dsimp only [kineticPerpFun, kineticZFun, kineticJFun, P] at hp hv
    have hsum :
        gradNormSqFun (gaussTrialGrad 1 s z) 0 +
        gradNormSqFun (gaussTrialGrad 1 s z) 1 +
        gradNormSqFun (gaussTrialGrad 1 s z) 2 =
          1 / s ^ 2 + 1 / (2 * z ^ 2) := by
      simp only [div_eq_mul_inv] at hp hv ⊢
      linear_combination 2 * hp + 2 * hv
    rw [hsum]
    unfold z s
    field_simp
    <;> ring
  have hrho : rhoL2Sq x = prolateC α * t ^ 3 := by
    change rhoL2SqFun ψ.psi = _
    rw [hψ, hr]
    unfold prolateC z s
    field_simp
    <;> ring
  have hdip : (∫ k : Vec3, (kHatZSq k - 1 / 3) * ‖rhoHat x k‖ ^ 2) /
      (2 * Real.pi) ^ 3 = -(fDip α / 3) * rhoL2Sq x := by
    change (∫ k : Vec3, (kHatZSq k - 1 / 3) * ‖rhoHatFun ψ.psi k‖ ^ 2) /
      (2 * Real.pi) ^ 3 = -(fDip α / 3) * rhoL2SqFun ψ.psi
    rw [hψ]
    dsimp only [dipolarEnergyFun, P] at hd
    rw [hratio] at hd
    linarith only [hd]
  refine ⟨x, hmass, hreal, hgrad, hrho, ?_⟩
  intro g e
  obtain ⟨hi, he⟩ := plancherel3_rho x
  rw [mode_term_integral g e hi, add_div, mul_div_assoc, mul_div_assoc,
    he, hdip]
  ring

private lemma grad_component_integrable (x : H1State3D) (j : Fin 3) :
    Integrable (fun r : Vec3 => ‖x.grad r j‖ ^ 2) volume := by
  simp only [sq]
  exact (x.memLp_grad j).norm.integrable_mul (x.memLp_grad j).norm

private lemma quadrature_gradient (x y : H1State3D)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    gradFullNormSq (h1Add (h1Scale (Real.sqrt a : ℂ) x)
      (h1Scale (Complex.I * (Real.sqrt b : ℂ)) y)) ≤
      2 * a * gradFullNormSq x + 2 * b * gradFullNormSq y := by
  let z := h1Add (h1Scale (Real.sqrt a : ℂ) x)
    (h1Scale (Complex.I * (Real.sqrt b : ℂ)) y)
  have hj (j : Fin 3) : gradNormSq z j ≤
      2 * a * gradNormSq x j + 2 * b * gradNormSq y j := by
    have hix := (grad_component_integrable x j).const_mul (2 * a)
    have hiy := (grad_component_integrable y j).const_mul (2 * b)
    change (∫ r : Vec3, ‖z.grad r j‖ ^ 2) ≤
      2 * a * (∫ r : Vec3, ‖x.grad r j‖ ^ 2) +
      2 * b * (∫ r : Vec3, ‖y.grad r j‖ ^ 2)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hix hiy]
    apply integral_mono (grad_component_integrable z j) (hix.add hiy)
    intro r
    let u := (Real.sqrt a : ℂ) * x.grad r j
    let v := Complex.I * (Real.sqrt b : ℂ) * y.grad r j
    have hu : ‖u‖ ^ 2 = a * ‖x.grad r j‖ ^ 2 := by
      unfold u
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg
        (Real.sqrt_nonneg a), Real.sq_sqrt ha]
    have hv : ‖v‖ ^ 2 = b * ‖y.grad r j‖ ^ 2 := by
      unfold v
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, mul_pow,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg b), Real.sq_sqrt hb]
    change ‖u + v‖ ^ 2 ≤ 2 * a * ‖x.grad r j‖ ^ 2 + 2 * b * ‖y.grad r j‖ ^ 2
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
    nlinarith only [h, hu, hv, sq_nonneg (‖u‖ - ‖v‖)]
  change gradFullNormSq z ≤ _
  unfold gradFullNormSq
  linarith only [hj 0, hj 1, hj 2]

private lemma quadrature_state (x y : H1State3D)
    (hx : ∀ r, (x.psi r).im = 0) (hy : ∀ r, (y.psi r).im = 0)
    (mx : mass x = 1) (my : mass y = 1)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ z : H1State3D, mass z = a + b ∧
      (∀ k, rhoHat z k = (a : ℂ) * rhoHat x k + (b : ℂ) * rhoHat y k) ∧
      gradFullNormSq z ≤ 2 * a * gradFullNormSq x + 2 * b * gradFullNormSq y := by
  let z := h1Add (h1Scale (Real.sqrt a : ℂ) x)
    (h1Scale (Complex.I * (Real.sqrt b : ℂ)) y)
  have hr : ∀ r, rho z r = a * rho x r + b * rho y r :=
    real_quadrature_density x y hx hy a b ha hb
  refine ⟨z, ?_, rhoHat_linear x y z a b hr, quadrature_gradient x y a b ha hb⟩
  change (∫ r : Vec3, rho z r) = _
  simp_rw [hr]
  rw [integral_add ((rho_integrable x).const_mul a)
      ((rho_integrable y).const_mul b), integral_const_mul, integral_const_mul]
  change a * mass x + b * mass y = _
  rw [mx, my]
  ring

private noncomputable def barePair (B : BinaryParams) (a b p q : ℝ) : ℝ :=
  B.g11 * a * p + B.g12 * (a * q + b * p) + B.g22 * b * q

private noncomputable def dipPair (B : BinaryParams) (a b p q : ℝ) : ℝ :=
  (B.d1 * a + B.d2 * b) * (B.d1 * p + B.d2 * q)

private lemma complex_pair_expand (a b p q : ℝ) (z w : ℂ) :
    (((a : ℂ) * z + (p : ℂ) * w) *
      star ((b : ℂ) * z + (q : ℂ) * w)).re =
      a * b * ‖z‖ ^ 2 + (a * q + b * p) * (z * star w).re + p * q * ‖w‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma complex_norm_expand (a p : ℝ) (z w : ℂ) :
    ‖(a : ℂ) * z + (p : ℂ) * w‖ ^ 2 =
      a ^ 2 * ‖z‖ ^ 2 + 2 * a * p * (z * star w).re + p ^ 2 * ‖w‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

set_option maxHeartbeats 800000 in
private lemma binary_mode_expand (B : BinaryParams) (a b p q : ℝ)
    (k : Vec3) (z w : ℂ) :
    binaryFourierForm B (kHatZSq k)
      ((a : ℂ) * z + (p : ℂ) * w) ((b : ℂ) * z + (q : ℂ) * w) =
      (barePair B a b a b + (kHatZSq k - 1 / 3) * dipPair B a b a b) * ‖z‖ ^ 2 +
      2 * ((barePair B a b p q + (kHatZSq k - 1 / 3) * dipPair B a b p q) *
        (z * star w).re) +
      (barePair B p q p q + (kHatZSq k - 1 / 3) * dipPair B p q p q) * ‖w‖ ^ 2 := by
  unfold binaryFourierForm
  rw [complex_norm_expand, complex_norm_expand, complex_pair_expand]
  unfold barePair dipPair
  ring

private lemma mode_cross_bound (g e δ : ℝ) (hd : 0 < δ)
    (k : Vec3) (z w : ℂ) :
    2 * ((g + (kHatZSq k - 1 / 3) * e) * (z * star w).re) ≤
      δ * ‖z‖ ^ 2 + ((|g| + |e|) ^ 2 / δ) * ‖w‖ ^ 2 := by
  let C := |g| + |e|
  have hc : 0 ≤ C := by unfold C; positivity
  have hcoeff : |g + (kHatZSq k - 1 / 3) * e| ≤ C := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) (mode_weight_abs k))
  have hre : |(z * star w).re| ≤ ‖z‖ * ‖w‖ := by
    simpa only [norm_mul, norm_star] using Complex.abs_re_le_norm (z * star w)
  have hprod : (g + (kHatZSq k - 1 / 3) * e) * (z * star w).re ≤
      C * (‖z‖ * ‖w‖) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul hcoeff hre (abs_nonneg _) hc
  refine (mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  change 2 * (C * (‖z‖ * ‖w‖)) ≤ δ * ‖z‖ ^ 2 + C ^ 2 / δ * ‖w‖ ^ 2
  field_simp
  <;> nlinarith only [sq_nonneg (δ * ‖z‖ - C * ‖w‖)]

private lemma binary_profile_upper (B : BinaryParams)
    (x y u v : H1State3D) (a b p q δ : ℝ) (hd : 0 < δ)
    (hu : ∀ k, rhoHat u k = (a : ℂ) * rhoHat x k + (p : ℂ) * rhoHat y k)
    (hv : ∀ k, rhoHat v k = (b : ℂ) * rhoHat x k + (q : ℂ) * rhoHat y k) :
    binaryDipolarInt B u v ≤
      (1 / 2) * (
        (∫ k : Vec3, modeTerm (barePair B a b a b + δ) (dipPair B a b a b)
          (fun k => ‖rhoHat x k‖ ^ 2) k) / (2 * Real.pi) ^ 3 +
        (∫ k : Vec3, modeTerm
          (barePair B p q p q + (|barePair B a b p q| + |dipPair B a b p q|) ^ 2 / δ)
          (dipPair B p q p q) (fun k => ‖rhoHat y k‖ ^ 2) k) / (2 * Real.pi) ^ 3) := by
  let X := fun k => ‖rhoHat x k‖ ^ 2
  let Y := fun k => ‖rhoHat y k‖ ^ 2
  let Z := fun k => (rhoHat x k * star (rhoHat y k)).re
  let g := barePair B a b p q
  let e := dipPair B a b p q
  let A := barePair B a b a b
  let D := dipPair B a b a b
  let P := barePair B p q p q
  let R := dipPair B p q p q
  let C := (|g| + |e|) ^ 2 / δ
  let F := fun k => binaryFourierForm B (kHatZSq k) (rhoHat u k) (rhoHat v k)
  have ix : Integrable X volume := (plancherel3_rho x).1
  have iy : Integrable Y volume := (plancherel3_rho y).1
  have iz : Integrable Z volume := (mixed_plancherel_nonneg x y).1
  have he : F = fun k =>
      modeTerm A D X k + 2 * modeTerm g e Z k + modeTerm P R Y k := by
    funext k
    unfold F
    rw [hu, hv]
    exact binary_mode_expand B a b p q k (rhoHat x k) (rhoHat y k)
  have iF : Integrable F volume := by
    rw [he]
    exact ((mode_term_integrable A D ix).add
      ((mode_term_integrable g e iz).const_mul 2)).add (mode_term_integrable P R iy)
  have i1 := mode_term_integrable (A + δ) D ix
  have i2 := mode_term_integrable (P + C) R iy
  have hle : (∫ k : Vec3, F k) ≤
      (∫ k : Vec3, modeTerm (A + δ) D X k) +
      (∫ k : Vec3, modeTerm (P + C) R Y k) := by
    rw [← integral_add i1 i2]
    apply integral_mono iF (i1.add i2)
    intro k
    rw [he]
    change modeTerm A D X k + 2 * modeTerm g e Z k + modeTerm P R Y k ≤
      modeTerm (A + δ) D X k + modeTerm (P + C) R Y k
    unfold modeTerm X Y Z C
    linarith only [mode_cross_bound g e δ hd k (rhoHat x k) (rhoHat y k)]
  change (1 / 2 : ℝ) * ((∫ k : Vec3, F k) / (2 * Real.pi) ^ 3) ≤ _
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← add_div]
  exact div_le_div_of_nonneg_right hle (by positivity)

private lemma shrink_collapse_direction (B : BinaryParams)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq : gTilde11 B * a ^ 2 + 2 * gTilde12 B * a * b + gTilde22 B * b ^ 2 < 0)
    (N1 N2 : ℝ) (h1 : 0 < N1) (h2 : 0 < N2) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u ≤ N1 ∧ v ≤ N2 ∧
      barePair B u v u v - dipPair B u v u v / 3 < 0 := by
  let ε := min (N1 / (a + 1)) (N2 / (b + 1))
  have he : 0 < ε := by unfold ε; positivity
  have he1 : ε * (a + 1) ≤ N1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have he2 : ε * (b + 1) ≤ N2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨ε * a, ε * b, by positivity, by positivity, by linarith, by linarith, ?_⟩
  have h := mul_neg_of_pos_of_neg (sq_pos_of_pos he) hq
  unfold barePair dipPair
  unfold gTilde11 gTilde12 gTilde22 at h
  linarith only [h]

private lemma prolate_binary_trial (B : BinaryParams)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq : gTilde11 B * a ^ 2 + 2 * gTilde12 B * a * b + gTilde22 B * b ^ 2 < 0)
    (N1 N2 : ℝ) (h1 : 0 < N1) (h2 : 0 < N2) (M : ℝ) :
    ∃ x y : H1State3D, mass x = N1 ∧ mass y = N2 ∧ binaryDipolarMF B x y < M := by
  obtain ⟨u, v, hu, hv, hu1, hv2, hneg⟩ :=
    shrink_collapse_direction B a b ha hb hq N1 N2 h1 h2
  let p := N1 - u
  let q := N2 - v
  have hp : 0 ≤ p := sub_nonneg.mpr hu1
  have hq' : 0 ≤ q := sub_nonneg.mpr hv2
  let g := barePair B u v u v
  let e := dipPair B u v u v
  have he : 0 ≤ e := by
    unfold e dipPair
    exact mul_self_nonneg _
  obtain ⟨α, hα, hαneg⟩ := negative_prolate_shape g e he hneg
  let δ := -(g - fDip α / 3 * e) / 2
  have hd : 0 < δ := div_pos (neg_pos.mpr hαneg) (by norm_num)
  have hneg' : g + δ - fDip α / 3 * e < 0 := by
    unfold δ
    linarith
  let G := 1 + α ^ 2 / 2
  let K1 := B.hbar ^ 2 / (2 * B.m1)
  let K2 := B.hbar ^ 2 / (2 * B.m2)
  let H := barePair B p q p q +
    (|barePair B u v p q| + |dipPair B u v p q|) ^ 2 / δ
  let J := dipPair B p q p q
  let T := (K1 * (2 * u) + K2 * (2 * v)) * G
  let E := (1 / 2 : ℝ) * (g + δ - fDip α / 3 * e) * prolateC α
  have hE : E < 0 := mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by norm_num) hneg') (prolateC_pos hα)
  obtain ⟨y, my, ry, gy, ly, sy⟩ := gaussian_profile α 1 hα (by norm_num)
  let C := (K1 * (2 * p) + K2 * (2 * q)) * gradFullNormSq y +
    (1 / 2 : ℝ) * ((H - fDip α / 3 * J) * rhoL2Sq y)
  obtain ⟨t, ht, htM⟩ := cubic_below T E C M hE
  obtain ⟨x, mx, rx, gx, lx, sx⟩ := gaussian_profile α t hα ht
  obtain ⟨w, mw, fw, gw⟩ := quadrature_state x y rx ry mx my u p hu hp
  obtain ⟨z, mz, fz, gz⟩ := quadrature_state x y rx ry mx my v q hv hq'
  refine ⟨w, z, ?_, ?_, ?_⟩
  · rw [mw]
    unfold p
    ring
  · rw [mz]
    unfold q
    ring
  have hm1 := B.hm1
  have hm2 := B.hm2
  have hk1 : 0 ≤ K1 := by unfold K1; positivity
  have hk2 : 0 ≤ K2 := by unfold K2; positivity
  have hkin : binaryKinetic B w z ≤
      T * t ^ 2 + (K1 * (2 * p) + K2 * (2 * q)) * gradFullNormSq y := by
    change K1 * gradFullNormSq w + K2 * gradFullNormSq z ≤ _
    refine (add_le_add (mul_le_mul_of_nonneg_left gw hk1)
      (mul_le_mul_of_nonneg_left gz hk2)).trans_eq ?_
    rw [gx]
    unfold T G
    ring
  have hint := binary_profile_upper B x y w z u v p q δ hd fw fz
  rw [sx, sy, lx] at hint
  change binaryDipolarInt B w z ≤
    (1 / 2) * ((g + δ - fDip α / 3 * e) * (prolateC α * t ^ 3) +
      (H - fDip α / 3 * J) * rhoL2Sq y) at hint
  change binaryKinetic B w z + binaryDipolarInt B w z < M
  apply lt_of_le_of_lt (add_le_add hkin hint)
  unfold E C at htM
  linarith only [htM]

private lemma prolate_single_trial (h m g d N : ℝ)
    (hh : 0 < h) (hm : 0 < m) (hN : 0 < N)
    (hg : g - (1 / 3) * d ^ 2 < 0) (M : ℝ) :
    ∃ x : H1State3D, mass x = N ∧
      (h ^ 2 / (2 * m)) * gradFullNormSq x +
        (1 / 2) * ((∫ k : Vec3, (g + (kHatZSq k - 1 / 3) * d ^ 2) *
          ‖rhoHat x k‖ ^ 2) / (2 * Real.pi) ^ 3) < M := by
  have hg' : g - d ^ 2 / 3 < 0 := by linarith
  obtain ⟨α, ha, hneg⟩ := negative_prolate_shape g (d ^ 2) (sq_nonneg _) hg'
  let T := h ^ 2 / (2 * m) * (2 * N * (1 + α ^ 2 / 2))
  let E := (1 / 2 : ℝ) * N ^ 2 * (g - fDip α / 3 * d ^ 2) * prolateC α
  have he : E < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hneg)
      (prolateC_pos ha)
  obtain ⟨t, ht, hM⟩ := cubic_below T E 0 M he
  obtain ⟨x, mx, rx, gx, lx, sx⟩ := gaussian_profile α t ha ht
  obtain ⟨z, mz, fz, gz⟩ :=
    quadrature_state x x rx rx mx mx N 0 hN.le le_rfl
  refine ⟨z, by simpa using mz, ?_⟩
  have hk : h ^ 2 / (2 * m) * gradFullNormSq z ≤ T * t ^ 2 := by
    refine (mul_le_mul_of_nonneg_left gz (by positivity :
      0 ≤ h ^ 2 / (2 * m))).trans_eq ?_
    rw [gx]
    unfold T
    ring
  have hh' (k : Vec3) : ‖rhoHat z k‖ ^ 2 = N ^ 2 * ‖rhoHat x k‖ ^ 2 := by
    rw [fz]
    simp only [Complex.ofReal_zero, zero_mul, add_zero, norm_mul, mul_pow,
      Complex.norm_real, Real.norm_of_nonneg hN.le]
  have heq : (fun k : Vec3 =>
      (g + (kHatZSq k - 1 / 3) * d ^ 2) * ‖rhoHat z k‖ ^ 2) =
      fun k => N ^ 2 * modeTerm g (d ^ 2) (fun k => ‖rhoHat x k‖ ^ 2) k := by
    funext k
    rw [hh']
    unfold modeTerm
    ring
  rw [heq, integral_const_mul, mul_div_assoc, sx, lx]
  unfold E at hM
  linarith only [hk, hM]

private lemma single_collapse_iff (h m g d N : ℝ)
    (hh : 0 < h) (hm : 0 < m) (hN : 0 < N) :
    (∀ M : ℝ, ∃ x : H1State3D, mass x = N ∧
      (h ^ 2 / (2 * m)) * gradFullNormSq x +
        (1 / 2) * ((∫ k : Vec3, (g + (kHatZSq k - 1 / 3) * d ^ 2) *
          ‖rhoHat x k‖ ^ 2) / (2 * Real.pi) ^ 3) < M) ↔
      g - (1 / 3) * d ^ 2 < 0 := by
  constructor
  · intro hu
    obtain ⟨x, _, he⟩ := hu 0
    by_contra! hg
    have hi : 0 ≤ ∫ k : Vec3, (g + (kHatZSq k - 1 / 3) * d ^ 2) *
        ‖rhoHat x k‖ ^ 2 := by
      apply integral_nonneg
      intro k
      apply mul_nonneg _ (sq_nonneg _)
      nlinarith only [hg, mul_nonneg (kHatZSq_nonneg k) (sq_nonneg d)]
    have ht := gradFullNormSq_nonneg x
    exact he.not_ge (by positivity)
  · exact fun hg M => prolate_single_trial h m g d N hh hm hN hg M

private lemma cubic_scaling_no_min (f : ℝ → ℝ) (T E : ℝ) (ht : 0 < T)
    (hf : ∀ t : ℝ, 0 < t → f t = t ^ 2 * T + t ^ 3 * E) :
    ¬ IsLocalMin f 1 := by
  intro hmin
  have hev : ∀ᶠ t in 𝓝 (1 : ℝ), f 1 ≤ f t := hmin
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let δ := min (ε / 2) (1 / 2)
  have hd : 0 < δ := by unfold δ; positivity
  have hdε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  have hd1 : δ ≤ 1 / 2 := min_le_right _ _
  have haux : ∀ t : ℝ, 0 < t → t ≠ 1 → dist t 1 < ε →
      (2 * T + 3 * E) * (t ^ 3 - 1) ≤ 0 → False := by
    intro t ht' hne hdist hsign
    have h := hball hdist
    rw [hf _ (by norm_num), hf _ ht'] at h
    have hp : 0 < T * (t - 1) ^ 2 * (2 * t + 1) :=
      mul_pos (mul_pos ht (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) (by positivity)
    nlinarith only [h, hp, hsign]
  rcases le_total (2 * T + 3 * E) 0 with hs | hs
  · apply haux (1 + δ) (by linarith) (by linarith)
    · rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hd]
      exact hdε
    · apply mul_nonpos_of_nonpos_of_nonneg hs
      exact sub_nonneg.mpr (one_le_pow₀ (by linarith))
  · apply haux (1 - δ) (by linarith) (by linarith)
    · rw [Real.dist_eq, sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos hd]
      exact hdε
    · apply mul_nonpos_of_nonneg_of_nonpos hs
      exact sub_nonpos.mpr (pow_le_one₀ (by linarith) (by linarith))

theorem theorem_5_c_dipolar_trichotomy_proof (B : BinaryParams) :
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
      ¬ IsLocalMin (binaryDipolarIsoMF B ψ1 ψ2) 1) := by
  refine ⟨binary_free_psd B, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ha hc hb
    have hdet : gTilde12 B ^ 2 ≤ gTilde11 B * gTilde22 B := by
      have hs := Real.sq_sqrt (mul_pos ha hc).le
      have hsq := pow_le_pow_left₀ (abs_nonneg (gTilde12 B)) hb.le 2
      rw [sq_abs, hs] at hsq
      exact hsq
    refine ⟨binary_free_psd B ha.le hc.le hdet, ?_⟩
    intro L c ρ σ _ _ x y hx hy
    exact binary_torus_psd B ha.le hc.le hdet c ρ σ x y hx hy
  · intro ha hc hb
    exact ⟨binary_free_copositive B ha hc ((Real.sqrt_nonneg _).trans hb.le),
      binary_torus_immiscible B ha hc hb⟩
  · intro h N1 N2 h1 h2 M
    obtain ⟨a, b, ha, hb, hq⟩ := collapse_direction B h
    exact prolate_binary_trial B a b ha hb hq N1 N2 h1 h2 M
  · intro N hN
    exact single_collapse_iff B.hbar B.m1 B.g11 B.d1 N B.hhbar B.hm1 hN
  · intro N hN
    exact single_collapse_iff B.hbar B.m2 B.g22 B.d2 N B.hhbar B.hm2 hN
  · intro x y hm
    exact cubic_scaling_no_min _ (binaryKinetic B x y) (binaryDipolarInt B x y)
      (binary_kinetic_pos B x y hm)
      (fun _ ht => binaryDipolarIsoMF_explicit B x y ht)

end DipolarFluid
