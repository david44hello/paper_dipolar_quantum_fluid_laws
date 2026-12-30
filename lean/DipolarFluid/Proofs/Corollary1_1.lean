-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DipolarFluid.Proofs.Theorem1
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FunProp

open scoped Classical
open Filter Topology Asymptotics MeasureTheory

@[expose] public section

namespace DipolarFluid

/-! ## Proof of Corollary 1.1 (Two-Sided Critical-Mass Corridors) -/

set_option maxHeartbeats 2000000

private noncomputable def gaussianConstant : ℝ :=
  (2 : ℝ) ^ ((25 : ℝ) / 4) * Real.pi ^ ((3 : ℝ) / 2) /
    (3 : ℝ) ^ ((3 : ℝ) / 2)

private noncomputable def massUnit (P : PhysicalParams) : ℝ :=
  P.gammaQF * (P.hbar ^ 2 / P.mass) ^ ((3 : ℝ) / 2) /
    P.g ^ ((5 : ℝ) / 2)

private noncomputable def gaussianShape (a d : ℝ) : ℝ :=
  (1 + a ^ 2 / 2) ^ ((3 : ℝ) / 2) / (a * d ^ ((5 : ℝ) / 2))

private noncomputable def gaussianThreshold (P : PhysicalParams) (a : ℝ) : ℝ :=
  gaussianConstant * massUnit P * gaussianShape a (epsDD P * fDip a - 1)

private lemma gaussianConstant_pos : 0 < gaussianConstant := by
  unfold gaussianConstant
  positivity

private lemma massUnit_pos (P : PhysicalParams) (hg : 0 < P.g)
    (hγ : 0 < P.gammaQF) : 0 < massUnit P := by
  have hh := P.hhbar
  have hm := P.hmass
  unfold massUnit
  positivity

private lemma gaussianShape_pos {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    0 < gaussianShape a d := by
  unfold gaussianShape
  positivity

private lemma gaussianThreshold_pos (P : PhysicalParams) (hg : 0 < P.g)
    (hγ : 0 < P.gammaQF) {a : ℝ} (ha : 0 < a)
    (hd : 1 < epsDD P * fDip a) : 0 < gaussianThreshold P a := by
  exact mul_pos (mul_pos gaussianConstant_pos (massUnit_pos P hg hγ))
    (gaussianShape_pos ha (sub_pos.mpr hd))

private lemma rpow_three_halves_sq {x : ℝ} (hx : 0 < x) :
    (x ^ ((3 : ℝ) / 2)) ^ 2 = x ^ 3 := by
  rw [pow_two, ← Real.rpow_add hx,
    show (3 : ℝ) / 2 + 3 / 2 = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

private lemma rpow_five_halves_sq {x : ℝ} (hx : 0 < x) :
    (x ^ ((5 : ℝ) / 2)) ^ 2 = x ^ 5 := by
  rw [pow_two, ← Real.rpow_add hx,
    show (5 : ℝ) / 2 + 5 / 2 = ((5 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

private lemma rpow_three_halves_eq {x : ℝ} (hx : 0 < x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rw [Real.sqrt_eq_rpow,
    show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num,
    Real.rpow_add hx, Real.rpow_one]

private lemma rpow_five_halves_mul_sqrt {x : ℝ} (hx : 0 < x) :
    x ^ ((5 : ℝ) / 2) * Real.sqrt x = x ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx,
    show (5 : ℝ) / 2 + 1 / 2 = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

private lemma rpow_pow_nat {x : ℝ} (hx : 0 ≤ x) (y : ℝ) (n : ℕ) :
    (x ^ y) ^ n = x ^ (y * (n : ℝ)) := by
  rw [← Real.rpow_mul_natCast hx]

private lemma gaussianConstant_sq :
    gaussianConstant ^ 2 =
      (3125 / 108 : ℝ) * 4 *
        (((2 : ℝ) / 5) ^ ((5 : ℝ) / 2) * Real.pi ^ (-(9 : ℝ) / 4)) ^ 2 *
          ((2 * Real.pi) ^ ((3 : ℝ) / 2)) ^ 5 := by
  have hp := Real.pi_pos
  have h₂ : (0 : ℝ) < 2 := by norm_num
  have h₃ : (0 : ℝ) < 3 := by norm_num
  have hpow :
      (2 : ℝ) ^ ((25 : ℝ) / 2) =
        2 ^ 5 * (2 : ℝ) ^ ((15 : ℝ) / 2) := by
    rw [show (25 : ℝ) / 2 = ((5 : ℕ) : ℝ) + 15 / 2 by norm_num,
      Real.rpow_add h₂, Real.rpow_natCast]
  have hπ :
      Real.pi ^ (-(9 : ℝ) / 2) * Real.pi ^ ((15 : ℝ) / 2) =
        Real.pi ^ 3 := by
    rw [← Real.rpow_add hp,
      show -(9 : ℝ) / 2 + 15 / 2 = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  unfold gaussianConstant
  rw [div_pow, mul_pow, rpow_three_halves_sq hp, rpow_three_halves_sq h₃,
    rpow_pow_nat h₂.le, mul_pow, rpow_five_halves_sq (by norm_num : (0 : ℝ) < 2 / 5),
    rpow_pow_nat hp.le, Real.mul_rpow h₂.le hp.le, mul_pow,
    rpow_pow_nat h₂.le, rpow_pow_nat hp.le]
  norm_num only [Nat.cast_ofNat] at *
  rw [hpow, ← hπ]
  ring

private lemma gaussian_coefficient_inequality
    (P : PhysicalParams) (hg : 0 < P.g) (hγ : 0 < P.gammaQF)
    {a N : ℝ} (ha : 0 < a) (hd : 1 < epsDD P * fDip a)
    (hN : gaussianThreshold P a < N) :
    let T := (P.hbar ^ 2 / P.mass) * N * (1 + a ^ 2 / 2) / 2
    let I := P.g * a * (epsDD P * fDip a - 1) /
      (2 * (2 * Real.pi) ^ ((3 : ℝ) / 2)) * N ^ 2
    let L := P.gammaQF *
      (((2 : ℝ) / 5) ^ ((5 : ℝ) / 2) * Real.pi ^ (-(9 : ℝ) / 4)) *
      N ^ ((5 : ℝ) / 2) * a ^ ((3 : ℝ) / 2)
    (3125 / 108 : ℝ) * T ^ 3 * L ^ 2 < I ^ 5 := by
  have hG := gaussianThreshold_pos P hg hγ ha hd
  have hn := hG.trans hN
  have hh := P.hhbar
  have hm := P.hmass
  have hw : 0 < P.hbar ^ 2 / P.mass := by positivity
  have hd' := sub_pos.mpr hd
  have hu : 0 < 1 + a ^ 2 / 2 := by positivity
  let J := P.g * a * (epsDD P * fDip a - 1) /
    (2 * (2 * Real.pi) ^ ((3 : ℝ) / 2))
  have hJ : 0 < J := by
    unfold J
    positivity
  have hsq : gaussianThreshold P a ^ 2 < N ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hN) (add_pos hn hG)]
  dsimp only
  calc
    _ = gaussianThreshold P a ^ 2 * J ^ 5 * N ^ 8 := by
      unfold gaussianThreshold gaussianShape massUnit J
      simp only [mul_pow, div_pow, rpow_three_halves_sq hw,
        rpow_three_halves_sq hu, rpow_three_halves_sq ha,
        rpow_five_halves_sq hg, rpow_five_halves_sq hd',
        rpow_five_halves_sq hn, rpow_five_halves_sq (by norm_num : (0 : ℝ) < 2 / 5)]
      rw [gaussianConstant_sq]
      simp only [mul_pow, rpow_five_halves_sq (by norm_num : (0 : ℝ) < 2 / 5)]
      field_simp
      <;> ring
    _ < N ^ 2 * J ^ 5 * N ^ 8 :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hsq (by positivity))
        (by positivity)
    _ = _ := by
      unfold J
      ring

private lemma choose_gaussian_width {T I L : ℝ}
    (hT : 0 < T) (hI : 0 < I) (hL : 0 < L)
    (h : (3125 / 108 : ℝ) * T ^ 3 * L ^ 2 < I ^ 5) :
    ∃ σ : ℝ, 0 < σ ∧ T * σ - I + L / σ ^ ((3 : ℝ) / 2) < 0 := by
  let σ := 3 * I / (5 * T)
  have hσ : 0 < σ := by unfold σ; positivity
  have h₁ : T * σ = 3 * I / 5 := by
    unfold σ
    field_simp
    <;> ring
  have h₂ : L ^ 2 < (2 * I / 5 * σ ^ ((3 : ℝ) / 2)) ^ 2 := by
    rw [mul_pow, rpow_three_halves_sq hσ]
    unfold σ
    field_simp
    <;> nlinarith
  have h₃ : L < 2 * I / 5 * σ ^ ((3 : ℝ) / 2) := by
    by_contra! hn
    have hp : 0 ≤ 2 * I / 5 * σ ^ ((3 : ℝ) / 2) := by positivity
    exact (not_le.mpr h₂) (pow_le_pow_left₀ hp hn 2)
  refine ⟨σ, hσ, ?_⟩
  have h₄ := (div_lt_iff₀ (by positivity : 0 < σ ^ ((3 : ℝ) / 2))).mpr h₃
  linarith

private lemma gaussian_scaled_energy (P : PhysicalParams) (hg : 0 < P.g)
    {N a σ : ℝ} (hN : 0 < N) (ha : 0 < a) (hσ : 0 < σ) :
    let T := (P.hbar ^ 2 / P.mass) * N * (1 + a ^ 2 / 2) / 2
    let I := P.g * a * (epsDD P * fDip a - 1) /
      (2 * (2 * Real.pi) ^ ((3 : ℝ) / 2)) * N ^ 2
    let L := P.gammaQF *
      (((2 : ℝ) / 5) ^ ((5 : ℝ) / 2) * Real.pi ^ (-(9 : ℝ) / 4)) *
      N ^ ((5 : ℝ) / 2) * a ^ ((3 : ℝ) / 2)
    ∃ ψ : H1State3D, mass ψ = N ∧
      energyFree P ψ * σ ^ 3 = T * σ - I + L / σ ^ ((3 : ℝ) / 2) := by
  have hz : 0 < σ / a := div_pos hσ ha
  obtain ⟨ψ, hψ, hgrad⟩ := gaussTrial_exists_sigmaState hN hσ hz
  obtain ⟨hmass, hperp, hzkin, htp, htz, hrho, hlhy, hdip⟩ :=
    gaussTrial_energy_evals P TrapParams.free rfl hN hσ hz
  have hratio : σ / (σ / a) = a := by field_simp
  have hpow : σ ^ (-(3 : ℝ)) = (σ ^ 3)⁻¹ := by
    rw [Real.rpow_neg hσ.le,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hpow' : (σ / a) ^ (-(3 : ℝ) / 2) =
      a ^ ((3 : ℝ) / 2) / σ ^ ((3 : ℝ) / 2) := by
    rw [neg_div, Real.rpow_neg hz.le, Real.div_rpow hσ.le ha.le, inv_div]
  dsimp only
  refine ⟨ψ.toH1State3D, ?_, ?_⟩
  · unfold mass
    rw [hψ, hmass]
  · unfold energyFree energy energyFun kineticFun trapEnergyFun
      interactionEnergyFun contactEnergyFun
    rw [hψ, hgrad, hperp, hzkin, htp, htz, hdip, hlhy, hrho,
      hratio, hpow, hpow']
    simp only [TrapParams.free, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_mul, add_zero]
    unfold epsDD
    have hm := P.hmass
    have hp := Real.pi_pos
    field_simp
    <;> ring

private lemma negative_gaussian_trial (P : PhysicalParams) (hg : 0 < P.g)
    (hγ : 0 < P.gammaQF) {a N : ℝ} (ha : 0 < a)
    (hd : 1 < epsDD P * fDip a) (hN : gaussianThreshold P a < N) :
    ∃ ψ : H1State3D, mass ψ = N ∧ energyFree P ψ < 0 := by
  have hn := (gaussianThreshold_pos P hg hγ ha hd).trans hN
  have hh := P.hhbar
  have hm := P.hmass
  have hd' := sub_pos.mpr hd
  have hcoeff := gaussian_coefficient_inequality P hg hγ ha hd hN
  dsimp only at hcoeff
  obtain ⟨σ, hσ, hneg⟩ := choose_gaussian_width (by positivity)
    (by positivity) (by positivity) hcoeff
  obtain ⟨ψ, hmψ, heψ⟩ := gaussian_scaled_energy P hg hn ha hσ
  refine ⟨ψ, hmψ, ?_⟩
  have hs : 0 < σ ^ 3 := by positivity
  apply (mul_lt_mul_iff_left₀ hs).mp
  rw [heψ, zero_mul]
  exact hneg

private lemma dipolar_energy_lower (P : PhysicalParams) (ψ : H1State3D) :
    -(P.Cdd / 6) * rhoL2Sq ψ ≤ dipolarEnergy P ψ := by
  obtain ⟨hint, heq⟩ := plancherel3_rho ψ
  have hC := P.hCdd
  have hr := rhoL2Sq_nonneg ψ
  let F : Vec3 → ℝ := fun k => (kHatZSq k - 1 / 3) * ‖rhoHat ψ k‖ ^ 2
  change -(P.Cdd / 6) * rhoL2Sq ψ ≤
    P.Cdd / 2 * ((∫ k : Vec3, F k) / (2 * Real.pi) ^ 3)
  by_cases hF : Integrable F volume
  · have hmono : (∫ k : Vec3, (-1 / 3 : ℝ) * ‖rhoHat ψ k‖ ^ 2) ≤
        ∫ k : Vec3, F k := by
      apply integral_mono (hint.const_mul _) hF
      intro k
      unfold F
      exact mul_le_mul_of_nonneg_right (by linarith [kHatZSq_nonneg k])
        (sq_nonneg _)
    rw [integral_const_mul] at hmono
    calc
      _ = P.Cdd / 2 *
          (((-1 / 3 : ℝ) * ∫ k : Vec3, ‖rhoHat ψ k‖ ^ 2) /
            (2 * Real.pi) ^ 3) := by
        rw [← heq]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hmono (by positivity)) (by positivity)
  · rw [integral_undef hF, zero_div, mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hr

private lemma free_energy_lower (P : PhysicalParams) (ψ : H1State3D) :
    -(alphaEff P / 2) * rhoL2Sq ψ +
      (2 / 5) * P.gammaQF * lhyIntegralFun ψ.psi ≤ energyFree P ψ := by
  have ht : trapEnergyFun P TrapParams.free ψ.psi = 0 := by
    simp [trapEnergyFun, trapPerpFun, trapZFun, TrapParams.free]
  have hk := kinetic_nonneg P ψ
  have hd := dipolar_energy_lower P ψ
  unfold energyFree energy energyFun interactionEnergyFun contactEnergyFun lhyEnergyFun
  rw [ht]
  unfold kinetic at hk
  unfold dipolarEnergy at hd
  unfold rhoL2Sq at hd
  unfold alphaEff rhoL2Sq
  linarith

private lemma free_energies_bddBelow (P : PhysicalParams)
    (hγ : 0 < P.gammaQF) (hα : 0 < alphaEff P)
    {N : ℝ} (hN : 0 < N) :
    BddBelow {e : ℝ | ∃ ψ : H1State3D, mass ψ = N ∧ e = energyFree P ψ} := by
  let c := 5 * alphaEff P / (4 * P.gammaQF)
  have hc : 0 < c := by unfold c; positivity
  have hc' : (2 / 5 : ℝ) * P.gammaQF * c = alphaEff P / 2 := by
    unfold c
    field_simp
    <;> ring
  refine ⟨-(alphaEff P / 2) * (N * c ^ 2), ?_⟩
  rintro e ⟨ψ, hm, rfl⟩
  apply le_trans _ (free_energy_lower P ψ)
  have hr := rhoL2Sq_nonneg ψ
  have hl := lhyIntegral_nonneg ψ
  rcases le_total (rhoL2Sq ψ) (N * c ^ 2) with hsmall | hlarge
  · have hm' := mul_le_mul_of_nonpos_left hsmall
      (show -(alphaEff P / 2) ≤ 0 by linarith)
    exact hm'.trans (le_add_of_nonneg_right (by positivity))
  · have hh := holder_rho_sq_le ψ
    rw [hm] at hh
    have hsq : (c * rhoL2Sq ψ) ^ 2 ≤ (lhyIntegralFun ψ.psi) ^ 2 := by
      apply (mul_le_mul_iff_right₀ hN).mp
      calc
        _ = N * c ^ 2 * (rhoL2Sq ψ) ^ 2 := by ring
        _ ≤ rhoL2Sq ψ * (rhoL2Sq ψ) ^ 2 :=
          mul_le_mul_of_nonneg_right hlarge (sq_nonneg _)
        _ = (rhoL2Sq ψ) ^ 3 := by ring
        _ ≤ _ := hh
    have hcl : c * rhoL2Sq ψ ≤ lhyIntegralFun ψ.psi := by
      by_contra! hlt
      nlinarith [mul_pos (sub_pos.mpr hlt)
        (add_pos_of_pos_of_nonneg (lt_of_le_of_lt hl hlt) hl)]
    have hmul := mul_le_mul_of_nonneg_left hcl
      (show 0 ≤ (2 / 5 : ℝ) * P.gammaQF by positivity)
    rw [← mul_assoc, hc'] at hmul
    have hnp : -(alphaEff P / 2) * (N * c ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith

private lemma ground_negative_of_trial (P : PhysicalParams)
    (hγ : 0 < P.gammaQF) (hα : 0 < alphaEff P)
    {N : ℝ} (hN : 0 < N) {ψ : H1State3D}
    (hm : mass ψ = N) (he : energyFree P ψ < 0) :
    groundEnergyFree P N < 0 := by
  unfold groundEnergyFree
  exact lt_of_le_of_lt
    (csInf_le (free_energies_bddBelow P hγ hα hN) ⟨ψ, hm, rfl⟩) he

private lemma alphaEff_of_eps (P : PhysicalParams) (hg : 0 < P.g) :
    alphaEff P = P.g * (epsDD P - 1) := by
  unfold alphaEff epsDD
  field_simp
  <;> ring

private lemma gaussian_binding (P : PhysicalParams) (hg : 0 < P.g)
    (hγ : 0 < P.gammaQF) (he : 1 < epsDD P)
    {a N : ℝ} (ha : 0 < a) (hd : 1 < epsDD P * fDip a)
    (hN : gaussianThreshold P a < N) :
    0 < N ∧ groundEnergyFree P N < 0 := by
  have hn := (gaussianThreshold_pos P hg hγ ha hd).trans hN
  have hα : 0 < alphaEff P := by
    rw [alphaEff_of_eps P hg]
    exact mul_pos hg (sub_pos.mpr he)
  obtain ⟨ψ, hm, hneg⟩ := negative_gaussian_trial P hg hγ ha hd hN
  exact ⟨hn, ground_negative_of_trial P hγ hα hn hm hneg⟩

private lemma criticalMass_le_trial (P : PhysicalParams) (hg : 0 < P.g)
    (hγ : 0 < P.gammaQF) (he : 1 < epsDD P)
    {a : ℝ} (ha : 0 < a) (hd : 1 < epsDD P * fDip a) :
    criticalMass P ≤ gaussianThreshold P a := by
  by_contra! hlt
  obtain ⟨N, hN, hNc⟩ := exists_between hlt
  have hb : BddBelow {n : ℝ | 0 < n ∧ groundEnergyFree P n < 0} := by
    refine ⟨0, ?_⟩
    intro n hn
    exact hn.1.le
  have hle : criticalMass P ≤ N :=
    csInf_le hb (gaussian_binding P hg hγ he ha hd hN)
  exact (not_le.mpr hNc) hle

private lemma normalized_trial_bound (P : PhysicalParams) (hg : 0 < P.g)
    (hγ : 0 < P.gammaQF) (he : 1 < epsDD P)
    {a : ℝ} (ha : 0 < a) (hd : 1 < epsDD P * fDip a) :
    criticalMass P / massUnit P ≤
      gaussianConstant * gaussianShape a (epsDD P * fDip a - 1) := by
  apply (div_le_iff₀ (massUnit_pos P hg hγ)).mpr
  apply (criticalMass_le_trial P hg hγ he ha hd).trans
  unfold gaussianThreshold
  exact le_of_eq (by ring)

private lemma fDip_denominator_pos {a u : ℝ}
    (ha : 0 < a) (ha' : a < 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 + (a ^ 2 - 1) * u ^ 2 := by
  have hu' : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
  have ha2 : a ^ 2 < 1 := by nlinarith
  have h := mul_le_mul_of_nonpos_left hu' (sub_nonpos.mpr ha2.le)
  nlinarith [sq_pos_of_pos ha]

private lemma fDip_integrand_integrable {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    IntervalIntegrable
      (fun u : ℝ => a ^ 2 * u ^ 2 / (1 + (a ^ 2 - 1) * u ^ 2))
      volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  apply ContinuousOn.div
  · fun_prop
  · fun_prop
  · intro u hu
    exact (fDip_denominator_pos ha ha' hu).ne'

private lemma fDip_bounds {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    0 < fDip a ∧ fDip a ≤ 1 := by
  let F : ℝ → ℝ := fun u => a ^ 2 * u ^ 2 / (1 + (a ^ 2 - 1) * u ^ 2)
  let G : ℝ → ℝ := fun u => u ^ 2 - (1 - a ^ 2) * (u ^ 2 - u ^ 4)
  let H : ℝ → ℝ := fun u =>
    u ^ 3 / 3 - (1 - a ^ 2) * (u ^ 3 / 3 - u ^ 5 / 5)
  have hF : IntervalIntegrable F volume 0 1 := fDip_integrand_integrable ha ha'
  have hG : IntervalIntegrable G volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold G
    fun_prop
  have hFG : ∀ u ∈ Set.Icc (0 : ℝ) 1, F u ≤ G u := by
    intro u hu
    have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
    unfold F G
    apply (div_le_iff₀ (fDip_denominator_pos ha ha' hu)).mpr
    have hp := mul_nonneg (sq_nonneg ((1 - a ^ 2) * u ^ 2))
      (sub_nonneg.mpr hu2)
    nlinarith
  have hmono := intervalIntegral.integral_mono_on
    (by norm_num : (0 : ℝ) ≤ 1) hF hG hFG
  have hder : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt H (G u) u := by
    intro u _
    have h₃ := ((hasDerivAt_id' u).pow 3).div_const (3 : ℝ)
    have h₅ := ((hasDerivAt_id' u).pow 5).div_const (5 : ℝ)
    unfold H G
    convert h₃.sub ((h₃.sub h₅).const_mul (1 - a ^ 2)) using 1 <;> ring
  have hval : (∫ u in (0 : ℝ)..1, G u) = H 1 - H 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hder hG
  rw [hval] at hmono
  have hnonneg : 0 ≤ ∫ u in (0 : ℝ)..1, F u := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro u hu
    unfold F
    exact div_nonneg (by positivity) (fDip_denominator_pos ha ha' hu).le
  change 0 < 1 - 3 * (∫ u in (0 : ℝ)..1, F u) ∧
    1 - 3 * (∫ u in (0 : ℝ)..1, F u) ≤ 1
  unfold H at hmono
  constructor
  · nlinarith
  · linarith

private lemma fDip_closed {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    let s := Real.sqrt (1 - a ^ 2)
    1 - fDip a = 3 * (a ^ 2 / s ^ 2) *
      (Real.log ((1 + s) / (1 - s)) / (2 * s) - 1) := by
  let s := Real.sqrt (1 - a ^ 2)
  have ha2 : a ^ 2 < 1 := by nlinarith
  have hs : 0 < s := Real.sqrt_pos.2 (sub_pos.mpr ha2)
  have hs2 : s ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (sub_nonneg.mpr ha2.le)
  have hs' : s < 1 := by nlinarith [sq_pos_of_pos ha]
  let F : ℝ → ℝ := fun u => a ^ 2 * u ^ 2 / (1 + (a ^ 2 - 1) * u ^ 2)
  let H : ℝ → ℝ := fun u =>
    (a ^ 2 / s ^ 2) *
      ((Real.log (1 + s * u) - Real.log (1 - s * u)) / (2 * s) - u)
  have hder : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt H (F u) u := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    intro u hu
    have hsu := mul_le_mul_of_nonneg_left hu.2 hs.le
    have hp : 0 < 1 + s * u := by nlinarith [mul_nonneg hs.le hu.1]
    have hm : 0 < 1 - s * u := by linarith
    have hd := fDip_denominator_pos ha ha' hu
    have heq : 1 + (a ^ 2 - 1) * u ^ 2 = (1 + s * u) * (1 - s * u) := by
      nlinarith [congrArg (fun x : ℝ => x * u ^ 2) hs2]
    have h₁ := (((hasDerivAt_id' u).const_mul s).const_add 1).log hp.ne'
    have h₂ := (((hasDerivAt_id' u).const_mul s).const_sub 1).log hm.ne'
    unfold H F
    convert ((((h₁.sub h₂).div_const (2 * s)).sub
      (hasDerivAt_id' u)).const_mul (a ^ 2 / s ^ 2)) using 1
    have hpart :
        (s * 1 / (1 + s * u) - -(s * 1) / (1 - s * u)) / (2 * s) - 1 =
          s ^ 2 * u ^ 2 / ((1 + s * u) * (1 - s * u)) := by
      apply (eq_div_iff (mul_ne_zero hp.ne' hm.ne')).mpr
      rw [sub_mul, div_mul_eq_mul_div, sub_mul, ← mul_assoc,
        div_mul_cancel₀ _ hp.ne', mul_comm (1 + s * u) (1 - s * u),
        ← mul_assoc, div_mul_cancel₀ _ hm.ne']
      apply sub_eq_iff_eq_add.mpr
      apply (div_eq_iff (by positivity : (2 : ℝ) * s ≠ 0)).mpr
      ring
    rw [heq, hpart, ← mul_div_assoc, ← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 2 hs.ne')]
  have hi : (∫ u in (0 : ℝ)..1, F u) = H 1 - H 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (fDip_integrand_integrable ha ha')
  change 1 - (1 - 3 * (∫ u in (0 : ℝ)..1, F u)) =
    3 * (a ^ 2 / s ^ 2) * (Real.log ((1 + s) / (1 - s)) / (2 * s) - 1)
  rw [hi, Real.log_div (by positivity : 1 + s ≠ 0) (by linarith : 1 - s ≠ 0)]
  unfold H
  simp only [mul_one, mul_zero, add_zero, sub_zero, Real.log_one]
  ring

private lemma elementary_ratio_bound {x u v d : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1 / 10)
    (hu : 0 ≤ u) (hu' : u ≤ x) (hv : 0 < v)
    (hd : v * (1 - x) ≤ d) :
    (1 + u) ^ ((3 : ℝ) / 2) / d ^ ((5 : ℝ) / 2) ≤
      (1 + 20 * x) / v ^ ((5 : ℝ) / 2) := by
  have hmx : 0 < 1 - x := by linarith
  have hd' : 0 < d := lt_of_lt_of_le (mul_pos hv hmx) hd
  have hnum : (1 + u) ^ ((3 : ℝ) / 2) ≤ (1 + x) ^ 2 := by
    calc
      _ ≤ (1 + x) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      _ ≤ (1 + x) ^ ((2 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = _ := Real.rpow_natCast _ _
  have hden : v ^ ((5 : ℝ) / 2) * (1 - x) ^ 3 ≤ d ^ ((5 : ℝ) / 2) := by
    calc
      _ = v ^ ((5 : ℝ) / 2) * (1 - x) ^ ((3 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
      _ ≤ v ^ ((5 : ℝ) / 2) * (1 - x) ^ ((5 : ℝ) / 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_ge hmx (by linarith) (by norm_num)
      _ = (v * (1 - x)) ^ ((5 : ℝ) / 2) :=
        (Real.mul_rpow hv.le hmx.le).symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hd (by norm_num)
  have hcube : 1 - 3 * x ≤ (1 - x) ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 3 - x by linarith)]
  have hpoly : (1 + x) ^ 2 ≤ (1 + 20 * x) * (1 - x) ^ 3 := by
    have hm := mul_le_mul_of_nonneg_left hcube
      (show 0 ≤ 1 + 20 * x by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hx' hx]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ (1 + x) ^ 2 * v ^ ((5 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right hnum (by positivity)
    _ ≤ (1 + 20 * x) * (1 - x) ^ 3 * v ^ ((5 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ = (1 + 20 * x) * (v ^ ((5 : ℝ) / 2) * (1 - x) ^ 3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)

private lemma log_inv_tendsto :
    Tendsto (fun δ : ℝ => Real.log (1 / δ)) (𝓝[>] (0 : ℝ)) atTop := by
  simpa only [one_div, Function.comp_def] using
    Real.tendsto_log_atTop.comp
      (tendsto_inv_nhdsGT_zero : Tendsto (fun x : ℝ => x⁻¹) (𝓝[>] 0) atTop)

private lemma log_ratio_small {L : ℝ} (hL : 1600 ≤ L) :
    Real.log L / L ≤ 1 / 20 := by
  have hp : 0 < L := by linarith
  have hs := Real.sqrt_pos.2 hp
  have hs2 := Real.sq_sqrt hp.le
  have hs' : 40 ≤ Real.sqrt L := by nlinarith
  have hlog : Real.log L = 2 * Real.log (Real.sqrt L) := by
    calc
      _ = Real.log ((Real.sqrt L) ^ 2) := by rw [hs2]
      _ = _ := by rw [Real.log_pow] <;> norm_num
  apply (div_le_iff₀ hp).mpr
  rw [hlog]
  nlinarith [Real.log_le_sub_one_of_pos hs,
    mul_nonneg (sub_nonneg.mpr hs') hs.le]

private lemma near_shape_gap {δ L r a : ℝ}
    (hδ : 0 < δ) (hL : 1600 ≤ L) (hlog : L = Real.log (1 / δ))
    (hr : r = Real.log L / L) (hr₁ : δ ≤ r) (hr₂ : r ≤ 1 / 20)
    (ha : 0 < a) (ha₂ : a ^ 2 = δ / (9 * L)) :
    a < 1 ∧ (5 / 6 : ℝ) * δ * (1 - 2 * r) ≤ (1 + δ) * fDip a - 1 := by
  have hLp : 0 < L := by linarith
  have hrp : 0 < r := hδ.trans_le hr₁
  have ha_small : a ^ 2 ≤ δ / 9 := by
    rw [ha₂]
    exact div_le_div_of_nonneg_left hδ.le (by norm_num) (by linarith)
  have ha' : a < 1 := by nlinarith
  let s := Real.sqrt (1 - a ^ 2)
  have hs : 0 < s := Real.sqrt_pos.2 (by nlinarith)
  have hs2 : s ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  have hs' : s < 1 := by nlinarith
  have hsm : 0 < 1 - s := by linarith
  have hsp : 0 < 1 + s := by linarith
  have hslo : 1 - a ^ 2 ≤ s := by nlinarith
  have hsc : 1 - r ≤ s ^ 3 := by
    have hmul := mul_le_mul_of_nonneg_right hslo (sq_nonneg s)
    rw [hs2] at hmul
    nlinarith [sq_nonneg (a ^ 2)]
  have hratio : (1 + s) / (1 - s) ≤ 36 * L * (1 / δ) := by
    have hid : (1 - s) * (1 + s) = a ^ 2 := by nlinarith
    have haux : (1 + s) ^ 2 ≤ 4 := by nlinarith
    calc
      _ = (1 + s) ^ 2 / a ^ 2 := by
        rw [← hid]
        field_simp
        <;> ring
      _ ≤ 4 / a ^ 2 := div_le_div_of_nonneg_right haux (sq_nonneg _)
      _ = _ := by rw [ha₂]; field_simp <;> ring
  have hlog' : Real.log ((1 + s) / (1 - s)) ≤ L + 2 * Real.log L := by
    have hle := Real.log_le_log (div_pos hsp hsm) hratio
    rw [Real.log_mul (by positivity : 36 * L ≠ 0) (by positivity : 1 / δ ≠ 0),
      Real.log_mul (by norm_num : (36 : ℝ) ≠ 0) hLp.ne', ← hlog] at hle
    have hc := Real.log_le_log (by norm_num : (0 : ℝ) < 36)
      (show (36 : ℝ) ≤ L by linarith)
    linarith
  have hf : 1 - fDip a ≤ δ / 6 * ((1 + 2 * r) / s ^ 3) := by
    have hclosed := fDip_closed ha ha'
    change 1 - fDip a =
      3 * (a ^ 2 / s ^ 2) * (Real.log ((1 + s) / (1 - s)) / (2 * s) - 1)
      at hclosed
    rw [hclosed]
    calc
      _ ≤ 3 * (a ^ 2 / s ^ 2) * ((L + 2 * Real.log L) / (2 * s)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (sub_le_self _ (by norm_num : (0 : ℝ) ≤ 1)).trans
          (div_le_div_of_nonneg_right hlog' (by positivity))
      _ = _ := by
        rw [ha₂, hr]
        field_simp
        <;> ring
  have hfrac : (1 + 2 * r) / s ^ 3 ≤ 1 + 4 * r := by
    apply (div_le_iff₀ (by positivity : 0 < s ^ 3)).mpr
    have hmul := mul_le_mul_of_nonneg_left hsc
      (show 0 ≤ 1 + 4 * r by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hr₂ hrp.le]
  have hf' := hf.trans (mul_le_mul_of_nonneg_left hfrac (by positivity))
  have hprod : (1 + δ) * (1 + 4 * r) ≤ 1 + 6 * r := by
    nlinarith [mul_le_mul_of_nonneg_right hr₁ hrp.le,
      mul_le_mul_of_nonneg_left hr₂ hrp.le]
  have hfinal : (1 + δ) * (1 - fDip a) ≤ δ / 6 * (1 + 6 * r) := by
    calc
      _ ≤ (1 + δ) * (δ / 6 * (1 + 4 * r)) :=
        mul_le_mul_of_nonneg_left hf' (by positivity)
      _ = δ / 6 * ((1 + δ) * (1 + 4 * r)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity)
  refine ⟨ha', ?_⟩
  nlinarith [mul_nonneg hδ.le hrp.le]

private lemma near_shape_algebra {δ L r a d : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hr : 0 < r) (hr' : r ≤ 1 / 20)
    (ha : a = Real.sqrt δ / (3 * Real.sqrt L))
    (ha' : a ^ 2 / 2 ≤ 2 * r)
    (hd : (5 / 6 : ℝ) * δ * (1 - 2 * r) ≤ d) :
    gaussianConstant * gaussianShape a d ≤
      ((2 : ℝ) ^ ((25 : ℝ) / 4) * Real.pi ^ ((3 : ℝ) / 2) / Real.sqrt 3) *
        ((6 : ℝ) / 5) ^ ((5 : ℝ) / 2) * (Real.sqrt L / δ ^ 3) *
        (1 + 40 * r) := by
  have hap : 0 < a := by rw [ha]; positivity
  have hc := gaussianConstant_pos
  have hratio := elementary_ratio_bound
    (x := 2 * r) (u := a ^ 2 / 2) (v := 5 / 6 * δ)
    (by positivity) (by linarith) (by positivity) ha' (by positivity) hd
  have heq :
      ((5 / 6 : ℝ) * δ) ^ ((5 : ℝ) / 2) =
        δ ^ 3 / (((6 : ℝ) / 5) ^ ((5 : ℝ) / 2) * Real.sqrt δ) := by
    apply (eq_div_iff (by positivity)).mpr
    rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
      show (5 / 6 : ℝ) * δ * (6 / 5) = δ by ring]
    exact rpow_five_halves_mul_sqrt hδ
  calc
    _ = gaussianConstant / a *
        ((1 + a ^ 2 / 2) ^ ((3 : ℝ) / 2) / d ^ ((5 : ℝ) / 2)) := by
      unfold gaussianShape
      ring
    _ ≤ gaussianConstant / a *
        ((1 + 20 * (2 * r)) / ((5 / 6 : ℝ) * δ) ^ ((5 : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := by
      rw [heq, ha]
      unfold gaussianConstant
      rw [rpow_three_halves_eq (by norm_num : (0 : ℝ) < 3)]
      field_simp
      <;> ring

private lemma near_admissible :
    ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      ∃ a : ℝ, 0 < a ∧ a < 1 ∧ 1 < (1 + δ) * fDip a ∧
        gaussianConstant * gaussianShape a ((1 + δ) * fDip a - 1) ≤
          ((2 : ℝ) ^ ((25 : ℝ) / 4) * Real.pi ^ ((3 : ℝ) / 2) / Real.sqrt 3) *
            ((6 : ℝ) / 5) ^ ((5 : ℝ) / 2) * (Real.sqrt (Real.log (1 / δ)) / δ ^ 3) *
            (1 + 40 * Real.log (Real.log (1 / δ)) / Real.log (1 / δ)) := by
  have hloglog := Real.tendsto_log_atTop.comp log_inv_tendsto
  filter_upwards [self_mem_nhdsWithin, log_inv_tendsto.eventually (eventually_ge_atTop 1600),
    hloglog.eventually (eventually_ge_atTop 1)] with δ hδ hL hlog
  change 0 < δ at hδ
  let L := Real.log (1 / δ)
  let r := Real.log L / L
  let a := Real.sqrt δ / (3 * Real.sqrt L)
  change 1600 ≤ L at hL
  change 1 ≤ Real.log L at hlog
  have hLp : 0 < L := by linarith
  have hrp : 0 < r := div_pos (by linarith) hLp
  have hr₂ : r ≤ 1 / 20 := log_ratio_small hL
  have hr₁ : δ ≤ r := by
    apply (le_div_iff₀ hLp).mpr
    have hle : L ≤ 1 / δ := by
      unfold L
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / δ)]
    have hmul := mul_le_mul_of_nonneg_left hle hδ.le
    rw [mul_one_div, div_self hδ.ne'] at hmul
    exact hmul.trans hlog
  have ha : 0 < a := by unfold a; positivity
  have ha₂ : a ^ 2 = δ / (9 * L) := by
    unfold a
    rw [div_pow, mul_pow, Real.sq_sqrt hδ.le, Real.sq_sqrt hLp.le]
    norm_num
  have has : a ^ 2 / 2 ≤ 2 * r := by
    have hsmall : a ^ 2 ≤ δ := by
      rw [ha₂]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hL hδ.le]
    linarith
  obtain ⟨ha', hgap⟩ := near_shape_gap hδ hL rfl rfl hr₁ hr₂ ha ha₂
  have hd : 1 < (1 + δ) * fDip a := by
    have hp : 0 < (5 / 6 : ℝ) * δ * (1 - 2 * r) :=
      mul_pos (by positivity) (by linarith)
    linarith
  refine ⟨a, ha, ha', hd, ?_⟩
  have hb := near_shape_algebra hδ hLp hrp hr₂ (a := a) rfl has hgap
  simpa only [r, L, mul_div_assoc] using hb

private lemma admissible_exists {ε : ℝ} (he : 1 < ε) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ 1 < ε * fDip a := by
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ < ε - 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by linarith))
  obtain ⟨δ, hδ, a, ha, ha', hd, _⟩ := (hsmall.and near_admissible).exists
  have hf := (fDip_bounds ha ha').1
  exact ⟨a, ha, ha', hd.trans_le
    (mul_le_mul_of_nonneg_right (by linarith) hf.le)⟩

private lemma binding_set_nonempty (P : PhysicalParams) (hg : 0 < P.g)
    (hγ : 0 < P.gammaQF) (he : 1 < epsDD P) :
    {N : ℝ | 0 < N ∧ groundEnergyFree P N < 0}.Nonempty := by
  obtain ⟨a, ha, _, hd⟩ := admissible_exists he
  exact ⟨gaussianThreshold P a + 1,
    gaussian_binding P hg hγ he ha hd (by linarith)⟩

private lemma criticalMass_le_gaussian (P : PhysicalParams) (hg : 0 < P.g)
    (hγ : 0 < P.gammaQF) (he : 1 < epsDD P) :
    criticalMass P ≤ nGaussUB P := by
  obtain ⟨a, ha, ha', hd⟩ := admissible_exists he
  unfold nGaussUB
  apply le_csInf
  · exact ⟨gaussianThreshold P a, a, ha, ha', hd, rfl⟩
  · rintro v ⟨b, hb, _, hbd, rfl⟩
    exact criticalMass_le_trial P hg hγ he hb hbd

private lemma lower_floor_criticalMass
    (P : PhysicalParams) (hg : 0 < P.g) (hγ : 0 < P.gammaQF)
    (he : 1 < epsDD P)
    {Q₂ Q₃ : ℝ} (hQ₂ : 0 < Q₂)
    (hHLS : LiebHLS2D) (hW₂ : Weinstein2D Q₂) (hW₃ : SharpWeinstein3D Q₃) :
    nFloorUnified P Q₂ Q₃ ≤ criticalMass P := by
  have hα : 0 < alphaEff P := by
    rw [alphaEff_of_eps P hg]
    exact mul_pos hg (sub_pos.mpr he)
  have hbr := theorem_1_d_energy_bracket_proof P hα hγ hQ₂ hHLS hW₂ hW₃
  unfold criticalMass
  apply le_csInf (binding_set_nonempty P hg hγ he)
  rintro N ⟨hN, hneg⟩
  by_contra! hlt
  have hz := (hbr.1 N hN).2.2.2.1 hlt.le
  have hle := (hbr.1 N hN).2.1
  rw [hz, mul_zero] at hle
  exact (not_le.mpr hneg) hle

private lemma lower_iso_criticalMass
    (P : PhysicalParams) (hg : 0 < P.g) (hγ : 0 < P.gammaQF)
    (he : 1 < epsDD P)
    {Q₃ : ℝ} (hW₃ : SharpWeinstein3D Q₃) :
    nBindIso P Q₃ ≤ criticalMass P := by
  have hα : 0 < alphaEff P := by
    rw [alphaEff_of_eps P hg]
    exact mul_pos hg (sub_pos.mpr he)
  have hfloor := ((theorem_1_b_weinstein_floors_proof P hγ hW₃).2 hα).2.1
  unfold criticalMass
  apply le_csInf (binding_set_nonempty P hg hγ he)
  rintro N ⟨hN, hneg⟩
  by_contra! hlt
  have hnonneg : 0 ≤ groundEnergyFree P N := by
    unfold groundEnergyFree
    apply le_csInf
    · obtain ⟨ψ, hψ, _⟩ := gaussTrial_exists_sigmaState hN
        (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
      refine ⟨energyFree P ψ.toH1State3D, ψ.toH1State3D, ?_, rfl⟩
      unfold mass
      rw [hψ]
      exact massFun_gaussTrial hN (by norm_num) (by norm_num)
    · rintro e ⟨ψ, hm, rfl⟩
      by_contra! hE
      have hm' : 0 < mass ψ := hm.symm ▸ hN
      have h := hfloor ψ hm' hE.le
      linarith
  exact (not_le.mpr hneg) hnonneg

private lemma normalized_iso_lower
    (P : PhysicalParams) (hg : 0 < P.g) (hγ : 0 < P.gammaQF)
    (he : 1 < epsDD P)
    {Q₃ : ℝ} (hW₃ : SharpWeinstein3D Q₃) :
    (5 * Real.sqrt 5 / 2) * Q₃ * (epsDD P) ^ (-(5 : ℝ) / 2) *
      (1 - 1 / epsDD P) ≤ criticalMass P / massUnit P := by
  have hα : 0 < alphaEff P := by
    rw [alphaEff_of_eps P hg]
    exact mul_pos hg (sub_pos.mpr he)
  have hq := hW₃.hQ3D_pos
  have hε : 0 < epsDD P := by linarith
  have hd := sub_pos.mpr he
  have hh := P.hhbar
  have hm := P.hmass
  have hu := massUnit_pos P hg hγ
  have hid := ((theorem_1_b_weinstein_floors_proof P hγ hW₃).2 hα).1
  have hnorm :
      nBindIso P Q₃ / massUnit P =
        (5 * Real.sqrt 5 / 2) * Q₃ / (epsDD P - 1) ^ ((5 : ℝ) / 2) := by
    rw [hid, alphaEff_of_eps P hg, Real.mul_rpow hg.le hd.le]
    unfold massUnit
    field_simp
    <;> ring
  apply le_trans _ (div_le_div_of_nonneg_right
    (lower_iso_criticalMass P hg hγ he hW₃) hu.le)
  rw [hnorm, neg_div, Real.rpow_neg hε.le]
  have hpow := Real.rpow_le_rpow hd.le
    (show epsDD P - 1 ≤ epsDD P by linarith)
    (by norm_num : (0 : ℝ) ≤ 5 / 2)
  calc
    _ ≤ (5 * Real.sqrt 5 / 2) * Q₃ * ((epsDD P) ^ ((5 : ℝ) / 2))⁻¹ :=
      mul_le_of_le_one_right (by positivity) (by
        exact sub_le_self _ (by positivity))
    _ = (5 * Real.sqrt 5 / 2) * Q₃ / (epsDD P) ^ ((5 : ℝ) / 2) := by
      simp only [div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hpow

private lemma cone_small
    {Q₂ : ℝ} (hQ₂ : 0 < Q₂) (hHLS : LiebHLS2D) (hW₂ : Weinstein2D Q₂) :
    ∃ B : ℝ, 0 < B ∧
      ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
        0 < coneWeightEta η ∧
        coneWeightEta η ≤
          (2 / (3 * Real.pi)) * η ^ ((3 : ℝ) / 2) * (1 + B * η) := by
  have hO := (lemma_0_a_axial_cone_proof hQ₂ hHLS hW₂).2.2.2
  obtain ⟨c, hc, hbound⟩ := hO.exists_pos
  let A := 2 / (3 * Real.pi)
  let D := 1 / (5 * Real.pi)
  have hA : 0 < A := by unfold A; positivity
  have hD : 0 < D := by unfold D; positivity
  refine ⟨(D + c) / A, by positivity, ?_⟩
  have hsmall : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), η < D / c :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by positivity))
  have hone : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), η < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num))
  have hbound' : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
      ‖coneWeightEta η - A * η ^ ((3 : ℝ) / 2) - D * η ^ ((5 : ℝ) / 2)‖ ≤
        c * ‖η ^ ((7 : ℝ) / 2)‖ := hbound.bound
  filter_upwards [self_mem_nhdsWithin, hsmall, hone, hbound'] with η hη hs ho hb
  change 0 < η at hη
  have h₅ : η ^ ((5 : ℝ) / 2) = η ^ ((3 : ℝ) / 2) * η := by
    rw [show (5 : ℝ) / 2 = 3 / 2 + 1 by norm_num,
      Real.rpow_add hη, Real.rpow_one]
  have h₇ : η ^ ((7 : ℝ) / 2) = η ^ ((5 : ℝ) / 2) * η := by
    rw [show (7 : ℝ) / 2 = 5 / 2 + 1 by norm_num,
      Real.rpow_add hη, Real.rpow_one]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity :
    0 < η ^ ((7 : ℝ) / 2)), h₇] at hb
  obtain ⟨hl, hu⟩ := abs_le.mp hb
  have hsc : c * η < D := by
    have h := (lt_div_iff₀ hc).mp hs
    linarith
  have hl' := mul_lt_mul_of_pos_right hsc
    (by positivity : 0 < η ^ ((5 : ℝ) / 2))
  have hu' := mul_le_mul_of_nonneg_left ho.le
    (by positivity : 0 ≤ c * η ^ ((5 : ℝ) / 2))
  constructor
  · change 0 < coneWeightEta η
    have hpos : 0 < A * η ^ ((3 : ℝ) / 2) := by positivity
    nlinarith
  · change coneWeightEta η ≤ A * η ^ ((3 : ℝ) / 2) * (1 + (D + c) / A * η)
    calc
      _ ≤ A * η ^ ((3 : ℝ) / 2) + (D + c) * η ^ ((5 : ℝ) / 2) := by
        nlinarith
      _ = _ := by rw [h₅]; field_simp <;> ring

private lemma dipFMax_bounds {Q₂ Q₃ η : ℝ} (hQ₂ : 0 < Q₂)
    (hQ₃ : 0 < Q₃) (hη : 0 < η) (hc : 0 < coneWeightEta η) :
    0 < dipFMax Q₂ Q₃ η ∧
      dipFMax Q₂ Q₃ η ≤ coneWeightEta η * constC2D Q₂ := by
  have hC : 0 < constC2D Q₂ := by unfold constC2D; positivity
  have hW : 0 < constCW3 Q₃ := by unfold constCW3; positivity
  have hR : 0 < dipRatioR Q₂ Q₃ η := by unfold dipRatioR; positivity
  let s := dipOptS Q₂ Q₃ η
  have hs : 0 < s := by
    unfold s dipOptS
    exact lt_min (by positivity) (by norm_num)
  have hs' : s ≤ 1 / 3 := by
    unfold s dipOptS
    exact min_le_right _ _
  have hsp : 0 < 1 - s := by linarith
  have hpow : (1 - s) ^ ((3 : ℝ) / 2) ≤ 1 := by
    exact Real.rpow_le_one hsp.le (by linarith) (by norm_num)
  change 0 < min ((3 * Real.sqrt 3 / 2) * η * constCW3 Q₃ *
      (1 - s) * Real.sqrt s)
      (coneWeightEta η * constC2D Q₂ * (1 - s) ^ ((3 : ℝ) / 2)) ∧
    min ((3 * Real.sqrt 3 / 2) * η * constCW3 Q₃ * (1 - s) * Real.sqrt s)
      (coneWeightEta η * constC2D Q₂ * (1 - s) ^ ((3 : ℝ) / 2)) ≤
        coneWeightEta η * constC2D Q₂
  exact ⟨lt_min (by positivity) (by positivity),
    (min_le_right _ _).trans (mul_le_of_le_one_right (by positivity) hpow)⟩

private lemma floor_constant_identity {C : ℝ} (hC : 0 < C) :
    Real.sqrt (500 / 27) * Real.sqrt 3 / ((2 / (3 * Real.pi)) * C) =
      5 * Real.sqrt 5 * Real.pi / C := by
  have h : Real.sqrt (500 / 27) * Real.sqrt 3 = 10 * Real.sqrt 5 / 3 := by
    have h₁ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 500 / 27)
    have h₂ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have h₃ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    have he : (Real.sqrt (500 / 27) * Real.sqrt 3) ^ 2 =
        (10 * Real.sqrt 5 / 3) ^ 2 := by
      rw [mul_pow, h₁, h₂, div_pow, mul_pow, h₃]
      norm_num
    have hp₁ : 0 < Real.sqrt (500 / 27) * Real.sqrt 3 := by positivity
    have hp₂ : 0 < 10 * Real.sqrt 5 / 3 := by positivity
    nlinarith
  rw [h]
  field_simp
  <;> ring

private lemma normalized_floor_estimate
    (P : PhysicalParams) (hg : 0 < P.g) (hγ : 0 < P.gammaQF)
    {Q₂ Q₃ δ B : ℝ} (hQ₂ : 0 < Q₂) (hQ₃ : 0 < Q₃)
    (hδ : 0 < δ) (hB : 0 < B) (he : epsDD P = 1 + δ)
    (hc : 0 < coneWeightEta (δ / (3 * (1 + δ))))
    (hc' : coneWeightEta (δ / (3 * (1 + δ))) ≤
      (2 / (3 * Real.pi)) * (δ / (3 * (1 + δ))) ^ ((3 : ℝ) / 2) *
        (1 + B * (δ / (3 * (1 + δ))))) :
    (5 * Real.sqrt 5 * Real.pi / constC2D Q₂) * (1 - B * δ) / δ ^ 3 ≤
      nFloorUnified P Q₂ Q₃ / massUnit P := by
  let x := 3 * (1 + δ)
  let η := δ / x
  let A := 2 / (3 * Real.pi)
  let C := constC2D Q₂
  let F := dipFMax Q₂ Q₃ η
  have hx : 0 < x := by unfold x; positivity
  have hx' : 3 ≤ x := by unfold x; linarith
  have hη : 0 < η := div_pos hδ hx
  have hη' : η ≤ δ := by
    apply (div_le_iff₀ hx).mpr
    nlinarith [mul_le_mul_of_nonneg_left hx' hδ.le]
  have hA : 0 < A := by unfold A; positivity
  have hC : 0 < C := by unfold C constC2D; positivity
  change 0 < coneWeightEta η at hc
  change coneWeightEta η ≤ A * η ^ ((3 : ℝ) / 2) * (1 + B * η) at hc'
  obtain ⟨hF, hF'⟩ := dipFMax_bounds hQ₂ hQ₃ hη hc
  change 0 < F at hF
  change F ≤ coneWeightEta η * C at hF'
  have hα : alphaEff P = P.g * δ := by
    rw [alphaEff_of_eps P hg, he]
    ring
  have hCdd : P.Cdd = P.g * x := by
    unfold alphaEff at hα
    unfold x
    linarith
  have hCdd' : 0 < P.Cdd := by rw [hCdd]; positivity
  have heta : etaStar P = η := by
    unfold etaStar
    rw [hα, hCdd]
    unfold η
    field_simp
  have hh := P.hhbar
  have hm := P.hmass
  have hnorm :
      nFloorUnified P Q₂ Q₃ / massUnit P =
        Real.sqrt (500 / 27) / (δ ^ ((5 : ℝ) / 2) * (F / η)) := by
    unfold nFloorUnified constCEff massUnit
    rw [if_pos ⟨hCdd', hg⟩, heta, hα, Real.mul_rpow hg.le hδ.le]
    change Real.sqrt (500 / 27) *
        (P.gammaQF * (P.hbar ^ 2 / P.mass) ^ ((3 : ℝ) / 2)) /
        (P.g ^ ((5 : ℝ) / 2) * δ ^ ((5 : ℝ) / 2) * (F / η)) /
        (P.gammaQF * (P.hbar ^ 2 / P.mass) ^ ((3 : ℝ) / 2) /
          P.g ^ ((5 : ℝ) / 2)) = _
    field_simp
    <;> ring
  have hFbound : F / η ≤ A * Real.sqrt η * (1 + B * δ) * C := by
    apply (div_le_iff₀ hη).mpr
    calc
      _ ≤ coneWeightEta η * C := hF'
      _ ≤ A * η ^ ((3 : ℝ) / 2) * (1 + B * η) * C :=
        mul_le_mul_of_nonneg_right hc' hC.le
      _ ≤ A * η ^ ((3 : ℝ) / 2) * (1 + B * δ) * C := by
        gcongr
      _ = _ := by rw [rpow_three_halves_eq hη]; ring
  have hden :
      δ ^ ((5 : ℝ) / 2) * (F / η) ≤
        δ ^ 3 * (1 + B * δ) * (A * C) / Real.sqrt 3 := by
    calc
      _ ≤ δ ^ ((5 : ℝ) / 2) * (A * Real.sqrt η * (1 + B * δ) * C) :=
        mul_le_mul_of_nonneg_left hFbound (by positivity)
      _ = δ ^ 3 * (1 + B * δ) * (A * C) / Real.sqrt x := by
        unfold η
        rw [Real.sqrt_div hδ.le, ← rpow_five_halves_mul_sqrt hδ]
        ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.sqrt_le_sqrt hx')
  rw [hnorm]
  have hK : 0 < 5 * Real.sqrt 5 * Real.pi / C := by positivity
  change (5 * Real.sqrt 5 * Real.pi / C) * (1 - B * δ) / δ ^ 3 ≤ _
  calc
    _ ≤ (5 * Real.sqrt 5 * Real.pi / C) / (δ ^ 3 * (1 + B * δ)) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have h := mul_nonneg
        (show 0 ≤ (5 * Real.sqrt 5 * Real.pi / C) * δ ^ 3 by positivity)
        (sq_nonneg (B * δ))
      nlinarith
    _ = Real.sqrt (500 / 27) /
        (δ ^ 3 * (1 + B * δ) * (A * C) / Real.sqrt 3) := by
      rw [← floor_constant_identity hC]
      unfold A
      field_simp
      <;> ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hden

private lemma eta_tendsto :
    Tendsto (fun δ : ℝ => δ / (3 * (1 + δ))) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : ContinuousAt (fun δ : ℝ => δ / (3 * (1 + δ))) 0 := by
      fun_prop (disch := norm_num)
    have ht : Tendsto (fun δ : ℝ => δ / (3 * (1 + δ)))
        (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) / (3 * (1 + 0)))) :=
      h.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [zero_div] using ht
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    change 0 < δ at hδ
    change 0 < δ / (3 * (1 + δ))
    positivity

private lemma shape_times_f_ge_one {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    1 ≤ gaussianShape a (fDip a) * fDip a := by
  obtain ⟨hf, hf'⟩ := fDip_bounds ha ha'
  have hp : (fDip a) ^ ((5 : ℝ) / 2) ≤ fDip a := by
    calc
      _ ≤ (fDip a) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hf hf' (by norm_num)
      _ = _ := Real.rpow_one _
  have hn : 1 ≤ (1 + a ^ 2 / 2) ^ ((3 : ℝ) / 2) :=
    Real.one_le_rpow (by nlinarith [sq_nonneg a]) (by norm_num)
  unfold gaussianShape
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ (fDip a) ^ ((5 : ℝ) / 2) := by
      rw [one_mul]
      exact mul_le_of_le_one_left (by positivity) ha'.le
    _ ≤ fDip a := hp
    _ ≤ _ := le_mul_of_one_le_left hf.le hn

private lemma far_trial_bound {ε a B : ℝ}
    (hε : 0 < ε) (ha : 0 < a) (ha' : a < 1)
    (hB : 0 < B) (hsmall : B / ε ≤ 1 / 10)
    (hshape : gaussianShape a (fDip a) ≤ B) :
    1 < ε * fDip a ∧
      gaussianConstant * gaussianShape a (ε * fDip a - 1) ≤
        gaussianConstant * gaussianShape a (fDip a) *
          ε ^ (-(5 : ℝ) / 2) * (1 + 20 * B / ε) := by
  have hf := (fDip_bounds ha ha').1
  have hc := gaussianConstant_pos
  have hBf : 1 ≤ B * fDip a :=
    (shape_times_f_ge_one ha ha').trans (mul_le_mul_of_nonneg_right hshape hf.le)
  have hgap : ε * fDip a * (1 - B / ε) ≤ ε * fDip a - 1 := by
    have hid : ε * fDip a * (B / ε) = B * fDip a := by
      field_simp
    rw [mul_sub, mul_one, hid]
    linarith
  have hx : 0 < 1 - B / ε := by linarith
  have hd : 1 < ε * fDip a := by
    have hp := mul_pos (mul_pos hε hf) hx
    linarith
  have hr := elementary_ratio_bound (x := B / ε) (u := 0)
    (v := ε * fDip a) (d := ε * fDip a - 1)
    (by positivity) hsmall le_rfl (by positivity) (by positivity) hgap
  simp only [add_zero, Real.one_rpow, Real.mul_rpow hε.le hf.le] at hr
  refine ⟨hd, ?_⟩
  unfold gaussianShape
  calc
    _ = (gaussianConstant * (1 + a ^ 2 / 2) ^ ((3 : ℝ) / 2) / a) *
        (1 / (ε * fDip a - 1) ^ ((5 : ℝ) / 2)) := by ring
    _ ≤ (gaussianConstant * (1 + a ^ 2 / 2) ^ ((3 : ℝ) / 2) / a) *
        ((1 + 20 * (B / ε)) /
          (ε ^ ((5 : ℝ) / 2) * fDip a ^ ((5 : ℝ) / 2))) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = _ := by
      rw [neg_div, Real.rpow_neg hε.le]
      ring

private lemma far_upper (P : PhysicalParams) (hg : 0 < P.g)
    (hγ : 0 < P.gammaQF) (he : 1 < epsDD P)
    {B : ℝ} (hB : 0 < B)
    (hB₀ : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ gaussianShape a (fDip a) = B)
    (hsmall : B / epsDD P ≤ 1 / 10) :
    criticalMass P / massUnit P ≤
      constCGInf * (epsDD P) ^ (-(5 : ℝ) / 2) * (1 + 20 * B / epsDD P) := by
  let ε := epsDD P
  let K := gaussianConstant * ε ^ (-(5 : ℝ) / 2) * (1 + 20 * B / ε)
  have hε : 0 < ε := by unfold ε; linarith
  have hc := gaussianConstant_pos
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨a₀, ha₀, ha₀', heq⟩ := hB₀
  have hbound : ∀ a : ℝ, 0 < a → a < 1 → gaussianShape a (fDip a) ≤ B →
      criticalMass P / massUnit P ≤ gaussianShape a (fDip a) * K := by
    intro a ha ha' hb
    obtain ⟨hd, ht⟩ := far_trial_bound hε ha ha' hB hsmall hb
    apply (normalized_trial_bound P hg hγ he ha hd).trans
    apply ht.trans
    unfold K
    exact le_of_eq (by ring)
  let S := {y : ℝ | ∃ a : ℝ, 0 < a ∧ a < 1 ∧ y = gaussianShape a (fDip a)}
  have hs : S.Nonempty := ⟨B, a₀, ha₀, ha₀', heq.symm⟩
  have hle : (criticalMass P / massUnit P) / K ≤ sInf S := by
    apply le_csInf hs
    rintro y ⟨a, ha, ha', rfl⟩
    apply (div_le_iff₀ hK).mpr
    rcases le_total (gaussianShape a (fDip a)) B with hb | hb
    · exact hbound a ha ha' hb
    · have h₀ := hbound a₀ ha₀ ha₀' heq.le
      rw [heq] at h₀
      exact h₀.trans (mul_le_mul_of_nonneg_right hb hK.le)
  have hres := (div_le_iff₀ hK).mp hle
  change criticalMass P / massUnit P ≤
    gaussianConstant * sInf S * ε ^ (-(5 : ℝ) / 2) * (1 + 20 * B / ε)
  apply hres.trans
  unfold K
  exact le_of_eq (by ring)

private lemma mkDipolar_eps
    (hbar m g gammaQF ε : ℝ) (hh : 0 < hbar) (hm : 0 < m)
    (hg : 0 < g) (hgam : 0 < gammaQF) (he : 0 < ε) :
    epsDD (mkDipolarParams hbar m g gammaQF ε hh hm hg hgam) = ε := by
  unfold epsDD mkDipolarParams
  simp only [max_eq_left he.le]
  field_simp

private lemma normalized_mass_identity
    (hbar m g gammaQF ε : ℝ) (hh : 0 < hbar) (hm : 0 < m)
    (hg : 0 < g) (hgam : 0 < gammaQF) :
    let P := mkDipolarParams hbar m g gammaQF ε hh hm hg hgam
    g ^ ((5 : ℝ) / 2) * criticalMass P /
        (gammaQF * (hbar ^ 2 / m) ^ ((3 : ℝ) / 2)) =
      criticalMass P / massUnit P := by
  dsimp only [massUnit, mkDipolarParams]
  field_simp
  <;> ring

theorem corollary_1_1_corridors_proof
    (hbar m g gammaQF : ℝ) (hh : 0 < hbar) (hm : 0 < m) (hg : 0 < g) (hgam : 0 < gammaQF)
    {Q2D_L2Sq Q3D_L2Sq : ℝ} (hQ2D : 0 < Q2D_L2Sq)
    (hHLS : LiebHLS2D) (hW2D : Weinstein2D Q2D_L2Sq) (hW3D : SharpWeinstein3D Q3D_L2Sq) :
    let Pof : ℝ → PhysicalParams := fun ε => mkDipolarParams hbar m g gammaQF ε hh hm hg hgam
    let normNc : ℝ → ℝ := fun ε =>
      g ^ ((5 : ℝ) / 2) * criticalMass (Pof ε) / (gammaQF * (hbar ^ 2 / m) ^ ((3 : ℝ) / 2))
    (∀ ε : ℝ, 1 < ε → criticalMass (Pof ε) ≤ nGaussUB (Pof ε)) ∧
    (∃ C1 C2 : ℝ, 0 < C1 ∧ 0 < C2 ∧
      ∀ᶠ (δ : ℝ) in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (5 * Real.sqrt 5 * Real.pi / constC2D Q2D_L2Sq) * (1 - C1 * δ) / δ ^ 3 ≤
          normNc (1 + δ) ∧
        normNc (1 + δ) ≤
          ((2 : ℝ) ^ ((25 : ℝ) / 4) * Real.pi ^ ((3 : ℝ) / 2) / Real.sqrt 3) *
            ((6 : ℝ) / 5) ^ ((5 : ℝ) / 2) * (Real.sqrt (Real.log (1 / δ)) / δ ^ 3) *
            (1 + C2 * Real.log (Real.log (1 / δ)) / Real.log (1 / δ))) ∧
    (∃ C3 C4 : ℝ, 0 < C3 ∧ 0 < C4 ∧
      ∀ᶠ (ε : ℝ) in atTop,
        (5 * Real.sqrt 5 / 2) * Q3D_L2Sq * ε ^ (-(5 : ℝ) / 2) * (1 - C3 / ε) ≤ normNc ε ∧
        normNc ε ≤ constCGInf * ε ^ (-(5 : ℝ) / 2) * (1 + C4 / ε)) := by
  let Pof : ℝ → PhysicalParams := fun ε =>
    mkDipolarParams hbar m g gammaQF ε hh hm hg hgam
  let normNc : ℝ → ℝ := fun ε =>
    g ^ ((5 : ℝ) / 2) * criticalMass (Pof ε) /
      (gammaQF * (hbar ^ 2 / m) ^ ((3 : ℝ) / 2))
  have heps : ∀ ε : ℝ, 0 < ε → epsDD (Pof ε) = ε := by
    intro ε he
    exact mkDipolar_eps hbar m g gammaQF ε hh hm hg hgam he
  have hnorm : ∀ ε : ℝ, normNc ε = criticalMass (Pof ε) / massUnit (Pof ε) := by
    intro ε
    exact normalized_mass_identity hbar m g gammaQF ε hh hm hg hgam
  have hgp : ∀ ε : ℝ, 0 < (Pof ε).g := fun _ => hg
  have hγp : ∀ ε : ℝ, 0 < (Pof ε).gammaQF := fun _ => hgam
  change (∀ ε : ℝ, 1 < ε → criticalMass (Pof ε) ≤ nGaussUB (Pof ε)) ∧
    (∃ C1 C2 : ℝ, 0 < C1 ∧ 0 < C2 ∧
      ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
        (5 * Real.sqrt 5 * Real.pi / constC2D Q2D_L2Sq) * (1 - C1 * δ) / δ ^ 3 ≤
          normNc (1 + δ) ∧
        normNc (1 + δ) ≤
          ((2 : ℝ) ^ ((25 : ℝ) / 4) * Real.pi ^ ((3 : ℝ) / 2) / Real.sqrt 3) *
            ((6 : ℝ) / 5) ^ ((5 : ℝ) / 2) * (Real.sqrt (Real.log (1 / δ)) / δ ^ 3) *
            (1 + C2 * Real.log (Real.log (1 / δ)) / Real.log (1 / δ))) ∧
    (∃ C3 C4 : ℝ, 0 < C3 ∧ 0 < C4 ∧
      ∀ᶠ ε : ℝ in atTop,
        (5 * Real.sqrt 5 / 2) * Q3D_L2Sq * ε ^ (-(5 : ℝ) / 2) * (1 - C3 / ε) ≤ normNc ε ∧
        normNc ε ≤ constCGInf * ε ^ (-(5 : ℝ) / 2) * (1 + C4 / ε))
  refine ⟨?_, ?_, ?_⟩
  · intro ε he
    apply criticalMass_le_gaussian (Pof ε) (hgp ε) (hγp ε)
    rw [heps ε (by linarith)]
    exact he
  · obtain ⟨B, hB, hcone⟩ := cone_small hQ2D hHLS hW2D
    refine ⟨B, 40, hB, by norm_num, ?_⟩
    filter_upwards [self_mem_nhdsWithin, eta_tendsto.eventually hcone,
      near_admissible] with δ hδ hc hu
    change 0 < δ at hδ
    have he := heps (1 + δ) (by positivity)
    have he' : 1 < epsDD (Pof (1 + δ)) := by rw [he]; linarith
    have hunit := massUnit_pos (Pof (1 + δ)) (hgp _) (hγp _)
    rw [hnorm]
    constructor
    · have hfloor := lower_floor_criticalMass (Pof (1 + δ))
        (hgp _) (hγp _) he' hQ2D hHLS hW2D hW3D
      exact (normalized_floor_estimate (Pof (1 + δ)) (hgp _) (hγp _)
        hQ2D hW3D.hQ3D_pos hδ hB he hc.1 hc.2).trans
          (div_le_div_of_nonneg_right hfloor hunit.le)
    · obtain ⟨a, ha, _, hd, hbound⟩ := hu
      have hd' : 1 < epsDD (Pof (1 + δ)) * fDip a := by rw [he]; exact hd
      have ht := normalized_trial_bound (Pof (1 + δ)) (hgp _) (hγp _) he' ha hd'
      rw [he] at ht
      exact ht.trans hbound
  · let a₀ : ℝ := 1 / 2
    have ha₀ : 0 < a₀ := by unfold a₀; norm_num
    have ha₀' : a₀ < 1 := by unfold a₀; norm_num
    let B := gaussianShape a₀ (fDip a₀)
    have hB : 0 < B := gaussianShape_pos ha₀ (fDip_bounds ha₀ ha₀').1
    have hB₀ : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ gaussianShape a (fDip a) = B :=
      ⟨a₀, ha₀, ha₀', rfl⟩
    refine ⟨1, 20 * B, by norm_num, by positivity, ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      eventually_ge_atTop (10 * B)] with ε hε hlarge
    have hεp : 0 < ε := by linarith
    have he := heps ε hεp
    have he' : 1 < epsDD (Pof ε) := by rw [he]; exact hε
    have hsmall : B / epsDD (Pof ε) ≤ 1 / 10 := by
      rw [he]
      apply (div_le_iff₀ hεp).mpr
      linarith
    rw [hnorm]
    constructor
    · have hl := normalized_iso_lower (Pof ε) (hgp _) (hγp _) he' hW3D
      rw [he] at hl
      exact hl
    · have hu := far_upper (Pof ε) (hgp _) (hγp _) he' hB hB₀ hsmall
      rw [he] at hu
      exact hu

end DipolarFluid
