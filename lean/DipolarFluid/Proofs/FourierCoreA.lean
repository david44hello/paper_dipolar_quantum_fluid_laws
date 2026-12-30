-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DipolarFluid.Proofs.Gaussian
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.MeanValue

open scoped Classical
open MeasureTheory Filter Topology

@[expose] public section

namespace DipolarFluid

/-!
# Shared Fourier, Plancherel, and Coordinate-Deformation Core (Part A)
-/

private lemma dilate_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : ℝ} (hl : 0 < l) (f : Vec3 → F) :
    (∫ r : Vec3, f (l • r)) = (l ^ 3)⁻¹ • (∫ r : Vec3, f r) := by
  let A : Vec3 →ₗ[ℝ] Vec3 := l • LinearMap.id
  have hd : LinearMap.det A = l ^ 3 := by
    simp [A, LinearMap.det_smul, Vec3]
  have hn : LinearMap.det A ≠ 0 := by
    rw [hd]
    positivity
  have h := integral_comp_linearMap_vec3 A hn f
  rw [hd, abs_of_pos (pow_pos hl 3)] at h
  exact h

private lemma dilate_integral_real {l : ℝ} (hl : 0 < l)
    (f g : Vec3 → ℝ) (c : ℝ)
    (h : ∀ r, f r = (c * l ^ 3) * g (l • r)) :
    (∫ r : Vec3, f r) = c * ∫ r : Vec3, g r := by
  rw [show f = fun r => (c * l ^ 3) * g (l • r) from funext h,
    integral_const_mul, dilate_integral hl g, smul_eq_mul]
  field_simp

private lemma dilate_integral_freq {l : ℝ} (hl : 0 < l)
    (f g : Vec3 → ℝ) (h : ∀ k, f (l • k) = g k) :
    (∫ k : Vec3, f k) = l ^ 3 * ∫ k : Vec3, g k := by
  have he := dilate_integral hl f
  rw [show (fun k : Vec3 => f (l • k)) = g from funext h, smul_eq_mul] at he
  rw [he]
  field_simp

private lemma integrable_norm_sq_three {f : Vec3 → ℂ}
    (hf : MemLp f 2 volume) :
    Integrable (fun r => ‖f r‖ ^ 2) volume := by
  exact (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

private noncomputable def phase3 (x y : Vec3) : ℂ :=
  Complex.exp (((-2 * Real.pi * inner ℝ y x : ℝ) : ℂ) * Complex.I)

private lemma phase3_norm (x y : Vec3) : ‖phase3 x y‖ = 1 := by
  simp [phase3, Complex.norm_exp]

private lemma fourier_phase3 (f : Vec3 → ℂ) (x : Vec3) :
    (FourierTransform.fourier f : Vec3 → ℂ) x =
      ∫ y : Vec3, phase3 x y * f y := by
  rw [Real.fourier_eq']
  simp only [phase3, smul_eq_mul]

private lemma fourier3_scaled (f : Vec3 → ℂ) (k : Vec3) :
    fourier3 f ((2 * Real.pi) • k) =
      (FourierTransform.fourier f : Vec3 → ℂ) k := by
  rw [fourier3, fourier_phase3]
  apply integral_congr_ae
  filter_upwards with r
  have he :
      -Complex.I * ((inner ℝ ((2 * Real.pi) • k) r : ℝ) : ℂ) =
        ((-2 * Real.pi * inner ℝ r k : ℝ) : ℂ) * Complex.I := by
    rw [real_inner_smul_left, real_inner_comm]
    push_cast
    ring
  rw [he]
  rfl

private lemma continuous_fourier_three (f : Vec3 → ℂ)
    (hf : Integrable f volume) :
    Continuous (FourierTransform.fourier f : Vec3 → ℂ) := by
  rw [show (FourierTransform.fourier f : Vec3 → ℂ) =
    fun x => ∫ y : Vec3, phase3 x y * f y from funext (fourier_phase3 f)]
  apply continuous_of_dominated (bound := fun y => ‖f y‖)
  · intro x
    have hc : Continuous (phase3 x) := by
      unfold phase3
      fun_prop
    exact hc.aestronglyMeasurable.mul hf.aestronglyMeasurable
  · intro x
    filter_upwards with y
    simp [norm_mul, phase3_norm]
  · exact hf.norm
  · filter_upwards with y
    unfold phase3
    fun_prop

private lemma integral_fourier_swap_three (g f : Vec3 → ℂ)
    (hg : Integrable g volume) (hf : Integrable f volume) :
    (∫ x : Vec3, g x * (FourierTransform.fourier f : Vec3 → ℂ) x) =
      ∫ y : Vec3, (FourierTransform.fourier g : Vec3 → ℂ) y * f y := by
  have hgf : AEStronglyMeasurable (fun z : Vec3 × Vec3 => g z.1 * f z.2)
      (volume.prod volume) :=
    (hg.mul_prod hf).aestronglyMeasurable
  have hc : Continuous (fun z : Vec3 × Vec3 => phase3 z.1 z.2) := by
    unfold phase3
    fun_prop
  have hi : Integrable
      (Function.uncurry fun x y : Vec3 => g x * (phase3 x y * f y))
      (volume.prod volume) := by
    have he :
        (Function.uncurry fun x y : Vec3 => g x * (phase3 x y * f y)) =
          (fun z : Vec3 × Vec3 => phase3 z.1 z.2 * (g z.1 * f z.2)) := by
      funext z
      simp only [Function.uncurry]
      ring
    rw [he]
    refine (hg.norm.mul_prod hf.norm).mono'
      (hc.aestronglyMeasurable.mul hgf) ?_
    filter_upwards with z
    simp [Function.uncurry, norm_mul, phase3_norm]
  calc
    _ = ∫ x : Vec3, ∫ y : Vec3, g x * (phase3 x y * f y) := by
      simp only [fourier_phase3, integral_const_mul]
    _ = ∫ y : Vec3, ∫ x : Vec3, g x * (phase3 x y * f y) :=
      integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [fourier_phase3, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with x
      have he : phase3 x y = phase3 y x := by
        unfold phase3
        rw [real_inner_comm]
      rw [he]
      ring

private lemma fourier3_ae_eq_L2 (f : Vec3 → ℂ)
    (h₁ : Integrable f volume) (hf : MemLp f 2 volume) :
    (fun k : Vec3 => fourier3 f ((2 * Real.pi) • k)) =ᵐ[volume]
      (FourierTransform.fourier (hf.toLp f) : Vec3 → ℂ) := by
  let u : Lp (α := Vec3) ℂ 2 volume := hf.toLp f
  let v : Lp (α := Vec3) ℂ 2 volume := FourierTransform.fourier u
  have hu : (u : Vec3 → ℂ) =ᵐ[volume] f := hf.coeFn_toLp
  have hv : LocallyIntegrable (v : Vec3 → ℂ) volume :=
    (Lp.memLp v).locallyIntegrable (by norm_num)
  simp only [fourier3_scaled]
  apply ae_eq_of_integral_contDiff_smul_eq
    (continuous_fourier_three f h₁).locallyIntegrable hv
  intro φ hφ hc
  let p : Vec3 → ℂ := fun x => (φ x : ℂ)
  have hp : HasCompactSupport p := by
    simpa [p, HasCompactSupport, tsupport, Function.support] using hc
  have hd := Complex.ofRealLI.toContinuousLinearMap.contDiff.comp hφ
  let g : SchwartzMap Vec3 ℂ := hp.toSchwartzMap hd
  have hg : Integrable (g : Vec3 → ℂ) volume :=
    hd.continuous.integrable_of_hasCompactSupport hp
  have hdist := DFunLike.congr_fun (Lp.fourier_toTemperedDistribution_eq u) g
  have he :
      (∫ x : Vec3, (FourierTransform.fourier (g : Vec3 → ℂ) : Vec3 → ℂ) x • u x) =
        ∫ x : Vec3, g x • v x := by
    have htest : Lp.toTemperedDistribution u (FourierTransform.fourier g) =
        Lp.toTemperedDistribution v g := by
      first
      | exact hdist
      | exact hdist.symm
    rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply] at htest
    exact htest
  simp only [smul_eq_mul] at he
  simp only [Complex.real_smul]
  change (∫ x : Vec3, g x * (FourierTransform.fourier f : Vec3 → ℂ) x) =
    ∫ x : Vec3, g x * v x
  rw [integral_fourier_swap_three _ _ hg h₁, ← he]
  apply integral_congr_ae
  filter_upwards [hu] with x hx
  rw [hx]

private lemma L2_inner_self_integral (g : Lp (α := Vec3) ℂ 2 volume) :
    inner ℂ g g = ((∫ x : Vec3, ‖g x‖ ^ 2 : ℝ) : ℂ) := by
  change (∫ x : Vec3, inner ℂ (g x) (g x)) = _
  have hcast :
      (∫ x : Vec3, ((‖g x‖ ^ 2 : ℝ) : ℂ)) =
        ((∫ x : Vec3, ‖g x‖ ^ 2 : ℝ) : ℂ) := by
    exact Complex.ofRealLI.integral_comp_comm (fun x : Vec3 => ‖g x‖ ^ 2)
  rw [← hcast]
  apply integral_congr_ae
  filter_upwards with x
  rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow] <;> rfl

private lemma normalized_plancherel_three (f : Vec3 → ℂ)
    (h₁ : Integrable f volume)
    (h₂ : Integrable (fun r => ‖f r‖ ^ 2) volume) :
    (∫ k : Vec3, ‖fourier3 f ((2 * Real.pi) • k)‖ ^ 2) =
      ∫ r : Vec3, ‖f r‖ ^ 2 := by
  have hf : MemLp f 2 volume :=
    (memLp_two_iff_integrable_sq_norm h₁.aestronglyMeasurable).mpr h₂
  let u : Lp (α := Vec3) ℂ 2 volume := hf.toLp f
  let v : Lp (α := Vec3) ℂ 2 volume := FourierTransform.fourier u
  have hu : (u : Vec3 → ℂ) =ᵐ[volume] f := hf.coeFn_toLp
  have hv : (fun k : Vec3 => fourier3 f ((2 * Real.pi) • k)) =ᵐ[volume]
      (v : Vec3 → ℂ) := fourier3_ae_eq_L2 f h₁ hf
  have hi : inner ℂ v v = inner ℂ u u := Lp.inner_fourier_eq u u
  rw [L2_inner_self_integral v, L2_inner_self_integral u] at hi
  calc
    _ = ∫ k : Vec3, ‖v k‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [hv] with k hk
      exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hk
    _ = ∫ r : Vec3, ‖u r‖ ^ 2 := Complex.ofReal_injective hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hu] with r hr
      exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hr

private lemma rhoHat_zero_of_mass_zero (ψ : H1State3D) (hm : mass ψ = 0)
    (k : Vec3) : rhoHat ψ k = 0 := by
  have hz : rho ψ =ᵐ[volume] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall (rho_nonneg ψ)) (rho_integrable ψ)).mp
    exact hm
  unfold rhoHat rhoHatFun fourier3
  have he :
      (fun r : Vec3 =>
        Complex.exp (-Complex.I * ((inner ℝ k r : ℝ) : ℂ)) *
          (rhoFun ψ.psi r : ℂ)) =ᵐ[volume] 0 := by
    filter_upwards [hz] with r hr
    change rhoFun ψ.psi r = 0 at hr
    simp [hr]
  rw [integral_congr_ae he]
  simp

/-- 3D Plancherel theorem for `ρ = |ψ|² ∈ L¹(ℝ³) ∩ L²(ℝ³)`:
`∫_{ℝ³} |ρ̂(k)|² d³k / (2π)³ = ∫_{ℝ³} ρ(r)² d³r`. -/
theorem plancherel3_rho (ψ : H1State3D) :
    Integrable (fun k : Vec3 => ‖rhoHat ψ k‖ ^ 2) volume ∧
    ((∫ k : Vec3, ‖rhoHat ψ k‖ ^ 2) / (2 * Real.pi) ^ 3) = rhoL2Sq ψ := by
  let f : Vec3 → ℂ := fun r => (rho ψ r : ℂ)
  have hf₁ : Integrable f volume := (rho_integrable ψ).ofReal
  have hnorm (r : Vec3) : ‖f r‖ ^ 2 = (rho ψ r) ^ 2 := by
    simp [f, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hf₂ : Integrable (fun r => ‖f r‖ ^ 2) volume := by
    simp only [hnorm]
    exact rho_sq_integrable ψ
  have hp : 0 < 2 * Real.pi := by positivity
  have hpl := normalized_plancherel_three f hf₁ hf₂
  simp only [hnorm] at hpl
  have he : ((∫ k : Vec3, ‖rhoHat ψ k‖ ^ 2) / (2 * Real.pi) ^ 3) =
      rhoL2Sq ψ := by
    have hd := dilate_integral hp (fun k : Vec3 => ‖rhoHat ψ k‖ ^ 2)
    rw [smul_eq_mul] at hd
    rw [div_eq_mul_inv, mul_comm, ← hd]
    exact hpl
  refine ⟨?_, he⟩
  rcases (mass_nonneg ψ).eq_or_lt with hm | hm
  · have hz := rhoHat_zero_of_mass_zero ψ hm.symm
    simp only [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact integrable_zero _ _ _
  · by_contra hn
    rw [integral_undef hn, zero_div] at he
    exact (rhoL2Sq_pos_of_mass_pos hm).ne' he.symm

private noncomputable def dilationTerm (φ : Vec3 → ℝ) (s : ℝ)
    (j : Fin 3) (r : Vec3) : ℝ :=
  φ (s • r) + r j * (s * fderiv ℝ φ (s • r) (EuclideanSpace.single j 1))

private lemma weak_dilation_term (f : Vec3 → ℂ)
    (hw : ∀ j : Fin 3, ∀ φ : Vec3 → ℂ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∫ r : Vec3, f r * fderiv ℝ φ r (EuclideanSpace.single j 1)) = 0)
    (φ : Vec3 → ℝ) (hφ : ContDiff ℝ 1 φ) (s : ℝ)
    (K : Set Vec3) (hK : IsCompact K)
    (hz : ∀ r, r ∉ K → φ (s • r) = 0) (j : Fin 3) :
    (∫ r : Vec3, dilationTerm φ s j r • f r) = 0 := by
  let X : Vec3 →L[ℝ] ℝ :=
    { toFun := fun r => r j
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      cont := by fun_prop }
  let T : Vec3 →L[ℝ] Vec3 := s • ContinuousLinearMap.id ℝ Vec3
  let L : ℝ →L[ℝ] ℂ := Complex.ofRealLI.toContinuousLinearMap
  let q : Vec3 → ℝ := fun r => X r * (φ ∘ T) r
  have hq : ContDiff ℝ 1 q := X.contDiff.mul (hφ.comp T.contDiff)
  have hqC : HasCompactSupport (L ∘ q) := by
    change IsCompact (closure (Function.support (L ∘ q)))
    apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hK.isClosed
    intro r hr
    by_contra hn
    have hzero : φ (T r) = 0 := hz r hn
    exact hr (by simp [q, hzero])
  have he (r : Vec3) :
      fderiv ℝ (L ∘ q) r (EuclideanSpace.single j 1) =
        (dilationTerm φ s j r : ℂ) := by
    have hp := ((hφ.differentiable (by simp) (T r)).hasFDerivAt.comp r
      T.hasFDerivAt)
    have hprod := X.hasFDerivAt.mul hp
    have hcomp := L.hasFDerivAt.comp r hprod
    change fderiv ℝ (L ∘ ((X : Vec3 → ℝ) * (φ ∘ T))) r
      (EuclideanSpace.single j 1) = _
    rw [hcomp.fderiv]
    change ((r j * fderiv ℝ φ (s • r)
        (s • (EuclideanSpace.single j 1 : Vec3)) +
        φ (s • r) * (EuclideanSpace.single j (1 : ℝ) : Vec3) j : ℝ) : ℂ) = _
    simp [dilationTerm, map_smul, add_comm]
  rw [← hw j (L ∘ q) (L.contDiff.comp hq) hqC]
  apply integral_congr_ae
  filter_upwards with r
  rw [he, Complex.real_smul, mul_comm]

private lemma dilation_term_sum (φ : Vec3 → ℝ) (s : ℝ) (r : Vec3) :
    3 * s ^ 2 * φ (s • r) + s ^ 3 * fderiv ℝ φ (s • r) r =
      s ^ 2 * (dilationTerm φ s 0 r + dilationTerm φ s 1 r +
        dilationTerm φ s 2 r) := by
  have hv : r =
      r 0 • (EuclideanSpace.single 0 1 : Vec3) +
      r 1 • (EuclideanSpace.single 1 1 : Vec3) +
      r 2 • (EuclideanSpace.single 2 1 : Vec3) := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp
  have hd (D : Vec3 →L[ℝ] ℝ) :
      D r = r 0 * D (EuclideanSpace.single 0 1) +
        r 1 * D (EuclideanSpace.single 1 1) +
        r 2 * D (EuclideanSpace.single 2 1) := by
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, smul_eq_mul]
  rw [hd (fderiv ℝ φ (s • r))]
  unfold dilationTerm
  ring

private lemma compact_pairing_integrable (f : Vec3 → ℂ)
    (hf : MemLp f 2 volume) (K : Set Vec3) (hK : IsCompact K)
    (g : Vec3 → ℝ) (hg : Continuous g) (hz : ∀ r, r ∉ K → g r = 0) :
    Integrable (fun r => g r • f r) volume := by
  have hi : Integrable (K.indicator (fun r => ‖f r‖)) volume := by
    apply (integrable_indicator_iff hK.measurableSet).mpr
    exact ((hf.locallyIntegrable (by norm_num)).integrableOn_isCompact hK).norm
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine (hi.const_mul C).mono'
    (hg.aestronglyMeasurable.smul hf.aestronglyMeasurable) ?_
  filter_upwards with r
  by_cases hr : r ∈ K
  · rw [Set.indicator_of_mem hr, norm_smul]
    exact mul_le_mul_of_nonneg_right (hC r hr) (norm_nonneg _)
  · simp [hz r hr, Set.indicator_of_notMem hr]

private lemma dilation_uniform_support (φ : Vec3 → ℝ)
    (hc : HasCompactSupport φ) (t : ℝ) (ht : 0 < t) :
    ∃ K : Set Vec3, IsCompact K ∧
      ∀ s ∈ Set.Icc (t / 2) (t + 1), ∀ r : Vec3, r ∉ K →
        φ (s • r) = 0 ∧ fderiv ℝ φ (s • r) = 0 := by
  have hdc : HasCompactSupport (fderiv ℝ φ) := by
    exact HasCompactSupport.fderiv (𝕜 := ℝ) hc
  let U := tsupport φ ∪ tsupport (fderiv ℝ φ)
  have hU : IsCompact U := IsCompact.union hc hdc
  let K := (fun z : ℝ × Vec3 => z.1 • z.2) ''
    (Set.Icc 0 (2 / t) ×ˢ U)
  have hK : IsCompact K :=
    (isCompact_Icc.prod hU).image (by fun_prop)
  refine ⟨K, hK, ?_⟩
  intro s hs r hr
  have hsp : 0 < s := by linarith [hs.1]
  have hsi : s⁻¹ ∈ Set.Icc 0 (2 / t) := by
    refine ⟨by positivity, ?_⟩
    rw [inv_eq_one_div, div_le_div_iff₀ hsp ht]
    linarith [hs.1]
  have hn : s • r ∉ U := by
    intro hm
    apply hr
    refine ⟨(s⁻¹, s • r), ⟨hsi, hm⟩, ?_⟩
    simp [hsp.ne']
  constructor
  · by_contra h
    exact hn (Or.inl (subset_closure
      (show s • r ∈ Function.support φ from h)))
  · by_contra h
    exact hn (Or.inr (subset_closure
      (show s • r ∈ Function.support (fderiv ℝ φ) from h)))

private lemma weak_dilation_deriv (f : Vec3 → ℂ)
    (hf : MemLp f 2 volume)
    (hw : ∀ j : Fin 3, ∀ φ : Vec3 → ℂ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∫ r : Vec3, f r * fderiv ℝ φ r (EuclideanSpace.single j 1)) = 0)
    (φ : Vec3 → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => ∫ r : Vec3, (s ^ 3 * φ (s • r)) • f r) 0 t := by
  let I := Set.Icc (t / 2) (t + 1)
  have htI : t ∈ I := ⟨by linarith, by linarith⟩
  have hI : I ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨K, hK, hz⟩ := dilation_uniform_support φ hc t ht
  have hdc : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have hpc := hφ.continuous
  let G (s : ℝ) (r : Vec3) := s ^ 3 * φ (s • r)
  let D (s : ℝ) (r : Vec3) :=
    3 * s ^ 2 * φ (s • r) + s ^ 3 * fderiv ℝ φ (s • r) r
  have hG (s : ℝ) : Continuous (G s) := by
    unfold G
    fun_prop
  have hD : Continuous (fun z : ℝ × Vec3 => D z.1 z.2) := by
    unfold D
    fun_prop
  have hDt : Continuous (D t) := by
    unfold D
    fun_prop
  have hgi : Integrable (fun r => G t r • f r) volume := by
    apply compact_pairing_integrable f hf K hK _ (hG t)
    intro r hr
    simp [G, (hz t htI r hr).1]
  have hi : Integrable (K.indicator (fun r => ‖f r‖)) volume := by
    apply (integrable_indicator_iff hK.measurableSet).mpr
    exact ((hf.locallyIntegrable (by norm_num)).integrableOn_isCompact hK).norm
  have hIK : IsCompact (I ×ˢ K) := isCompact_Icc.prod hK
  obtain ⟨C, hC⟩ := hIK.exists_bound_of_continuousOn hD.continuousOn
  have hb : ∀ᵐ r : Vec3 ∂volume, ∀ s ∈ I,
      ‖D s r • f r‖ ≤ C * K.indicator (fun x => ‖f x‖) r := by
    filter_upwards with r
    intro s hs
    by_cases hr : r ∈ K
    · rw [norm_smul, Set.indicator_of_mem hr]
      exact mul_le_mul_of_nonneg_right (hC (s, r) ⟨hs, hr⟩) (norm_nonneg _)
    · obtain ⟨h₁, h₂⟩ := hz s hs r hr
      simp [D, h₁, h₂, Set.indicator_of_notMem hr]
  have hder (s : ℝ) (r : Vec3) :
      HasDerivAt (fun x : ℝ => G x r • f r) (D s r • f r) s := by
    have hl : HasDerivAt (fun x : ℝ => x • r) r s := by
      simpa using (hasDerivAt_id' s).smul_const r
    have hp := (hφ.differentiable (by simp) (s • r)).hasFDerivAt.comp_hasDerivAt s hl
    have hx := (((hasDerivAt_id' s).pow 3).mul hp).smul_const (f r)
    simpa [G, D, Function.comp_def] using hx
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s r => G s r • f r) (F' := fun s r => D s r • f r)
    (μ := (volume : Measure Vec3)) hI
    (Eventually.of_forall fun s =>
      (hG s).aestronglyMeasurable.smul hf.aestronglyMeasurable)
    hgi (hDt.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    hb (hi.const_mul C) (Eventually.of_forall fun r s _ => hder s r)
  have hiW (j : Fin 3) :
      Integrable (fun r => dilationTerm φ t j r • f r) volume := by
    apply compact_pairing_integrable f hf K hK
    · unfold dilationTerm
      fun_prop
    · intro r hr
      obtain ⟨h₁, h₂⟩ := hz t htI r hr
      simp [dilationTerm, h₁, h₂]
  have hzW (j : Fin 3) :
      (∫ r : Vec3, dilationTerm φ t j r • f r) = 0 :=
    weak_dilation_term f hw φ hφ t K hK (fun r hr => (hz t htI r hr).1) j
  have he :
      (fun r => D t r • f r) =
        fun r => (t ^ 2 : ℝ) •
          (dilationTerm φ t 0 r • f r + dilationTerm φ t 1 r • f r +
            dilationTerm φ t 2 r • f r) := by
    funext r
    rw [← add_smul, ← add_smul, smul_smul]
    exact congrArg (fun a : ℝ => a • f r) (dilation_term_sum φ t r)
  have hiW01 : Integrable (fun r : Vec3 =>
      dilationTerm φ t 0 r • f r + dilationTerm φ t 1 r • f r) volume :=
    (hiW 0).add (hiW 1)
  have hzD : (∫ r : Vec3, D t r • f r) = 0 := by
    rw [he, integral_smul, integral_add hiW01 (hiW 2),
      integral_add (hiW 0) (hiW 1), hzW, hzW, hzW]
    simp
  have hd' := hd.2
  rw [hzD] at hd'
  exact hd'

private lemma weak_dilation_invariance (f : Vec3 → ℂ)
    (hf : MemLp f 2 volume)
    (hw : ∀ j : Fin 3, ∀ φ : Vec3 → ℂ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∫ r : Vec3, f r * fderiv ℝ φ r (EuclideanSpace.single j 1)) = 0)
    (φ : Vec3 → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (t : ℝ) (ht : 0 < t) :
    (∫ r : Vec3, (t ^ 3 : ℝ) • (φ (t • r) • f r)) =
      ∫ r : Vec3, φ r • f r := by
  let H : ℝ → ℂ := fun s => ∫ r : Vec3, (s ^ 3 * φ (s • r)) • f r
  have hd (x : ℝ) : HasDerivAt (fun y => H (Real.exp y)) 0 x := by
    have he : HasDerivAt H 0 (Real.exp x) :=
      weak_dilation_deriv f hf hw φ hφ hc _ (Real.exp_pos x)
    simpa only [Function.comp_def, smul_zero] using
      he.scomp x (Real.hasDerivAt_exp x)
  have he := is_const_of_deriv_eq_zero
    (f := fun x => H (Real.exp x))
    (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) (Real.log t) 0
  simpa only [H, Real.exp_log ht, Real.exp_zero, one_pow, one_smul, one_mul,
    smul_smul] using he

private lemma dilation_pairing_bound (f : Vec3 → ℂ)
    (hf : MemLp f 2 volume) (φ : Vec3 → ℝ)
    (hφ : Integrable (fun r => φ r ^ 2) volume)
    (hn : (∫ r : Vec3, φ r ^ 2) ≠ 0)
    (t : ℝ) (ht : 0 < t) :
    ‖∫ r : Vec3, (t ^ 3 : ℝ) • (φ (t • r) • f r)‖ ≤
      t ^ 2 * (∫ r : Vec3, ‖f r‖ ^ 2) + t * (∫ r : Vec3, φ r ^ 2) := by
  have hi := integrable_norm_sq_three hf
  have hd := dilate_integral ht (fun r : Vec3 => φ r ^ 2)
  rw [smul_eq_mul] at hd
  have hj : Integrable (fun r : Vec3 => φ (t • r) ^ 2) volume := by
    by_contra h
    rw [integral_undef h] at hd
    exact (mul_ne_zero (by positivity) hn) hd.symm
  have hb (x y : ℝ) :
      t ^ 3 * (x * y) ≤ t ^ 2 * y ^ 2 + t ^ 4 * x ^ 2 := by
    nlinarith only [sq_nonneg (t * y - t ^ 2 * x),
      sq_nonneg (t * y), sq_nonneg (t ^ 2 * x)]
  have hm : Integrable (fun r : Vec3 =>
      t ^ 2 * ‖f r‖ ^ 2 + t ^ 4 * φ (t • r) ^ 2) volume :=
    (hi.const_mul _).add (hj.const_mul _)
  calc
    _ ≤ ∫ r : Vec3, t ^ 2 * ‖f r‖ ^ 2 + t ^ 4 * φ (t • r) ^ 2 := by
      apply norm_integral_le_of_norm_le hm
      filter_upwards with r
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos ht 3)]
      simpa only [sq_abs] using hb |φ (t • r)| ‖f r‖
    _ = _ := by
      rw [integral_add (hi.const_mul _) (hj.const_mul _),
        integral_const_mul, integral_const_mul, hd]
      field_simp <;> ring

private lemma weak_constant_L2_zero (f : Vec3 → ℂ)
    (hf : MemLp f 2 volume)
    (hw : ∀ j : Fin 3, ∀ φ : Vec3 → ℂ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∫ r : Vec3, f r * fderiv ℝ φ r (EuclideanSpace.single j 1)) = 0) :
    f =ᵐ[volume] 0 := by
  have hloc : LocallyIntegrable f volume := hf.locallyIntegrable (by norm_num)
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
  intro φ hφ hc
  have hc₂ : HasCompactSupport (fun r : Vec3 => φ r ^ 2) := by
    simpa [HasCompactSupport, tsupport, Function.support] using hc
  have hi : Integrable (fun r : Vec3 => φ r ^ 2) volume :=
    (hφ.continuous.pow 2).integrable_of_hasCompactSupport hc₂
  by_cases hn : (∫ r : Vec3, φ r ^ 2) = 0
  · have hz := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun r => sq_nonneg (φ r)) hi).mp hn
    have he : (fun r : Vec3 => φ r • f r) =ᵐ[volume] 0 := by
      filter_upwards [hz] with r hr
      have h : φ r = 0 := by simpa using hr
      simp [h]
    rw [integral_congr_ae he]
    simp
  let M := ∫ r : Vec3, ‖f r‖ ^ 2
  let N := ∫ r : Vec3, φ r ^ 2
  have hlim : Tendsto (fun t : ℝ => t ^ 2 * M + t * N) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => t ^ 2 * M + t * N) (𝓝[>] 0)
        (𝓝 ((0 : ℝ) ^ 2 * M + 0 * N)) :=
      (show Continuous (fun t : ℝ => t ^ 2 * M + t * N) by fun_prop).continuousWithinAt
    simpa using h
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  rw [← weak_dilation_invariance f hf hw φ (hφ.of_le (by simp)) hc t ht]
  exact dilation_pairing_bound f hf φ hi hn t ht

private lemma grad_ae_zero_of_full_zero (ψ : H1State3D)
    (hz : gradFullNormSq ψ = 0) (j : Fin 3) :
    (fun r => ψ.grad r j) =ᵐ[volume] 0 := by
  have h0 := gradNormSq_nonneg ψ 0
  have h1 := gradNormSq_nonneg ψ 1
  have h2 := gradNormSq_nonneg ψ 2
  unfold gradFullNormSq at hz
  have hj : gradNormSq ψ j = 0 := by
    fin_cases j
    · change gradNormSq ψ 0 = 0
      linarith
    · change gradNormSq ψ 1 = 0
      linarith
    · change gradNormSq ψ 2 = 0
      linarith
  have hi : Integrable (fun r => ‖ψ.grad r j‖ ^ 2) volume :=
    integrable_norm_sq_three (ψ.memLp_grad j)
  have he : (fun r => ‖ψ.grad r j‖ ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun r => sq_nonneg ‖ψ.grad r j‖) hi).mp hj
  filter_upwards [he] with r hr
  simpa using hr

/-- Every nonzero `ψ : H1State3D` (`0 < mass ψ`) has strictly positive gradient norm
`0 < gradFullNormSq ψ` (from `IsWeakPartialDeriv` + `L²` integrability via translation invariance). -/
theorem gradFullNormSq_pos_of_mass_pos {ψ : H1State3D} (hm : 0 < mass ψ) :
    0 < gradFullNormSq ψ := by
  by_contra hn
  have hz := le_antisymm (not_lt.mp hn) (gradFullNormSq_nonneg ψ)
  have hw : ∀ j : Fin 3, ∀ φ : Vec3 → ℂ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∫ r : Vec3, ψ.psi r * fderiv ℝ φ r (EuclideanSpace.single j 1)) = 0 := by
    intro j φ hφ hc
    rw [ψ.weakDeriv j φ hφ hc]
    have he : (fun r => ψ.grad r j * φ r) =ᵐ[volume] 0 := by
      filter_upwards [grad_ae_zero_of_full_zero ψ hz j] with r hr
      change ψ.grad r j = 0 at hr
      simp [hr]
    rw [integral_congr_ae he]
    simp
  have hψ := weak_constant_L2_zero ψ.psi ψ.memLp_psi hw
  have hρ : rho ψ =ᵐ[volume] 0 := by
    filter_upwards [hψ] with r hr
    change ψ.psi r = 0 at hr
    simp [rho, rhoFun, hr]
  have hm0 : mass ψ = 0 := by
    change (∫ r : Vec3, rho ψ r) = 0
    rw [integral_congr_ae hρ]
    simp
  exact hm.ne' hm0

/-- Every nonzero `ψ : H1State3D` has strictly positive kinetic energy. -/
theorem kinetic_pos_of_mass_pos (P : PhysicalParams) {ψ : H1State3D} (hm : 0 < mass ψ) :
    0 < kinetic P ψ := by
  have hT : kinetic P ψ = (P.hbar ^ 2 / (2 * P.mass)) * gradFullNormSq ψ := by
    unfold kinetic kineticFun kineticPerpFun kineticZFun kineticJFun gradFullNormSq gradNormSq
    ring
  rw [hT]
  exact mul_pos (div_pos (pow_pos P.hhbar 2) (mul_pos zero_lt_two P.hmass))
    (gradFullNormSq_pos_of_mass_pos hm)

private lemma ae_coordinate_ne_zero (j : Fin 3) :
    ∀ᵐ k : Vec3 ∂volume, k j ≠ 0 := by
  let p : Vec3 →ₗ[ℝ] ℝ :=
    { toFun := fun k => k j
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hp : LinearMap.ker p ≠ ⊤ := by
    intro he
    have hm : (EuclideanSpace.single j (1 : ℝ) : Vec3) ∈ LinearMap.ker p := by
      rw [he]
      exact Submodule.mem_top
    rw [LinearMap.mem_ker] at hm
    change (EuclideanSpace.single j (1 : ℝ) : Vec3) j = 0 at hm
    simp at hm
  have hnull : volume (LinearMap.ker p : Set Vec3) = 0 := by
    apply Measure.addHaar_submodule
    exact hp
  rw [ae_iff]
  simp only [not_not]
  exact hnull

/-- `0 < kHatPerpSq k * kHatZSq k` almost everywhere on `ℝ³`. -/
theorem ae_kHatPerpSq_mul_kHatZSq_pos :
    ∀ᵐ k : Vec3 ∂volume, 0 < kHatPerpSq k * kHatZSq k := by
  filter_upwards [ae_coordinate_ne_zero 0, ae_coordinate_ne_zero 2] with k hx hz
  have hperp : 0 < rPerpSq k := by
    unfold rPerpSq
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
  have hr : 0 < rSq k := by
    rw [rSq_eq_rPerpSq_add]
    exact add_pos_of_pos_of_nonneg hperp (sq_nonneg _)
  unfold kHatPerpSq kHatZSq
  rw [if_neg hr.ne', if_neg hr.ne']
  exact mul_pos (div_pos hperp hr) (div_pos (sq_pos_of_ne_zero hz) hr)

private lemma kHatZSq_div (k : Vec3) :
    kHatZSq k = (k 2) ^ 2 / rSq k := by
  unfold kHatZSq
  split
  · rename_i h
    simp [h]
  · rfl

private lemma measurable_kHatZSq : Measurable kHatZSq := by
  rw [show kHatZSq = fun k : Vec3 => (k 2) ^ 2 / rSq k from funext kHatZSq_div]
  unfold rSq
  fun_prop

private lemma ae_kHatZSq_bounds :
    ∀ᵐ k : Vec3 ∂volume, 0 < kHatZSq k ∧ kHatZSq k < 1 := by
  filter_upwards [ae_kHatPerpSq_mul_kHatZSq_pos] with k h
  have hk : k ≠ 0 := by
    rintro rfl
    simp [kHatZSq, rSq] at h
  rw [kHatPerpSq_eq_one_sub hk] at h
  constructor
  · by_contra hn
    have hz := le_antisymm (not_lt.mp hn) (kHatZSq_nonneg k)
    simp [hz] at h
  · by_contra hn
    have hz := le_antisymm (kHatZSq_le_one k) (not_lt.mp hn)
    simp [hz] at h

private lemma integral_weight_pos {f w : Vec3 → ℝ}
    (hf : Integrable f volume) (hf0 : ∀ k, 0 ≤ f k)
    (hp : 0 < ∫ k, f k)
    (hw : Measurable w) (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∀ k, w k ≤ 1)
    (hwpos : ∀ᵐ k ∂volume, 0 < w k) :
    Integrable (fun k => w k * f k) volume ∧
      0 < ∫ k, w k * f k := by
  have hi : Integrable (fun k => w k * f k) volume := by
    refine hf.mono' (hw.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
    filter_upwards with k
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw0 k) (hf0 k))]
    exact mul_le_of_le_one_left (hf0 k) (hw1 k)
  have hn : ∀ᵐ k ∂volume, 0 ≤ w k * f k :=
    Eventually.of_forall fun k => mul_nonneg (hw0 k) (hf0 k)
  refine ⟨hi, lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_⟩
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp he.symm
  have hzero : f =ᵐ[volume] 0 := by
    filter_upwards [hz, hwpos] with k hk hkw
    change w k * f k = 0 at hk
    exact (mul_eq_zero.mp hk).resolve_left hkw.ne'
  rw [integral_congr_ae hzero] at hp
  simp at hp

/-- Every nonzero `ψ : H1State3D` has `0 < axialSpectralFraction ψ < 1`. -/
theorem axialSpectralFraction_mem_Ioo {ψ : H1State3D} (hm : 0 < mass ψ) :
    0 < axialSpectralFraction ψ ∧ axialSpectralFraction ψ < 1 := by
  obtain ⟨hi, he⟩ := plancherel3_rho ψ
  let f : Vec3 → ℝ := fun k => ‖rhoHat ψ k‖ ^ 2
  have hf : ∀ k, 0 ≤ f k := fun k => sq_nonneg _
  have hr := rhoL2Sq_pos_of_mass_pos hm
  have hd : 0 < (2 * Real.pi) ^ 3 := by positivity
  have hp : 0 < ∫ k, f k := by
    have hq : 0 < (∫ k, f k) / (2 * Real.pi) ^ 3 := by
      rw [he]
      exact hr
    exact (div_pos_iff_of_pos_right hd).mp hq
  obtain ⟨hiw, hw⟩ := integral_weight_pos (f := f) hi hf hp
    measurable_kHatZSq kHatZSq_nonneg kHatZSq_le_one
    (ae_kHatZSq_bounds.mono fun _ h => h.1)
  obtain ⟨_, hc⟩ := integral_weight_pos (f := f) (w := fun k => 1 - kHatZSq k)
    hi hf hp (measurable_const.sub measurable_kHatZSq)
    (fun k => sub_nonneg.mpr (kHatZSq_le_one k))
    (fun k => sub_le_self _ (kHatZSq_nonneg k))
    (ae_kHatZSq_bounds.mono fun _ h => sub_pos.mpr h.2)
  have hlt : (∫ k, kHatZSq k * f k) < ∫ k, f k := by
    have heq : (fun k => (1 - kHatZSq k) * f k) =
        (fun k => f k - kHatZSq k * f k) := by
      funext k
      ring
    rw [heq, integral_sub hi hiw] at hc
    exact sub_pos.mp hc
  unfold axialSpectralFraction
  constructor
  · exact div_pos (div_pos hw hd) hr
  · rw [div_lt_one hr, ← he]
    exact (div_lt_div_iff_of_pos_right hd).mpr hlt

private lemma sq_half_rpow {l : ℝ} (hl : 0 < l) (n : ℕ) :
    (l ^ ((n : ℝ) / 2)) ^ 2 = l ^ n := by
  rw [← Real.rpow_mul_natCast hl.le]
  rw [show (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = (n : ℝ) by norm_num <;> ring]
  exact Real.rpow_natCast l n

private lemma iso_rho {l : ℝ} (hl : 0 < l) (p : Vec3 → ℂ) (r : Vec3) :
    rhoFun (isoScaleFun l p) r = l ^ 3 * rhoFun p (l • r) := by
  have he : (l ^ ((3 : ℝ) / 2)) ^ 2 = l ^ 3 := by
    simpa using sq_half_rpow hl 3
  simp only [rhoFun, isoScaleFun, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, he]

private lemma iso_grad {l : ℝ} (hl : 0 < l)
    (g : Vec3 → Fin 3 → ℂ) (j : Fin 3) :
    gradNormSqFun (isoScaleGrad l g) j = l ^ 2 * gradNormSqFun g j := by
  have he : (l ^ ((5 : ℝ) / 2)) ^ 2 = l ^ 5 := by
    simpa using sq_half_rpow hl 5
  unfold gradNormSqFun
  apply dilate_integral_real hl
  intro r
  simp only [isoScaleGrad, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, he]
  ring

private lemma iso_moment {l : ℝ} (hl : 0 < l) (p : Vec3 → ℂ)
    (w : Vec3 → ℝ) (hw : ∀ r, w (l • r) = l ^ 2 * w r) :
    (∫ r : Vec3, w r * rhoFun (isoScaleFun l p) r) =
      (l ^ 2)⁻¹ * (∫ r : Vec3, w r * rhoFun p r) := by
  apply dilate_integral_real hl
  intro r
  rw [iso_rho hl, hw]
  field_simp

private lemma iso_rho_sq {l : ℝ} (hl : 0 < l) (p : Vec3 → ℂ) :
    rhoL2SqFun (isoScaleFun l p) = l ^ 3 * rhoL2SqFun p := by
  unfold rhoL2SqFun
  apply dilate_integral_real hl
  intro r
  rw [iso_rho hl]
  ring

private lemma rpow_mul_pos_left {a : ℝ} (ha : 0 < a) (b t : ℝ) :
    (a * b) ^ t = a ^ t * b ^ t := by
  rcases le_or_gt 0 b with hb | hb
  · exact Real.mul_rpow ha.le hb
  · rw [Real.rpow_def_of_neg (mul_neg_of_pos_of_neg ha hb),
      Real.rpow_def_of_pos ha, Real.rpow_def_of_neg hb,
      Real.log_mul ha.ne' hb.ne, add_mul, Real.exp_add]
    ring

private lemma iso_five_halves {l : ℝ} (hl : 0 < l)
    (f g : Vec3 → ℝ) (h : ∀ r, f r = l ^ 3 * g (l • r)) :
    (∫ r, (f r) ^ ((5 : ℝ) / 2)) =
      l ^ ((9 : ℝ) / 2) * (∫ r, (g r) ^ ((5 : ℝ) / 2)) := by
  have he : (l ^ 3) ^ ((5 : ℝ) / 2) = l ^ ((9 : ℝ) / 2) * l ^ 3 := by
    rw [← Real.rpow_natCast l 3, ← Real.rpow_mul hl.le, ← Real.rpow_add hl]
    congr 1
    norm_num
  apply dilate_integral_real hl
  intro r
  rw [h, rpow_mul_pos_left (pow_pos hl 3), he]

private lemma iso_lhy {l : ℝ} (hl : 0 < l) (p : Vec3 → ℂ) :
    lhyIntegralFun (isoScaleFun l p) = l ^ ((9 : ℝ) / 2) * lhyIntegralFun p := by
  unfold lhyIntegralFun
  exact iso_five_halves hl _ _ (iso_rho hl p)

private lemma iso_hat {l : ℝ} (hl : 0 < l) (p : Vec3 → ℂ) (k : Vec3) :
    rhoHatFun (isoScaleFun l p) (l • k) = rhoHatFun p k := by
  let f : Vec3 → ℂ := fun r =>
    Complex.exp (-Complex.I * ((inner ℝ k r : ℝ) : ℂ)) * (rhoFun p r : ℂ)
  have he (r : Vec3) :
      Complex.exp (-Complex.I * ((inner ℝ (l • k) r : ℝ) : ℂ)) *
          (rhoFun (isoScaleFun l p) r : ℂ) =
        (l ^ 3 : ℝ) • f (l • r) := by
    have hi : inner ℝ (l • k) r = inner ℝ k (l • r) := by
      rw [real_inner_smul_left, inner_smul_right]
    rw [hi, iso_rho hl]
    simp only [f, Complex.real_smul, Complex.ofReal_mul]
    ring
  unfold rhoHatFun fourier3
  simp only [he]
  rw [integral_smul, dilate_integral hl f, smul_smul,
    mul_inv_cancel₀ (pow_ne_zero 3 hl.ne'), one_smul]

private lemma kHatZSq_smul {l : ℝ} (hl : 0 < l) (k : Vec3) :
    kHatZSq (l • k) = kHatZSq k := by
  have hr : rSq (l • k) = l ^ 2 * rSq k := by
    simp [rSq, mul_pow]
    ring
  rw [kHatZSq_div, kHatZSq_div, hr]
  have hc : (l • k) 2 = l * k 2 := rfl
  rw [hc, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hl.ne')]

private lemma iso_spectrum {l : ℝ} (hl : 0 < l)
    (p q : Vec3 → ℂ) (w : ℝ → ℂ → ℂ → ℝ) :
    (∫ k : Vec3, w (kHatZSq k)
      (rhoHatFun (isoScaleFun l p) k) (rhoHatFun (isoScaleFun l q) k)) =
    l ^ 3 * (∫ k : Vec3, w (kHatZSq k) (rhoHatFun p k) (rhoHatFun q k)) := by
  apply dilate_integral_freq hl
  intro k
  rw [kHatZSq_smul hl, iso_hat hl, iso_hat hl]

private lemma iso_binary_kinetic {l : ℝ} (hl : 0 < l) (B : BinaryParams)
    (g₁ g₂ : Vec3 → Fin 3 → ℂ) :
    binaryKineticFun B (isoScaleGrad l g₁) (isoScaleGrad l g₂) =
      l ^ 2 * binaryKineticFun B g₁ g₂ := by
  unfold binaryKineticFun
  simp only [iso_grad hl]
  ring

private lemma iso_binary_contact {l : ℝ} (hl : 0 < l) (B : BinaryParams)
    (p q : Vec3 → ℂ) :
    binaryContactIntFun B (isoScaleFun l p) (isoScaleFun l q) =
      l ^ 3 * binaryContactIntFun B p q := by
  unfold binaryContactIntFun
  apply dilate_integral_real hl
  intro r
  rw [iso_rho hl, iso_rho hl]
  ring

private lemma iso_binary_lhy {l : ℝ} (hl : 0 < l) (B : BinaryParams)
    (p q : Vec3 → ℂ) :
    binaryPetrovLHYFun B (isoScaleFun l p) (isoScaleFun l q) =
      l ^ ((9 : ℝ) / 2) * binaryPetrovLHYFun B p q := by
  have he := iso_five_halves hl
    (fun r => B.g11 * rhoFun (isoScaleFun l p) r +
      B.g22 * rhoFun (isoScaleFun l q) r)
    (fun r => B.g11 * rhoFun p r + B.g22 * rhoFun q r)
    (by
      intro r
      rw [iso_rho hl, iso_rho hl]
      ring)
  unfold binaryPetrovLHYFun
  rw [he]
  ring

private lemma iso_binary_dipolar {l : ℝ} (hl : 0 < l) (B : BinaryParams)
    (p q : Vec3 → ℂ) :
    binaryDipolarIntFun B (isoScaleFun l p) (isoScaleFun l q) =
      l ^ 3 * binaryDipolarIntFun B p q := by
  have he := iso_spectrum hl p q
    (fun t u v =>
      (B.g11 + (t - 1 / 3) * B.d1 ^ 2) * ‖u‖ ^ 2 +
      2 * (B.g12 + (t - 1 / 3) * B.d1 * B.d2) * (u * star v).re +
      (B.g22 + (t - 1 / 3) * B.d2 ^ 2) * ‖v‖ ^ 2)
  unfold binaryDipolarIntFun
  rw [he]
  ring

private noncomputable def block3 (a b c d e : ℝ) : Vec3 →ₗ[ℝ] Vec3 where
  toFun r := WithLp.toLp 2 ![a * r 0 + b * r 2, c * r 1, d * r 0 + e * r 2]
  map_add' := by
    intro x y
    apply PiLp.ext
    intro i
    fin_cases i <;> simp <;> ring
  map_smul' := by
    intro t x
    apply PiLp.ext
    intro i
    fin_cases i <;> simp <;> ring

private lemma block3_det (a b c d e : ℝ) :
    LinearMap.det (block3 a b c d e) = c * (a * e - b * d) := by
  let B : OrthonormalBasis (Fin 3) ℝ Vec3 := EuclideanSpace.basisFun _ _
  have hb (i : Fin 3) : B.toBasis i = EuclideanSpace.single i 1 := by
    simp [B]
  have hr (v : Vec3) (i : Fin 3) : B.toBasis.repr v i = v i := by
    simp [B]
  rw [← LinearMap.det_toMatrix B.toBasis, Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, hr, hb]
  simp [block3] <;> ring

private lemma block3_transpose (a b c d e : ℝ) (k r : Vec3) :
    inner ℝ (block3 a d c b e k) r = inner ℝ k (block3 a b c d e r) := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, block3, RCLike.inner_apply] <;> ring

private lemma unit_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : Vec3 →ₗ[ℝ] Vec3) (hA : LinearMap.det A = 1) (f : Vec3 → F) :
    (∫ r : Vec3, f (A r)) = ∫ r : Vec3, f r := by
  have hn : LinearMap.det A ≠ 0 := by rw [hA]; exact one_ne_zero
  rw [integral_comp_linearMap_vec3 A hn f, hA]
  simp

private lemma unit_local (P : PhysicalParams) (ψ : H1State3D)
    (A : Vec3 →ₗ[ℝ] Vec3) (hA : LinearMap.det A = 1) :
    contactEnergyFun P (fun r => ψ.psi (A r)) = contactEnergy P ψ ∧
    lhyEnergyFun P (fun r => ψ.psi (A r)) = lhyEnergy P ψ := by
  constructor
  · unfold contactEnergyFun contactEnergy rhoL2SqFun
    congr 1
    exact unit_integral A hA (fun r => (rhoFun ψ.psi r) ^ 2)
  · unfold lhyEnergyFun lhyEnergy lhyIntegralFun
    congr 1
    exact unit_integral A hA (fun r => (rhoFun ψ.psi r) ^ ((5 : ℝ) / 2))

private lemma unit_hat (ψ : H1State3D) (A D : Vec3 →ₗ[ℝ] Vec3)
    (hA : LinearMap.det A = 1)
    (hp : ∀ k r, inner ℝ (D k) r = inner ℝ k (A r)) (k : Vec3) :
    rhoHatFun (fun r => ψ.psi (A r)) (D k) = rhoHat ψ k := by
  unfold rhoHat rhoHatFun fourier3
  simp only [hp]
  exact unit_integral A hA (fun r =>
    Complex.exp (-Complex.I * ((inner ℝ k r : ℝ) : ℂ)) * (rhoFun ψ.psi r : ℂ))

private lemma unit_spectrum (ψ : H1State3D) (A D : Vec3 →ₗ[ℝ] Vec3)
    (hA : LinearMap.det A = 1) (hD : LinearMap.det D = 1)
    (hp : ∀ k r, inner ℝ (D k) r = inner ℝ k (A r)) :
    (∫ k : Vec3, (kHatZSq k - 1 / 3) *
      ‖rhoHatFun (fun r => ψ.psi (A r)) k‖ ^ 2) =
    (∫ k : Vec3, (kHatZSq (D k) - 1 / 3) * ‖rhoHat ψ k‖ ^ 2) := by
  let f : Vec3 → ℝ := fun k =>
    (kHatZSq k - 1 / 3) * ‖rhoHatFun (fun r => ψ.psi (A r)) k‖ ^ 2
  calc
    _ = ∫ k : Vec3, f (D k) := (unit_integral D hD f).symm
    _ = _ := by simp only [f, unit_hat ψ A D hA hp]

private noncomputable def backTrap (P : PhysicalParams) (V : TrapParams)
    (ψ : H1State3D) (S : Vec3 → Vec3) : ℝ :=
  (P.mass / 2) *
      (∫ r : Vec3, (V.omegaX ^ 2 * (S r 0) ^ 2 + V.omegaY ^ 2 * (S r 1) ^ 2) *
        rho ψ r) +
    (P.mass / 2) * V.omegaZ ^ 2 *
      (∫ r : Vec3, (S r 2) ^ 2 * rho ψ r)

private lemma unit_trap (P : PhysicalParams) (V : TrapParams) (ψ : H1State3D)
    (A : Vec3 →ₗ[ℝ] Vec3) (S : Vec3 → Vec3)
    (hA : LinearMap.det A = 1) (hS : ∀ r, S (A r) = r) :
    trapEnergyFun P V (fun r => ψ.psi (A r)) = backTrap P V ψ S := by
  have hw (w : Vec3 → ℝ) :
      (∫ r : Vec3, w r * rhoFun (fun x => ψ.psi (A x)) r) =
        ∫ r : Vec3, w (S r) * rho ψ r := by
    have he := unit_integral A hA (fun r => w (S r) * rho ψ r)
    simp only [hS] at he
    exact he
  unfold trapEnergyFun trapPerpFun trapZFun backTrap
  rw [hw (fun r => V.omegaX ^ 2 * (r 0) ^ 2 + V.omegaY ^ 2 * (r 1) ^ 2),
    hw (fun r => (r 2) ^ 2)]

private lemma unit_kinetic (P : PhysicalParams) (A : Vec3 →ₗ[ℝ] Vec3)
    (hA : LinearMap.det A = 1) (g : Vec3 → Fin 3 → ℂ) :
    kineticFun P (fun r => g (A r)) = kineticFun P g := by
  have hj (j : Fin 3) :
      gradNormSqFun (fun r => g (A r)) j = gradNormSqFun g j :=
    unit_integral A hA (fun r => ‖g r j‖ ^ 2)
  unfold kineticFun kineticPerpFun kineticZFun kineticJFun
  simp only [hj]

private lemma unit_energy (P : PhysicalParams) (V : TrapParams) (ψ : H1State3D)
    (A D : Vec3 →ₗ[ℝ] Vec3) (S : Vec3 → Vec3)
    (hA : LinearMap.det A = 1) (hD : LinearMap.det D = 1)
    (hS : ∀ r, S (A r) = r)
    (hp : ∀ k r, inner ℝ (D k) r = inner ℝ k (A r))
    (g : Vec3 → Fin 3 → ℂ) :
    energyFun P V (fun r => ψ.psi (A r)) (fun r => g (A r)) =
      kineticFun P g + backTrap P V ψ S + contactEnergy P ψ + lhyEnergy P ψ +
      (P.Cdd / 2) *
        ((∫ k : Vec3, (kHatZSq (D k) - 1 / 3) * ‖rhoHat ψ k‖ ^ 2) /
          (2 * Real.pi) ^ 3) := by
  obtain ⟨hc, hl⟩ := unit_local P ψ A hA
  unfold energyFun interactionEnergyFun dipolarEnergyFun
  rw [unit_kinetic P A hA g, unit_trap P V ψ A S hA hS, hc, hl,
    unit_spectrum ψ A D hA hD hp]
  ring

private lemma scaled_grad_norm (g : Vec3 → ℂ) (a : ℝ) :
    (∫ r : Vec3, ‖(a : ℂ) * g r‖ ^ 2) =
      a ^ 2 * (∫ r : Vec3, ‖g r‖ ^ 2) := by
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  exact integral_const_mul _ _

private lemma shear_weight {σ : ℝ} (hσ : 0 < σ) (k : Vec3) :
    kHatZSq (block3 (Real.sqrt σ)⁻¹ 0 (Real.sqrt σ)⁻¹ 0 σ k) =
      σ ^ 3 * kHatZSq k / (1 - kHatZSq k + σ ^ 3 * kHatZSq k) := by
  let A := block3 (Real.sqrt σ)⁻¹ 0 (Real.sqrt σ)⁻¹ 0 σ
  have hs : 0 < Real.sqrt σ := Real.sqrt_pos.2 hσ
  have hs2 := Real.sq_sqrt hσ.le
  by_cases hk : k = 0
  · subst k
    simp [kHatZSq, rSq]
  have hr := rSq_pos_of_ne_zero hk
  have hrA : rSq (A k) * σ = rPerpSq k + σ ^ 3 * (k 2) ^ 2 := by
    simp [A, block3, rSq, rPerpSq, mul_pow, inv_pow, hs2]
    field_simp <;> ring
  have hd : 0 < rPerpSq k + σ ^ 3 * (k 2) ^ 2 := by
    rcases (rPerpSq_nonneg k).eq_or_lt with hp | hp
    · have hz : 0 < (k 2) ^ 2 := by
        rw [rSq_eq_rPerpSq_add] at hr
        linarith
      exact add_pos_of_nonneg_of_pos (rPerpSq_nonneg k)
        (mul_pos (pow_pos hσ 3) hz)
    · exact add_pos_of_pos_of_nonneg hp (mul_nonneg (pow_pos hσ 3).le (sq_nonneg _))
  have ha : 0 < rSq (A k) := by
    have hx : 0 < rSq (A k) * σ := by rw [hrA]; exact hd
    exact pos_of_mul_pos_left hx hσ.le
  have he : 1 - (k 2) ^ 2 / rSq k + σ ^ 3 * ((k 2) ^ 2 / rSq k) =
      rSq (A k) * σ / rSq k := by
    rw [hrA]
    field_simp
    rw [rSq_eq_rPerpSq_add]
    ring
  have hz : A k 2 = σ * k 2 := by simp [A, block3]
  change kHatZSq (A k) = _
  simp only [kHatZSq_div]
  rw [he, hz]
  field_simp <;> ring

private lemma shear_backTrap (P : PhysicalParams) (V : TrapParams) (ψ : H1State3D)
    {σ : ℝ} (hσ : 0 < σ) :
    backTrap P V ψ (block3 (Real.sqrt σ) 0 (Real.sqrt σ) 0 σ⁻¹) =
      σ * trapPerp P V ψ + (σ ^ 2)⁻¹ * trapZ P V ψ := by
  let S := block3 (Real.sqrt σ) 0 (Real.sqrt σ) 0 σ⁻¹
  have hp :
      (∫ r : Vec3, (V.omegaX ^ 2 * (S r 0) ^ 2 + V.omegaY ^ 2 * (S r 1) ^ 2) *
        rho ψ r) =
      σ * (∫ r : Vec3, (V.omegaX ^ 2 * (r 0) ^ 2 + V.omegaY ^ 2 * (r 1) ^ 2) *
        rho ψ r) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with r
    simp [S, block3, mul_pow, Real.sq_sqrt hσ.le]
    <;> ring
  have hz :
      (∫ r : Vec3, (S r 2) ^ 2 * rho ψ r) =
        (σ ^ 2)⁻¹ * (∫ r : Vec3, (r 2) ^ 2 * rho ψ r) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with r
    simp [S, block3, mul_pow, inv_pow]
    <;> ring
  change backTrap P V ψ S = _
  unfold backTrap
  rw [hp, hz]
  unfold trapPerp trapPerpFun trapZ trapZFun rho
  ring

private noncomputable def shearGradBase (σ : ℝ) (ψ : H1State3D)
    (r : Vec3) (j : Fin 3) : ℂ :=
  if j = 2 then (σ : ℂ) * ψ.grad r 2
  else ((Real.sqrt σ)⁻¹ : ℂ) * ψ.grad r j

private lemma shear_kinetic (P : PhysicalParams) (ψ : H1State3D)
    {σ : ℝ} (hσ : 0 < σ) :
    kineticFun P (shearGradBase σ ψ) =
      σ⁻¹ * kineticPerp P ψ + σ ^ 2 * kineticZ P ψ := by
  have h0 : gradNormSqFun (shearGradBase σ ψ) 0 = σ⁻¹ * gradNormSqFun ψ.grad 0 := by
    unfold gradNormSqFun
    simpa [shearGradBase, inv_pow, Real.sq_sqrt hσ.le] using
      scaled_grad_norm (fun r => ψ.grad r 0) (Real.sqrt σ)⁻¹
  have h1 : gradNormSqFun (shearGradBase σ ψ) 1 = σ⁻¹ * gradNormSqFun ψ.grad 1 := by
    unfold gradNormSqFun
    simpa [shearGradBase, inv_pow, Real.sq_sqrt hσ.le] using
      scaled_grad_norm (fun r => ψ.grad r 1) (Real.sqrt σ)⁻¹
  have h2 : gradNormSqFun (shearGradBase σ ψ) 2 = σ ^ 2 * gradNormSqFun ψ.grad 2 := by
    unfold gradNormSqFun
    simpa [shearGradBase] using scaled_grad_norm (fun r => ψ.grad r 2) σ
  unfold kineticFun kineticPerp kineticZ kineticPerpFun kineticZFun kineticJFun
  rw [h0, h1, h2]
  ring

/-- Exact closed-form energy along volume-preserving shear `σ ↦ E[ψ_σ]` (`σ > 0`, Lemma 0(b)). -/
theorem shearEnergy_explicit (P : PhysicalParams) (V : TrapParams) (ψ : H1State3D)
    (hE : InEnergySpace V ψ) {σ : ℝ} (hσ : 0 < σ) :
    shearEnergy P V ψ σ =
      σ⁻¹ * kineticPerp P ψ + σ ^ 2 * kineticZ P ψ +
      σ * trapPerp P V ψ + (σ ^ 2)⁻¹ * trapZ P V ψ +
      contactEnergy P ψ + lhyEnergy P ψ +
      (P.Cdd / 2) *
        ((∫ q : Vec3, (σ ^ 3 * kHatZSq q / (1 - kHatZSq q + σ ^ 3 * kHatZSq q) - 1 / 3) *
          ‖rhoHat ψ q‖ ^ 2) / (2 * Real.pi) ^ 3) := by
  let A := block3 (Real.sqrt σ)⁻¹ 0 (Real.sqrt σ)⁻¹ 0 σ
  let S := block3 (Real.sqrt σ) 0 (Real.sqrt σ) 0 σ⁻¹
  have hs := Real.sqrt_pos.2 hσ
  have hA : LinearMap.det A = 1 := by
    rw [show A = block3 (Real.sqrt σ)⁻¹ 0 (Real.sqrt σ)⁻¹ 0 σ from rfl,
      block3_det]
    have he := Real.sq_sqrt hσ.le
    field_simp <;> nlinarith
  have hS (r : Vec3) : S (A r) = r := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [S, A, block3, ← mul_assoc, hs.ne', hσ.ne']
  have hAr (r : Vec3) :
      A r = WithLp.toLp 2 ![(Real.sqrt σ)⁻¹ * r 0, (Real.sqrt σ)⁻¹ * r 1, σ * r 2] := by
    simp [A, block3]
  have hf : shearScaleFun σ ψ.psi = fun r => ψ.psi (A r) := by
    funext r
    rw [hAr]
    rfl
  have hg : shearScaleGrad σ ψ.grad = fun r => shearGradBase σ ψ (A r) := by
    funext r j
    rw [hAr]
    rfl
  have ht (k r : Vec3) : inner ℝ (A k) r = inner ℝ k (A r) :=
    block3_transpose _ _ _ _ _ k r
  unfold shearEnergy
  rw [hf, hg, unit_energy P V ψ A A S hA hA hS ht,
    shear_kinetic P ψ hσ]
  have hb : backTrap P V ψ S =
      σ * trapPerp P V ψ + (σ ^ 2)⁻¹ * trapZ P V ψ :=
    shear_backTrap P V ψ hσ
  have hw (k : Vec3) : kHatZSq (A k) =
      σ ^ 3 * kHatZSq k / (1 - kHatZSq k + σ ^ 3 * kHatZSq k) :=
    shear_weight hσ k
  rw [hb]
  simp only [hw]
  ring

/-- Exact closed-form energy along mass-preserving isotropic scaling `λ ↦ E[ψ_λ]` (`λ > 0`). -/
theorem isoEnergy_explicit (P : PhysicalParams) (V : TrapParams) (ψ : H1State3D)
    (hE : InEnergySpace V ψ) {lam : ℝ} (hlam : 0 < lam) :
    isoEnergy P V ψ lam =
      lam ^ 2 * kinetic P ψ + (lam ^ 2)⁻¹ * trapEnergy P V ψ +
      lam ^ 3 * interactionEnergy P ψ + lam ^ ((9 : ℝ) / 2) * lhyEnergy P ψ := by
  have hp := iso_moment hlam ψ.psi
    (fun r => V.omegaX ^ 2 * (r 0) ^ 2 + V.omegaY ^ 2 * (r 1) ^ 2)
    (by intro r; simp [mul_pow] <;> ring)
  have hz := iso_moment hlam ψ.psi (fun r => (r 2) ^ 2)
    (by intro r; simp [mul_pow])
  have hd := iso_spectrum hlam ψ.psi ψ.psi
    (fun t u _ => (t - 1 / 3) * ‖u‖ ^ 2)
  unfold isoEnergy energyFun kinetic trapEnergy interactionEnergy lhyEnergy
    kineticFun kineticPerpFun kineticZFun kineticJFun trapEnergyFun trapPerpFun trapZFun
    interactionEnergyFun contactEnergyFun dipolarEnergyFun lhyEnergyFun
  simp only [iso_grad hlam, hp, hz, iso_rho_sq hlam, hd, iso_lhy hlam]
  ring

/-- Exact closed-form binary energy along isotropic scaling `λ ↦ E_bin[ψ1_λ, ψ2_λ]` (`λ > 0`). -/
theorem binaryIsoEnergyPetrov_explicit (B : BinaryParams) (ψ1 ψ2 : H1State3D)
    {lam : ℝ} (hlam : 0 < lam) :
    binaryIsoEnergyPetrov B ψ1 ψ2 lam =
      lam ^ 2 * binaryKinetic B ψ1 ψ2 +
      lam ^ 3 * binaryContactInt B ψ1 ψ2 +
      lam ^ ((9 : ℝ) / 2) * binaryPetrovLHY B ψ1 ψ2 := by
  unfold binaryIsoEnergyPetrov binaryEnergyPetrovFun binaryKinetic binaryContactInt
    binaryPetrovLHY
  rw [iso_binary_kinetic hlam, iso_binary_contact hlam, iso_binary_lhy hlam]

/-- Exact closed-form binary dipolar mean-field energy along isotropic scaling (`λ > 0`). -/
theorem binaryDipolarIsoMF_explicit (B : BinaryParams) (ψ1 ψ2 : H1State3D)
    {lam : ℝ} (hlam : 0 < lam) :
    binaryDipolarIsoMF B ψ1 ψ2 lam =
      lam ^ 2 * binaryKinetic B ψ1 ψ2 + lam ^ 3 * binaryDipolarInt B ψ1 ψ2 := by
  unfold binaryDipolarIsoMF binaryDipolarMFFun binaryKinetic binaryDipolarInt
  rw [iso_binary_kinetic hlam, iso_binary_dipolar hlam]

private lemma integral_three_terms (f g h : Vec3 → ℝ)
    (hf : Integrable f volume) (hg : Integrable g volume) (hh : Integrable h volume)
    (a b c : ℝ) :
    Integrable (fun r => a * f r + b * g r + c * h r) volume ∧
    (∫ r : Vec3, a * f r + b * g r + c * h r) =
      a * (∫ r, f r) + b * (∫ r, g r) + c * (∫ r, h r) := by
  have ha := hf.const_mul a
  have hb := hg.const_mul b
  have hc := hh.const_mul c
  have hab : Integrable (fun r => a * f r + b * g r) volume := ha.add hb
  refine ⟨hab.add hc, ?_⟩
  rw [integral_add hab hc, integral_add ha hb,
    integral_const_mul, integral_const_mul, integral_const_mul]

private lemma complex_mixed_square (a b : ℝ) (u v : ℂ) :
    ‖(a : ℂ) * u + (b : ℂ) * v‖ ^ 2 =
      a ^ 2 * ‖u‖ ^ 2 + b ^ 2 * ‖v‖ ^ 2 +
        (2 * a * b) * (u * star v).re := by
  simp [Complex.sq_norm, Complex.normSq_apply, Complex.star_def]
  <;> ring

private lemma integrable_cross_re (u v : Vec3 → ℂ)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    Integrable (fun r => (u r * star (v r)).re) volume := by
  have hi : Integrable (fun r => ‖u r‖ ^ 2 + ‖v r‖ ^ 2) volume :=
    (integrable_norm_sq_three hu).add (integrable_norm_sq_three hv)
  have hm : AEStronglyMeasurable (fun r => (u r * star (v r)).re) volume :=
    Complex.continuous_re.comp_aestronglyMeasurable
      (hu.aestronglyMeasurable.mul
        (continuous_star.comp_aestronglyMeasurable hv.aestronglyMeasurable))
  refine hi.mono' hm ?_
  filter_upwards with r
  rw [Real.norm_eq_abs]
  apply le_trans (Complex.abs_re_le_norm _)
  rw [norm_mul, norm_star]
  nlinarith [sq_nonneg (‖u r‖ - ‖v r‖), sq_nonneg ‖u r‖, sq_nonneg ‖v r‖]

private lemma integral_complex_mixed_square (a b : ℝ) (u v : Vec3 → ℂ)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    (∫ r : Vec3, ‖(a : ℂ) * u r + (b : ℂ) * v r‖ ^ 2) =
      a ^ 2 * (∫ r, ‖u r‖ ^ 2) + b ^ 2 * (∫ r, ‖v r‖ ^ 2) +
        (2 * a * b) * (∫ r, (u r * star (v r)).re) := by
  simp only [complex_mixed_square]
  exact (integral_three_terms _ _ _ (integrable_norm_sq_three hu)
    (integrable_norm_sq_three hv) (integrable_cross_re u v hu hv)
    (a ^ 2) (b ^ 2) (2 * a * b)).2

private noncomputable def mixedGrad (a b d : ℝ) (ψ : H1State3D)
    (r : Vec3) : Fin 3 → ℂ :=
  ![(a : ℂ) * ψ.grad r 0 + (d : ℂ) * ψ.grad r 2,
    ψ.grad r 1,
    ((-b : ℝ) : ℂ) * ψ.grad r 0 + (a : ℂ) * ψ.grad r 2]

private lemma mixed_kinetic (P : PhysicalParams) (ψ : H1State3D) (a b d : ℝ) :
    kineticFun P (mixedGrad a b d ψ) =
      kineticJ P ψ 1 + (a ^ 2 + b ^ 2) * kineticJ P ψ 0 +
      (a ^ 2 + d ^ 2) * kineticJ P ψ 2 +
      2 * a * (d - b) * (P.hbar ^ 2 / (2 * P.mass)) *
        (∫ r : Vec3, (ψ.grad r 0 * star (ψ.grad r 2)).re) := by
  have h0 :
      gradNormSqFun (mixedGrad a b d ψ) 0 =
        a ^ 2 * gradNormSqFun ψ.grad 0 + d ^ 2 * gradNormSqFun ψ.grad 2 +
          (2 * a * d) * (∫ r : Vec3, (ψ.grad r 0 * star (ψ.grad r 2)).re) :=
    integral_complex_mixed_square a d _ _ (ψ.memLp_grad 0) (ψ.memLp_grad 2)
  have h1 : gradNormSqFun (mixedGrad a b d ψ) 1 = gradNormSqFun ψ.grad 1 := rfl
  have h2 :
      gradNormSqFun (mixedGrad a b d ψ) 2 =
        (-b) ^ 2 * gradNormSqFun ψ.grad 0 + a ^ 2 * gradNormSqFun ψ.grad 2 +
          (2 * (-b) * a) * (∫ r : Vec3, (ψ.grad r 0 * star (ψ.grad r 2)).re) :=
    integral_complex_mixed_square (-b) a _ _ (ψ.memLp_grad 0) (ψ.memLp_grad 2)
  unfold kineticFun kineticPerpFun kineticZFun kineticJ kineticJFun
  rw [h0, h1, h2]
  ring

private lemma mixed_det (a b d : ℝ) (h : a ^ 2 + b * d = 1) :
    LinearMap.det (block3 a (-b) 1 d a) = 1 := by
  rw [block3_det]
  linear_combination h

private lemma mixed_inverse (a b d : ℝ) (h : a ^ 2 + b * d = 1) (r : Vec3) :
    block3 a b 1 (-d) a (block3 a (-b) 1 d a r) = r := by
  apply PiLp.ext
  intro i
  fin_cases i
  · simp [block3]
    linear_combination r 0 * h
  · simp [block3]
  · simp [block3]
    linear_combination r 2 * h

private lemma mixed_energy (P : PhysicalParams) (V : TrapParams) (ψ : H1State3D)
    (a b d : ℝ) (h : a ^ 2 + b * d = 1) :
    energyFun P V (fun r => ψ.psi (block3 a (-b) 1 d a r))
      (fun r => mixedGrad a b d ψ (block3 a (-b) 1 d a r)) =
      kineticJ P ψ 1 + (a ^ 2 + b ^ 2) * kineticJ P ψ 0 +
      (a ^ 2 + d ^ 2) * kineticJ P ψ 2 +
      2 * a * (d - b) * (P.hbar ^ 2 / (2 * P.mass)) *
        (∫ r : Vec3, (ψ.grad r 0 * star (ψ.grad r 2)).re) +
      backTrap P V ψ (block3 a b 1 (-d) a) +
      contactEnergy P ψ + lhyEnergy P ψ +
      (P.Cdd / 2) *
        ((∫ k : Vec3, (kHatZSq (block3 a d 1 (-b) a k) - 1 / 3) *
          ‖rhoHat ψ k‖ ^ 2) / (2 * Real.pi) ^ 3) := by
  have hD : LinearMap.det (block3 a d 1 (-b) a) = 1 := by
    rw [block3_det]
    linear_combination h
  rw [unit_energy P V ψ (block3 a (-b) 1 d a) (block3 a d 1 (-b) a)
    (block3 a b 1 (-d) a) (mixed_det a b d h) hD (mixed_inverse a b d h)
    (block3_transpose a (-b) 1 d a) (mixedGrad a b d ψ)]
  rw [mixed_kinetic]

private lemma coordinate_sq_le (r : Vec3) (j : Fin 3) :
    (r j) ^ 2 ≤ ‖r‖ ^ 2 := by
  have h : ‖r j‖ ≤ ‖r‖ := PiLp.norm_apply_le r j
  rw [Real.norm_eq_abs] at h
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (r j)) h 2

private lemma integrable_density_moment (ψ : SigmaState3D)
    (w : Vec3 → ℝ) (hc : Continuous w) (hw : ∀ r, |w r| ≤ ‖r‖ ^ 2) :
    Integrable (fun r => w r * rho ψ.toH1State3D r) volume := by
  have hi := integrable_norm_sq_three ψ.memLp_r
  have hm := hc.aestronglyMeasurable.mul (rho_integrable ψ.toH1State3D).aestronglyMeasurable
  refine hi.mono' hm ?_
  filter_upwards with r
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    abs_of_nonneg (rho_nonneg ψ.toH1State3D r)]
  exact mul_le_mul_of_nonneg_right (hw r) (rho_nonneg ψ.toH1State3D r)

private lemma integrable_density_coordinate (ψ : SigmaState3D) (j : Fin 3) :
    Integrable (fun r : Vec3 => (r j) ^ 2 * rho ψ.toH1State3D r) volume := by
  apply integrable_density_moment ψ (fun r => (r j) ^ 2) (by fun_prop)
  intro r
  rw [abs_of_nonneg (sq_nonneg _)]
  exact coordinate_sq_le r j

private lemma integrable_density_xz (ψ : SigmaState3D) :
    Integrable (fun r : Vec3 => r 0 * r 2 * rho ψ.toH1State3D r) volume := by
  apply integrable_density_moment ψ (fun r => r 0 * r 2) (by fun_prop)
  intro r
  rw [abs_mul]
  have hx := coordinate_sq_le r 0
  have hz := coordinate_sq_le r 2
  have he := sq_nonneg (|r 0| - |r 2|)
  nlinarith [sq_abs (r 0), sq_abs (r 2)]

private lemma density_mixed_square (ψ : SigmaState3D) (a b : ℝ) :
    Integrable (fun r : Vec3 => (a * r 0 + b * r 2) ^ 2 *
      rho ψ.toH1State3D r) volume ∧
    (∫ r : Vec3, (a * r 0 + b * r 2) ^ 2 * rho ψ.toH1State3D r) =
      a ^ 2 * densityMoment ψ.toH1State3D (fun r => (r 0) ^ 2) +
      b ^ 2 * densityMoment ψ.toH1State3D (fun r => (r 2) ^ 2) +
      (2 * a * b) * densityMoment ψ.toH1State3D (fun r => r 0 * r 2) := by
  have he :
      (fun r : Vec3 => (a * r 0 + b * r 2) ^ 2 * rho ψ.toH1State3D r) =
      (fun r : Vec3 =>
        a ^ 2 * ((r 0) ^ 2 * rho ψ.toH1State3D r) +
        b ^ 2 * ((r 2) ^ 2 * rho ψ.toH1State3D r) +
        (2 * a * b) * (r 0 * r 2 * rho ψ.toH1State3D r)) := by
    funext r
    ring
  rw [he]
  exact integral_three_terms _ _ _
    (integrable_density_coordinate ψ 0) (integrable_density_coordinate ψ 2)
    (integrable_density_xz ψ) (a ^ 2) (b ^ 2) (2 * a * b)

private lemma block_backTrap (P : PhysicalParams) (V : TrapParams)
    (ψ : SigmaState3D) (a b c d : ℝ) :
    backTrap P V ψ.toH1State3D (block3 a b 1 c d) =
      (P.mass / 2) * V.omegaY ^ 2 * densityMoment ψ.toH1State3D (fun r => (r 1) ^ 2) +
      (P.mass / 2) *
        ((V.omegaX ^ 2 * a ^ 2 + V.omegaZ ^ 2 * c ^ 2) *
            densityMoment ψ.toH1State3D (fun r => (r 0) ^ 2) +
         (V.omegaX ^ 2 * b ^ 2 + V.omegaZ ^ 2 * d ^ 2) *
            densityMoment ψ.toH1State3D (fun r => (r 2) ^ 2) +
         2 * (a * b * V.omegaX ^ 2 + c * d * V.omegaZ ^ 2) *
            densityMoment ψ.toH1State3D (fun r => r 0 * r 2)) := by
  obtain ⟨hx, hex⟩ := density_mixed_square ψ a b
  obtain ⟨_, hez⟩ := density_mixed_square ψ c d
  have hy := integrable_density_coordinate ψ 1
  have hp :
      (∫ r : Vec3,
        (V.omegaX ^ 2 * (a * r 0 + b * r 2) ^ 2 + V.omegaY ^ 2 * (r 1) ^ 2) *
          rho ψ.toH1State3D r) =
      V.omegaX ^ 2 *
        (∫ r : Vec3, (a * r 0 + b * r 2) ^ 2 * rho ψ.toH1State3D r) +
      V.omegaY ^ 2 * densityMoment ψ.toH1State3D (fun r => (r 1) ^ 2) := by
    have he :
        (fun r : Vec3 =>
          (V.omegaX ^ 2 * (a * r 0 + b * r 2) ^ 2 + V.omegaY ^ 2 * (r 1) ^ 2) *
            rho ψ.toH1State3D r) =
        (fun r : Vec3 =>
          V.omegaX ^ 2 * ((a * r 0 + b * r 2) ^ 2 * rho ψ.toH1State3D r) +
          V.omegaY ^ 2 * ((r 1) ^ 2 * rho ψ.toH1State3D r)) := by
      funext r
      ring
    rw [he, integral_add (hx.const_mul _) (hy.const_mul _),
      integral_const_mul, integral_const_mul]
    rfl
  unfold backTrap
  simp [block3]
  rw [hp, hex, hez]
  ring

private lemma hyp_backTrap (P : PhysicalParams) (V : TrapParams)
    (ψ : SigmaState3D) (a b : ℝ) :
    backTrap P V ψ.toH1State3D (block3 a b 1 b a) =
      (P.mass / 2) * V.omegaY ^ 2 * densityMoment ψ.toH1State3D (fun r => (r 1) ^ 2) +
      (P.mass / 2) *
        ((V.omegaX ^ 2 * a ^ 2 + V.omegaZ ^ 2 * b ^ 2) *
            densityMoment ψ.toH1State3D (fun r => (r 0) ^ 2) +
         (V.omegaX ^ 2 * b ^ 2 + V.omegaZ ^ 2 * a ^ 2) *
            densityMoment ψ.toH1State3D (fun r => (r 2) ^ 2) +
         2 * b * a * (V.omegaX ^ 2 + V.omegaZ ^ 2) *
            densityMoment ψ.toH1State3D (fun r => r 0 * r 2)) := by
  rw [block_backTrap]
  ring

private lemma rotate_backTrap_add (P : PhysicalParams) (V : TrapParams)
    (ψ : H1State3D) (hE : InEnergySpace V ψ) (θ : ℝ) :
    backTrap P V ψ (block3 (Real.cos θ) (Real.sin θ) 1 (-Real.sin θ) (Real.cos θ)) =
      (if V.IsFree then 0 else
        trapEnergy P V ψ +
        (Real.sin θ) ^ 2 * (1 / 2) * kappaTrap P V ψ +
        Real.sin θ * Real.cos θ * P.mass * (V.omegaX ^ 2 - V.omegaZ ^ 2) *
          densityMoment ψ (fun r => r 0 * r 2)) := by
  by_cases hfree : V.IsFree
  · rw [if_pos hfree]
    obtain ⟨hx, hy, hz⟩ := hfree
    simp [backTrap, hx, hy, hz]
  rw [if_neg hfree]
  let u : SigmaState3D := ⟨ψ, Or.resolve_left hE hfree⟩
  have hid : (block3 1 0 1 0 1 : Vec3 → Vec3) = id := by
    funext r
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [block3]
  have ht : trapEnergy P V ψ = backTrap P V ψ (block3 1 0 1 0 1) := by
    rw [hid] <;> rfl
  have hb := block_backTrap P V u
  dsimp only [u] at hb
  rw [ht, hb, hb]
  unfold kappaTrap
  have hc : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  rw [hc]
  ring

private lemma rotate_weight (θ : ℝ) (k : Vec3) :
    kHatZSq (block3 (Real.cos θ) (Real.sin θ) 1 (-Real.sin θ) (Real.cos θ) k) =
      (Real.cos θ * k 2 - Real.sin θ * k 0) ^ 2 /
        (if rSq k = 0 then 1 else rSq k) := by
  let A := block3 (Real.cos θ) (Real.sin θ) 1 (-Real.sin θ) (Real.cos θ)
  have hr : rSq (A k) = rSq k := by
    simp [A, block3, rSq]
    linear_combination ((k 0) ^ 2 + (k 2) ^ 2) * Real.sin_sq_add_cos_sq θ
  have hz : A k 2 = Real.cos θ * k 2 - Real.sin θ * k 0 := by
    simp [A, block3]
    <;> ring
  change kHatZSq (A k) = _
  rw [kHatZSq_div, hr, hz]
  by_cases hk : rSq k = 0
  · have hk0 := (rSq_eq_zero_iff k).mp hk
    subst k
    simp
  · rw [if_neg hk]

private lemma rotateYEnergy_trap (P : PhysicalParams) (V : TrapParams)
    (ψ : H1State3D) (θ : ℝ) :
    rotateYEnergy P V ψ θ =
      kinetic P ψ +
      backTrap P V ψ (block3 (Real.cos θ) (Real.sin θ) 1 (-Real.sin θ) (Real.cos θ)) +
      contactEnergy P ψ + lhyEnergy P ψ +
      (P.Cdd / 2) *
        ((∫ k : Vec3,
          ((Real.cos θ * k 2 - Real.sin θ * k 0) ^ 2 / (if rSq k = 0 then 1 else rSq k) - 1 / 3) *
            ‖rhoHat ψ k‖ ^ 2) / (2 * Real.pi) ^ 3) := by
  let a := Real.cos θ
  let b := Real.sin θ
  let A := block3 a (-b) 1 b a
  have hab : a ^ 2 + b * b = 1 := by
    dsimp [a, b]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hab' : a ^ 2 + b ^ 2 = 1 := by nlinarith [hab]
  have hf : rotateYFun θ ψ.psi = fun r => ψ.psi (A r) := by
    funext r
    simp [rotateYFun, A, a, b, block3, sub_eq_add_neg]
  have hg : rotateYGrad θ ψ.grad = fun r => mixedGrad a b b ψ (A r) := by
    funext r j
    fin_cases j <;>
      simp [rotateYGrad, mixedGrad, A, a, b, block3, sub_eq_add_neg]
  have hk : kinetic P ψ = kineticJ P ψ 0 + kineticJ P ψ 1 + kineticJ P ψ 2 := rfl
  unfold rotateYEnergy
  rw [hf, hg]
  change energyFun P V (fun r => ψ.psi (block3 a (-b) 1 b a r))
    (fun r => mixedGrad a b b ψ (block3 a (-b) 1 b a r)) = _
  rw [mixed_energy P V ψ a b b hab]
  have hw (k : Vec3) :
      kHatZSq (block3 a b 1 (-b) a k) =
        (Real.cos θ * k 2 - Real.sin θ * k 0) ^ 2 /
          (if rSq k = 0 then 1 else rSq k) := rotate_weight θ k
  rw [hk]
  simp only [hw, hab', sub_self, mul_zero, zero_mul, one_mul, add_zero]
  dsimp [a, b]
  ring


/-- Exact closed-form energy along rigid rotation `θ ↦ E[U_θ ψ]` around `ŷ` (Theorem 4(b)). -/
theorem rotateYEnergy_explicit (P : PhysicalParams) (V : TrapParams) (_haxi : V.IsAxisym)
    (ψ : H1State3D) (hE : InEnergySpace V ψ) (θ : ℝ) :
    rotateYEnergy P V ψ θ =
      kinetic P ψ +
      (if V.IsFree then 0 else
        trapEnergy P V ψ +
        (Real.sin θ) ^ 2 * (1 / 2) * kappaTrap P V ψ +
        Real.sin θ * Real.cos θ * P.mass * (V.omegaX ^ 2 - V.omegaZ ^ 2) *
          densityMoment ψ (fun r => r 0 * r 2)) +
      contactEnergy P ψ + lhyEnergy P ψ +
      (P.Cdd / 2) *
        ((∫ k : Vec3,
          ((Real.cos θ * k 2 - Real.sin θ * k 0) ^ 2 / (if rSq k = 0 then 1 else rSq k) - 1 / 3) *
            ‖rhoHat ψ k‖ ^ 2) / (2 * Real.pi) ^ 3) := by
  rw [rotateYEnergy_trap, rotate_backTrap_add P V ψ hE θ]

private lemma hyp_weight (a b : ℝ) (k : Vec3) :
    kHatZSq (block3 a (-b) 1 (-b) a k) =
      (-b * k 0 + a * k 2) ^ 2 /
        ((a * k 0 - b * k 2) ^ 2 + (k 1) ^ 2 + (-b * k 0 + a * k 2) ^ 2) := by
  rw [kHatZSq_div]
  simp [block3, rSq, sub_eq_add_neg]

/-- Exact closed-form energy along hyperbolic shear `η ↦ E[ψ_η^{hyp}]` (Theorem 4(c)). -/
theorem hypShearEnergy_explicit (P : PhysicalParams) (V : TrapParams) (haxi : V.IsAxisym)
    (ψ : SigmaState3D) (η : ℝ) :
    contactEnergyFun P (hypShearFun η ψ.psi) = contactEnergy P ψ.toH1State3D ∧
    lhyEnergyFun P (hypShearFun η ψ.psi) = lhyEnergy P ψ.toH1State3D ∧
    hypShearEnergy P V ψ.toH1State3D η =
      kineticJ P ψ.toH1State3D 1 +
      ((Real.cosh η) ^ 2 + (Real.sinh η) ^ 2) *
        (kineticJ P ψ.toH1State3D 0 + kineticJ P ψ.toH1State3D 2) -
      2 * Real.sinh η * Real.cosh η * (P.hbar ^ 2 / P.mass) *
        (∫ r : Vec3, (ψ.grad r 0 * star (ψ.grad r 2)).re) +
      (P.mass / 2) * V.omegaY ^ 2 * densityMoment ψ.toH1State3D (fun r => (r 1) ^ 2) +
      (P.mass / 2) *
        ((V.omegaX ^ 2 * (Real.cosh η) ^ 2 + V.omegaZ ^ 2 * (Real.sinh η) ^ 2) *
            densityMoment ψ.toH1State3D (fun r => (r 0) ^ 2) +
         (V.omegaX ^ 2 * (Real.sinh η) ^ 2 + V.omegaZ ^ 2 * (Real.cosh η) ^ 2) *
            densityMoment ψ.toH1State3D (fun r => (r 2) ^ 2) +
         2 * Real.sinh η * Real.cosh η * (V.omegaX ^ 2 + V.omegaZ ^ 2) *
            densityMoment ψ.toH1State3D (fun r => r 0 * r 2)) +
      contactEnergy P ψ.toH1State3D + lhyEnergy P ψ.toH1State3D +
      (P.Cdd / 2) *
        ((∫ k : Vec3,
          (((-Real.sinh η * k 0 + Real.cosh η * k 2) ^ 2 /
            ((Real.cosh η * k 0 - Real.sinh η * k 2) ^ 2 + (k 1) ^ 2 +
              (-Real.sinh η * k 0 + Real.cosh η * k 2) ^ 2)) - 1 / 3) *
            ‖rhoHat ψ.toH1State3D k‖ ^ 2) / (2 * Real.pi) ^ 3) := by
  let a := Real.cosh η
  let b := Real.sinh η
  let A := block3 a (-b) 1 (-b) a
  have hab : a ^ 2 + b * (-b) = 1 := by
    dsimp [a, b]
    nlinarith [Real.cosh_sq_sub_sinh_sq η]
  have hA : LinearMap.det A = 1 := mixed_det a b (-b) hab
  have hf : hypShearFun η ψ.psi = fun r => ψ.psi (A r) := by
    funext r
    simp [hypShearFun, A, a, b, block3, sub_eq_add_neg]
  have hg : hypShearGrad η ψ.grad =
      fun r => mixedGrad a b (-b) ψ.toH1State3D (A r) := by
    funext r j
    fin_cases j <;>
      simp [hypShearGrad, mixedGrad, A, a, b, block3, sub_eq_add_neg]
  obtain ⟨hc, hl⟩ := unit_local P ψ.toH1State3D A hA
  refine ⟨?_, ?_, ?_⟩
  · rw [hf]
    exact hc
  · rw [hf]
    exact hl
  · unfold hypShearEnergy
    rw [hf, hg]
    change energyFun P V (fun r => ψ.psi (block3 a (-b) 1 (-b) a r))
      (fun r => mixedGrad a b (-b) ψ.toH1State3D (block3 a (-b) 1 (-b) a r)) = _
    rw [mixed_energy P V ψ.toH1State3D a b (-b) hab, neg_neg,
      hyp_backTrap P V ψ a b]
    simp only [hyp_weight]
    dsimp [a, b]
    ring

end DipolarFluid
