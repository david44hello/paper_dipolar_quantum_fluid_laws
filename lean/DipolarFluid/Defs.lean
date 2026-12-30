-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open scoped Classical

@[expose] public section
noncomputable section

namespace DipolarFluid

/-!
# Core Definitions for 3D Dipolar Quantum Fluid Variational Laws (version 1)

All definitions used by the statements of Lemma 0, Theorems 1--5, and Corollary 1.1
on concrete 3D continuum objects (`Vec3 = EuclideanSpace ℝ (Fin 3)`, Lebesgue measure,
3D Fourier transform, periodic torus `𝕋³_L`, and periodic waveguide `Ω_wg`).
-/

/-! ## 1. Euclidean Spaces, Spectral Coordinates, and Fourier Transforms -/

/-- 3D Euclidean space `ℝ³` with standard inner product and Lebesgue measure. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- 2D transverse Euclidean space `ℝ²` with standard inner product and Lebesgue measure. -/
abbrev Vec2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Transverse squared radius `r_⊥² = x² + y²`. -/
def rPerpSq (r : Vec3) : ℝ := (r 0) ^ 2 + (r 1) ^ 2

/-- Full 3D squared radius `r² = x² + y² + z²`. -/
def rSq (r : Vec3) : ℝ := (r 0) ^ 2 + (r 1) ^ 2 + (r 2) ^ 2

/-- Directional cosine squares `k̂_z², k̂_x², k̂_y², k̂_⊥²` (set to `0` at `k = 0`). -/
def kHatZSq (k : Vec3) : ℝ := if rSq k = 0 then 0 else (k 2) ^ 2 / rSq k
def kHatXSq (k : Vec3) : ℝ := if rSq k = 0 then 0 else (k 0) ^ 2 / rSq k
def kHatYSq (k : Vec3) : ℝ := if rSq k = 0 then 0 else (k 1) ^ 2 / rSq k
def kHatPerpSq (k : Vec3) : ℝ := if rSq k = 0 then 0 else rPerpSq k / rSq k

/-- 3D Fourier transform `f̂(k) = ∫_{ℝ³} e^{-i k · r} f(r) d³r` (Eq. (2.1)). -/
def fourier3 (f : Vec3 → ℂ) (k : Vec3) : ℂ :=
  ∫ r : Vec3, Complex.exp (-Complex.I * ((inner ℝ k r : ℝ) : ℂ)) * f r

/-- 2D Fourier transform `f̂(k_⊥) = ∫_{ℝ²} e^{-i k_⊥ · r_⊥} f(r_⊥) d²r_⊥`. -/
def fourier2 (f : Vec2 → ℂ) (k : Vec2) : ℂ :=
  ∫ r : Vec2, Complex.exp (-Complex.I * ((inner ℝ k r : ℝ) : ℂ)) * f r

/-! ## 2. Physical and Harmonic Trap Parameters -/

/-- Physical parameters of the 3D extended Gross--Pitaevskii functional. -/
structure PhysicalParams where
  hbar : ℝ
  mass : ℝ
  g : ℝ
  Cdd : ℝ
  gammaQF : ℝ
  hhbar : 0 < hbar
  hmass : 0 < mass
  hCdd : 0 ≤ Cdd
  hgamma : 0 ≤ gammaQF

def alphaEff (P : PhysicalParams) : ℝ := P.Cdd / 3 - P.g
def gPan (P : PhysicalParams) : ℝ := P.g + (2 / 3) * P.Cdd
def epsDD (P : PhysicalParams) : ℝ := P.Cdd / (3 * P.g)
def etaStar (P : PhysicalParams) : ℝ := alphaEff P / P.Cdd
def aDD (P : PhysicalParams) : ℝ := P.Cdd * P.mass / (12 * Real.pi * P.hbar ^ 2)
def aS (P : PhysicalParams) : ℝ := P.g * P.mass / (4 * Real.pi * P.hbar ^ 2)
def rhoEq (P : PhysicalParams) : ℝ := (5 * alphaEff P / (6 * P.gammaQF)) ^ 2
def eEq (P : PhysicalParams) : ℝ := -(25 / 216) * (alphaEff P) ^ 3 / P.gammaQF ^ 2
def eBulk (P : PhysicalParams) (ρ : ℝ) : ℝ :=
  -(alphaEff P / 2) * ρ + (2 / 5) * P.gammaQF * ρ ^ ((3 : ℝ) / 2)

/-- General triaxial or axisymmetric harmonic trap (`ω_x = ω_y = ω_z = 0` is free space `V ≡ 0`). -/
structure TrapParams where
  omegaX : ℝ
  omegaY : ℝ
  omegaZ : ℝ
  homegaX : 0 ≤ omegaX
  homegaY : 0 ≤ omegaY
  homegaZ : 0 ≤ omegaZ

def TrapParams.free : TrapParams := ⟨0, 0, 0, le_rfl, le_rfl, le_rfl⟩
def TrapParams.axisym (ωPerp ωZ : ℝ) (hP : 0 ≤ ωPerp) (hZ : 0 ≤ ωZ) : TrapParams :=
  ⟨ωPerp, ωPerp, ωZ, hP, hP, hZ⟩
def TrapParams.IsFree (V : TrapParams) : Prop := V.omegaX = 0 ∧ V.omegaY = 0 ∧ V.omegaZ = 0
def TrapParams.IsAxisym (V : TrapParams) : Prop := V.omegaX = V.omegaY
def TrapParams.omegaPerp (V : TrapParams) : ℝ := V.omegaX
def TrapParams.kappa (V : TrapParams) : ℝ := V.omegaZ / V.omegaX
def TrapParams.omegaBar (V : TrapParams) : ℝ := (V.omegaX * V.omegaY * V.omegaZ) ^ ((1 : ℝ) / 3)
def TrapParams.aPerp (P : PhysicalParams) (V : TrapParams) : ℝ :=
  Real.sqrt (P.hbar / (P.mass * V.omegaX))
def TrapParams.aZ (P : PhysicalParams) (V : TrapParams) : ℝ :=
  Real.sqrt (P.hbar / (P.mass * V.omegaZ))
def TrapParams.aBar (P : PhysicalParams) (V : TrapParams) : ℝ :=
  Real.sqrt (P.hbar / (P.mass * V.omegaBar))
def TrapParams.potential (P : PhysicalParams) (V : TrapParams) (r : Vec3) : ℝ :=
  (P.mass / 2) * (V.omegaX ^ 2 * (r 0) ^ 2 + V.omegaY ^ 2 * (r 1) ^ 2 + V.omegaZ ^ 2 * (r 2) ^ 2)

/-! ## 3. Concrete 3D Continuum Function Spaces and eGPE Energy Functional -/

/-- Weak `j`-th partial derivative on `ℝ³` tested against `C¹_c(ℝ³; ℂ)`. -/
def IsWeakPartialDeriv (ψ g : Vec3 → ℂ) (j : Fin 3) : Prop :=
  ∀ φ : Vec3 → ℂ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    (∫ r : Vec3, ψ r * fderiv ℝ φ r (EuclideanSpace.single j 1)) =
      -(∫ r : Vec3, g r * φ r)

/-- Concrete 3D Sobolev wavefunction `ψ ∈ H¹(ℝ³; ℂ)` with `ψ ∈ L² ∩ L⁴ ∩ L⁵` and `∇ψ ∈ L²`. -/
structure H1State3D where
  psi : Vec3 → ℂ
  grad : Vec3 → Fin 3 → ℂ
  memLp_psi : MeasureTheory.MemLp psi 2 MeasureTheory.volume
  memLp_grad : ∀ j : Fin 3, MeasureTheory.MemLp (fun r => grad r j) 2 MeasureTheory.volume
  weakDeriv : ∀ j : Fin 3, IsWeakPartialDeriv psi (fun r => grad r j) j
  memLp_four : MeasureTheory.MemLp psi 4 MeasureTheory.volume
  memLp_five : MeasureTheory.MemLp psi 5 MeasureTheory.volume

/-- Harmonically confined state `ψ ∈ Σ(ℝ³) = {ψ ∈ H¹(ℝ³) : |r| ψ ∈ L²(ℝ³)}`. -/
structure SigmaState3D extends H1State3D where
  memLp_r : MeasureTheory.MemLp (fun r : Vec3 => (‖r‖ : ℂ) * psi r) 2 MeasureTheory.volume

/-- State space `Σ_V(ℝ³)`: `H¹(ℝ³)` when `V ≡ 0`, and `Σ(ℝ³)` for a nontrivial harmonic trap. -/
def InEnergySpace (V : TrapParams) (ψ : H1State3D) : Prop :=
  V.IsFree ∨ MeasureTheory.MemLp (fun r : Vec3 => (‖r‖ : ℂ) * ψ.psi r) 2 MeasureTheory.volume

def rhoFun (psi : Vec3 → ℂ) (r : Vec3) : ℝ := ‖psi r‖ ^ 2
def rho (ψ : H1State3D) (r : Vec3) : ℝ := rhoFun ψ.psi r
def rhoHatFun (psi : Vec3 → ℂ) (k : Vec3) : ℂ := fourier3 (fun r => (rhoFun psi r : ℂ)) k
def rhoHat (ψ : H1State3D) (k : Vec3) : ℂ := rhoHatFun ψ.psi k
def massFun (psi : Vec3 → ℂ) : ℝ := ∫ r : Vec3, rhoFun psi r
def mass (ψ : H1State3D) : ℝ := massFun ψ.psi
def gradNormSqFun (grad : Vec3 → Fin 3 → ℂ) (j : Fin 3) : ℝ := ∫ r : Vec3, ‖grad r j‖ ^ 2
def gradNormSq (ψ : H1State3D) (j : Fin 3) : ℝ := gradNormSqFun ψ.grad j
def gradPerpNormSq (ψ : H1State3D) : ℝ := gradNormSq ψ 0 + gradNormSq ψ 1
def gradFullNormSq (ψ : H1State3D) : ℝ := gradNormSq ψ 0 + gradNormSq ψ 1 + gradNormSq ψ 2
def kineticJFun (P : PhysicalParams) (grad : Vec3 → Fin 3 → ℂ) (j : Fin 3) : ℝ :=
  (P.hbar ^ 2 / (2 * P.mass)) * gradNormSqFun grad j
def kineticJ (P : PhysicalParams) (ψ : H1State3D) (j : Fin 3) : ℝ := kineticJFun P ψ.grad j
def kineticPerpFun (P : PhysicalParams) (grad : Vec3 → Fin 3 → ℂ) : ℝ :=
  kineticJFun P grad 0 + kineticJFun P grad 1
def kineticPerp (P : PhysicalParams) (ψ : H1State3D) : ℝ := kineticPerpFun P ψ.grad
def kineticZFun (P : PhysicalParams) (grad : Vec3 → Fin 3 → ℂ) : ℝ := kineticJFun P grad 2
def kineticZ (P : PhysicalParams) (ψ : H1State3D) : ℝ := kineticZFun P ψ.grad
def kineticFun (P : PhysicalParams) (grad : Vec3 → Fin 3 → ℂ) : ℝ :=
  kineticPerpFun P grad + kineticZFun P grad
def kinetic (P : PhysicalParams) (ψ : H1State3D) : ℝ := kineticFun P ψ.grad
def trapPerpFun (P : PhysicalParams) (V : TrapParams) (psi : Vec3 → ℂ) : ℝ :=
  (P.mass / 2) * (∫ r : Vec3, (V.omegaX ^ 2 * (r 0) ^ 2 + V.omegaY ^ 2 * (r 1) ^ 2) * rhoFun psi r)
def trapPerp (P : PhysicalParams) (V : TrapParams) (ψ : H1State3D) : ℝ := trapPerpFun P V ψ.psi
def trapZFun (P : PhysicalParams) (V : TrapParams) (psi : Vec3 → ℂ) : ℝ :=
  (P.mass / 2) * V.omegaZ ^ 2 * (∫ r : Vec3, (r 2) ^ 2 * rhoFun psi r)
def trapZ (P : PhysicalParams) (V : TrapParams) (ψ : H1State3D) : ℝ := trapZFun P V ψ.psi
def trapEnergyFun (P : PhysicalParams) (V : TrapParams) (psi : Vec3 → ℂ) : ℝ :=
  trapPerpFun P V psi + trapZFun P V psi
def trapEnergy (P : PhysicalParams) (V : TrapParams) (ψ : H1State3D) : ℝ := trapEnergyFun P V ψ.psi
def rhoL2SqFun (psi : Vec3 → ℂ) : ℝ := ∫ r : Vec3, (rhoFun psi r) ^ 2
def rhoL2Sq (ψ : H1State3D) : ℝ := rhoL2SqFun ψ.psi
def contactEnergyFun (P : PhysicalParams) (psi : Vec3 → ℂ) : ℝ := (P.g / 2) * rhoL2SqFun psi
def contactEnergy (P : PhysicalParams) (ψ : H1State3D) : ℝ := contactEnergyFun P ψ.psi
def dipolarEnergyFun (P : PhysicalParams) (psi : Vec3 → ℂ) : ℝ :=
  (P.Cdd / 2) * ((∫ k : Vec3, (kHatZSq k - 1 / 3) * ‖rhoHatFun psi k‖ ^ 2) / (2 * Real.pi) ^ 3)
def dipolarEnergy (P : PhysicalParams) (ψ : H1State3D) : ℝ := dipolarEnergyFun P ψ.psi
def interactionEnergyFun (P : PhysicalParams) (psi : Vec3 → ℂ) : ℝ :=
  contactEnergyFun P psi + dipolarEnergyFun P psi
def interactionEnergy (P : PhysicalParams) (ψ : H1State3D) : ℝ := interactionEnergyFun P ψ.psi
def lhyIntegralFun (psi : Vec3 → ℂ) : ℝ := ∫ r : Vec3, (rhoFun psi r) ^ ((5 : ℝ) / 2)
def lhyEnergyFun (P : PhysicalParams) (psi : Vec3 → ℂ) : ℝ := (2 / 5) * P.gammaQF * lhyIntegralFun psi
def lhyEnergy (P : PhysicalParams) (ψ : H1State3D) : ℝ := lhyEnergyFun P ψ.psi
def energyFun (P : PhysicalParams) (V : TrapParams)
    (psi : Vec3 → ℂ) (grad : Vec3 → Fin 3 → ℂ) : ℝ :=
  kineticFun P grad + trapEnergyFun P V psi + interactionEnergyFun P psi + lhyEnergyFun P psi
def energy (P : PhysicalParams) (V : TrapParams) (ψ : H1State3D) : ℝ := energyFun P V ψ.psi ψ.grad
def energyFree (P : PhysicalParams) (ψ : H1State3D) : ℝ := energy P TrapParams.free ψ
def energyMF (P : PhysicalParams) (V : TrapParams) (ψ : H1State3D) : ℝ :=
  kinetic P ψ + trapEnergy P V ψ + interactionEnergy P ψ
def groundEnergyFree (P : PhysicalParams) (N : ℝ) : ℝ :=
  sInf {e : ℝ | ∃ ψ : H1State3D, mass ψ = N ∧ e = energyFree P ψ}
def criticalMass (P : PhysicalParams) : ℝ :=
  sInf {N : ℝ | 0 < N ∧ groundEnergyFree P N < 0}

/-- Normalized 3D axisymmetric Gaussian trial wavefunction and its analytical gradient. -/
def gaussTrialFun (N σPerp σZ : ℝ) (r : Vec3) : ℂ :=
  ((Real.sqrt N * Real.pi ^ (-(3 : ℝ) / 4) * σPerp⁻¹ * (Real.sqrt σZ)⁻¹ *
    Real.exp (-(rPerpSq r / (2 * σPerp ^ 2) + (r 2) ^ 2 / (2 * σZ ^ 2))) : ℝ) : ℂ)

def gaussTrialGrad (N σPerp σZ : ℝ) (r : Vec3) (j : Fin 3) : ℂ :=
  let scale : ℝ := if j = 2 then -(r 2 / σZ ^ 2) else -(r j / σPerp ^ 2)
  (scale : ℂ) * gaussTrialFun N σPerp σZ r

def hoGroundStateFun (P : PhysicalParams) (V : TrapParams) (N : ℝ) : Vec3 → ℂ :=
  gaussTrialFun N (V.aPerp P) (V.aZ P)

/-! ## 4. Cone Weight, Spectral Diagnostics, and Deformation Families -/

def coneWeight (w : ℝ → ℝ) : ℝ := ∫ t : ℝ, w (t ^ 2 / (1 + t ^ 2)) / (2 * Real.pi)
def coneWeightEta (η : ℝ) : ℝ :=
  (1 / Real.pi) * (Real.arctan (Real.sqrt (η / (1 - η))) - Real.sqrt (η * (1 - η)))
def coneFunctional (η : ℝ) (ψ : H1State3D) : ℝ :=
  (∫ k : Vec3, (η - kHatZSq k) * ‖rhoHat ψ k‖ ^ 2) / (2 * Real.pi) ^ 3
def shearRemainder (P : PhysicalParams) (ψ : H1State3D) : ℝ :=
  (3 * P.Cdd / 2) * ((∫ k : Vec3, kHatPerpSq k * kHatZSq k * ‖rhoHat ψ k‖ ^ 2) / (2 * Real.pi) ^ 3)
def axialSpectralFraction (ψ : H1State3D) : ℝ :=
  ((∫ k : Vec3, kHatZSq k * ‖rhoHat ψ k‖ ^ 2) / (2 * Real.pi) ^ 3) / rhoL2Sq ψ
def shearBhatiaDavis (P : PhysicalParams) (ψ : H1State3D) : ℝ :=
  (3 * P.Cdd / 2) * rhoL2Sq ψ * axialSpectralFraction ψ * (1 - axialSpectralFraction ψ)
def spectralVariance (ψ : H1State3D) : ℝ :=
  ((∫ k : Vec3, (kHatZSq k - axialSpectralFraction ψ) ^ 2 * ‖rhoHat ψ k‖ ^ 2) / (2 * Real.pi) ^ 3) /
    rhoL2Sq ψ

def shearScaleFun (σ : ℝ) (psi : Vec3 → ℂ) (r : Vec3) : ℂ :=
  psi (WithLp.toLp 2 ![(Real.sqrt σ)⁻¹ * r 0, (Real.sqrt σ)⁻¹ * r 1, σ * r 2])
def shearScaleGrad (σ : ℝ) (grad : Vec3 → Fin 3 → ℂ) (r : Vec3) (j : Fin 3) : ℂ :=
  let r' : Vec3 := WithLp.toLp 2 ![(Real.sqrt σ)⁻¹ * r 0, (Real.sqrt σ)⁻¹ * r 1, σ * r 2]
  if j = 2 then (σ : ℂ) * grad r' 2 else ((Real.sqrt σ)⁻¹ : ℂ) * grad r' j
def shearEnergy (P : PhysicalParams) (V : TrapParams) (ψ : H1State3D) (σ : ℝ) : ℝ :=
  energyFun P V (shearScaleFun σ ψ.psi) (shearScaleGrad σ ψ.grad)
def IsShearStationary (P : PhysicalParams) (V : TrapParams) (ψ : H1State3D) : Prop :=
  HasDerivAt (shearEnergy P V ψ) 0 1

def isoScaleFun (lam : ℝ) (psi : Vec3 → ℂ) (r : Vec3) : ℂ :=
  ((lam ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * psi (lam • r)
def isoScaleGrad (lam : ℝ) (grad : Vec3 → Fin 3 → ℂ) (r : Vec3) (j : Fin 3) : ℂ :=
  ((lam ^ ((5 : ℝ) / 2) : ℝ) : ℂ) * grad (lam • r) j
def isoEnergy (P : PhysicalParams) (V : TrapParams) (ψ : H1State3D) (lam : ℝ) : ℝ :=
  energyFun P V (isoScaleFun lam ψ.psi) (isoScaleGrad lam ψ.grad)
def IsScalingStationary (P : PhysicalParams) (V : TrapParams) (ψ : H1State3D) : Prop :=
  HasDerivAt (isoEnergy P V ψ) 0 1

def rotateYFun (θ : ℝ) (psi : Vec3 → ℂ) (r : Vec3) : ℂ :=
  psi (WithLp.toLp 2 ![Real.cos θ * r 0 - Real.sin θ * r 2, r 1,
    Real.sin θ * r 0 + Real.cos θ * r 2])
def rotateYGrad (θ : ℝ) (grad : Vec3 → Fin 3 → ℂ) (r : Vec3) (j : Fin 3) : ℂ :=
  let r' : Vec3 := WithLp.toLp 2 ![Real.cos θ * r 0 - Real.sin θ * r 2, r 1,
    Real.sin θ * r 0 + Real.cos θ * r 2]
  match j with
  | ⟨0, _⟩ => (Real.cos θ : ℂ) * grad r' 0 + (Real.sin θ : ℂ) * grad r' 2
  | ⟨1, _⟩ => grad r' 1
  | ⟨2, _⟩ => -(Real.sin θ : ℂ) * grad r' 0 + (Real.cos θ : ℂ) * grad r' 2
def rotateYEnergy (P : PhysicalParams) (V : TrapParams) (ψ : H1State3D) (θ : ℝ) : ℝ :=
  energyFun P V (rotateYFun θ ψ.psi) (rotateYGrad θ ψ.grad)

def hypShearFun (η : ℝ) (psi : Vec3 → ℂ) (r : Vec3) : ℂ :=
  psi (WithLp.toLp 2 ![Real.cosh η * r 0 - Real.sinh η * r 2, r 1,
    -Real.sinh η * r 0 + Real.cosh η * r 2])
def hypShearGrad (η : ℝ) (grad : Vec3 → Fin 3 → ℂ) (r : Vec3) (j : Fin 3) : ℂ :=
  let r' : Vec3 := WithLp.toLp 2 ![Real.cosh η * r 0 - Real.sinh η * r 2, r 1,
    -Real.sinh η * r 0 + Real.cosh η * r 2]
  match j with
  | ⟨0, _⟩ => (Real.cosh η : ℂ) * grad r' 0 - (Real.sinh η : ℂ) * grad r' 2
  | ⟨1, _⟩ => grad r' 1
  | ⟨2, _⟩ => -(Real.sinh η : ℂ) * grad r' 0 + (Real.cosh η : ℂ) * grad r' 2
def hypShearEnergy (P : PhysicalParams) (V : TrapParams) (ψ : H1State3D) (η : ℝ) : ℝ :=
  energyFun P V (hypShearFun η ψ.psi) (hypShearGrad η ψ.grad)

/-! ## 5. Universal Constants and Droplet / Pancake Formulas -/

def constC2D (Q2D_L2Sq : ℝ) : ℝ := 4 * Real.sqrt 2 / (Real.sqrt Real.pi * Real.sqrt Q2D_L2Sq)
def constCW3 (Q3D_L2Sq : ℝ) : ℝ := 4 / (3 * Real.sqrt 3 * Q3D_L2Sq)
def nBindIso (P : PhysicalParams) (Q3D_L2Sq : ℝ) : ℝ :=
  Real.sqrt (500 / 27) * (constCW3 Q3D_L2Sq)⁻¹ *
    (P.gammaQF * (P.hbar ^ 2 / P.mass) ^ ((3 : ℝ) / 2) / (alphaEff P) ^ ((5 : ℝ) / 2))
def nStatIso (P : PhysicalParams) (Q3D_L2Sq : ℝ) : ℝ := Real.sqrt (2 / 3) * nBindIso P Q3D_L2Sq
def dipRatioR (Q2D_L2Sq Q3D_L2Sq η : ℝ) : ℝ :=
  coneWeightEta η * constC2D Q2D_L2Sq / ((3 * Real.sqrt 3 / 2) * η * constCW3 Q3D_L2Sq)
def dipOptS (Q2D_L2Sq Q3D_L2Sq η : ℝ) : ℝ :=
  min ((dipRatioR Q2D_L2Sq Q3D_L2Sq η) ^ 2 / (1 + (dipRatioR Q2D_L2Sq Q3D_L2Sq η) ^ 2)) (1 / 3)
def dipFMax (Q2D_L2Sq Q3D_L2Sq η : ℝ) : ℝ :=
  let s := dipOptS Q2D_L2Sq Q3D_L2Sq η
  min ((3 * Real.sqrt 3 / 2) * η * constCW3 Q3D_L2Sq * (1 - s) * Real.sqrt s)
      (coneWeightEta η * constC2D Q2D_L2Sq * (1 - s) ^ ((3 : ℝ) / 2))
def nBindDip (P : PhysicalParams) (Q2D_L2Sq Q3D_L2Sq : ℝ) : ℝ :=
  Real.sqrt (500 / 27) * (P.gammaQF * (P.hbar ^ 2 / P.mass) ^ ((3 : ℝ) / 2)) /
    (P.Cdd ^ ((5 : ℝ) / 2) * (etaStar P) ^ ((3 : ℝ) / 2) * dipFMax Q2D_L2Sq Q3D_L2Sq (etaStar P))
def limaPelsterQ5 (ε : ℝ) : ℝ :=
  intervalIntegral (fun u => (max (1 + ε * (3 * u ^ 2 - 1)) 0) ^ ((5 : ℝ) / 2))
    0 1 MeasureTheory.volume
def nBindPhys (Q2D_L2Sq Q3D_L2Sq ε : ℝ) : ℝ :=
  let η := (ε - 1) / (3 * ε)
  (40 * Real.sqrt 5 / (243 * Real.pi ^ 2)) *
    (limaPelsterQ5 ε / (ε ^ ((5 : ℝ) / 2) * η ^ ((3 : ℝ) / 2) * dipFMax Q2D_L2Sq Q3D_L2Sq η))
def constCEff (P : PhysicalParams) (Q2D_L2Sq Q3D_L2Sq : ℝ) : ℝ :=
  if 0 < P.Cdd ∧ 0 < P.g then dipFMax Q2D_L2Sq Q3D_L2Sq (etaStar P) / etaStar P
  else constCW3 Q3D_L2Sq
def nFloorUnified (P : PhysicalParams) (Q2D_L2Sq Q3D_L2Sq : ℝ) : ℝ :=
  Real.sqrt (500 / 27) * (P.gammaQF * (P.hbar ^ 2 / P.mass) ^ ((3 : ℝ) / 2)) /
    ((alphaEff P) ^ ((5 : ℝ) / 2) * constCEff P Q2D_L2Sq Q3D_L2Sq)
def energyEnvelopePhi (P : PhysicalParams) (Ceff N x : ℝ) : ℝ :=
  (P.hbar ^ 2 / (2 * P.mass)) * Ceff ^ (-(2 : ℝ) / 3) * N ^ (-(2 : ℝ) / 3) * x ^ ((2 : ℝ) / 3) -
    (alphaEff P / 2) * x + (2 / 5) * P.gammaQF * x ^ ((3 : ℝ) / 2)
def fDip (α : ℝ) : ℝ :=
  1 - 3 * intervalIntegral (fun u => α ^ 2 * u ^ 2 / (1 + (α ^ 2 - 1) * u ^ 2))
    0 1 MeasureTheory.volume
def nGaussUB (P : PhysicalParams) : ℝ :=
  sInf {v : ℝ | ∃ α : ℝ, 0 < α ∧ α < 1 ∧ 1 < epsDD P * fDip α ∧
    v = ((2 : ℝ) ^ ((25 : ℝ) / 4) * Real.pi ^ ((3 : ℝ) / 2) / (3 : ℝ) ^ ((3 : ℝ) / 2)) *
        (P.gammaQF * (P.hbar ^ 2 / P.mass) ^ ((3 : ℝ) / 2) / P.g ^ ((5 : ℝ) / 2)) *
        ((1 + α ^ 2 / 2) ^ ((3 : ℝ) / 2) / (α * (epsDD P * fDip α - 1) ^ ((5 : ℝ) / 2)))}
def constCGInf : ℝ :=
  ((2 : ℝ) ^ ((25 : ℝ) / 4) * Real.pi ^ ((3 : ℝ) / 2) / (3 : ℝ) ^ ((3 : ℝ) / 2)) *
    sInf {y : ℝ | ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      y = (1 + α ^ 2 / 2) ^ ((3 : ℝ) / 2) / (α * (fDip α) ^ ((5 : ℝ) / 2))}

def pancakeBarrierF (c t : ℝ) : ℝ := t + 1 / (4 * t) - c * t ^ ((3 : ℝ) / 2)
def cBar : ℝ := 16 * Real.sqrt 10 / 125
def pancakeB0 (Q2D_L2Sq η : ℝ) : ℝ :=
  12 * Real.sqrt 2 * Real.pi * coneWeightEta η * constC2D Q2D_L2Sq
def pancakeBeta (P : PhysicalParams) (D κ : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * (2 + 3 * P.g / P.Cdd) * D * Real.sqrt κ
def pancakeFMax (c : ℝ) : ℝ :=
  sSup {y : ℝ | ∃ t : ℝ, (1 : ℝ) / 2 < t ∧ y = pancakeBarrierF c t}
def HasInteriorConstrainedMinimizer (P : PhysicalParams) (V : TrapParams) (N : ℝ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∃ ψ_star : SigmaState3D,
    mass ψ_star.toH1State3D = N ∧
    kineticPerp P ψ_star.toH1State3D < R ^ 2 ∧
    ∀ ψ : SigmaState3D, mass ψ.toH1State3D = N → kineticPerp P ψ.toH1State3D ≤ R ^ 2 →
      energyMF P V ψ_star.toH1State3D ≤ energyMF P V ψ.toH1State3D

/-- Interior-minimizer stability threshold `N_stab ∈ [0, +∞]` in `EReal` (Theorem 2;
no unproved `BddAbove` is required because `EReal` is a complete lattice). -/
def nStabPancake (P : PhysicalParams) (V : TrapParams) : EReal :=
  sSup {x : EReal | ∃ N0 : ℝ, 0 < N0 ∧ x = (N0 : EReal) ∧
    ∀ N : ℝ, 0 < N → N < N0 → HasInteriorConstrainedMinimizer P V N}

/-! ## 6. Periodic Torus `𝕋³_L` and Waveguide `Ω_wg` (Theorem 3 & Theorem 5(c)) -/

structure BoxParams where
  Lx : ℝ
  Ly : ℝ
  Lz : ℝ
  hLx : 0 < Lx
  hLy : 0 < Ly
  hLz : 0 < Lz

def BoxParams.vol (L : BoxParams) : ℝ := L.Lx * L.Ly * L.Lz
def BoxParams.domain (L : BoxParams) : Set Vec3 :=
  {r : Vec3 | 0 ≤ r 0 ∧ r 0 < L.Lx ∧ 0 ≤ r 1 ∧ r 1 < L.Ly ∧ 0 ≤ r 2 ∧ r 2 < L.Lz}
def BoxParams.kVec (L : BoxParams) (n : Fin 3 → ℤ) : Vec3 :=
  WithLp.toLp 2 ![2 * Real.pi * (n 0 : ℝ) / L.Lx,
    2 * Real.pi * (n 1 : ℝ) / L.Ly,
    2 * Real.pi * (n 2 : ℝ) / L.Lz]
def BoxParams.kMin (L : BoxParams) : ℝ := 2 * Real.pi / max L.Lx (max L.Ly L.Lz)
def torusRhoHat (L : BoxParams) (psi : Vec3 → ℂ) (n : Fin 3 → ℤ) : ℂ :=
  ∫ r in L.domain, Complex.exp (-Complex.I * ((inner ℝ (L.kVec n) r : ℝ) : ℂ)) *
    ((‖psi r‖ ^ 2 : ℝ) : ℂ)

structure TorusState3D (L : BoxParams) where
  psi : Vec3 → ℂ
  grad : Vec3 → Fin 3 → ℂ
  periodic_x : ∀ r : Vec3, psi (r + L.Lx • EuclideanSpace.single 0 1) = psi r
  periodic_y : ∀ r : Vec3, psi (r + L.Ly • EuclideanSpace.single 1 1) = psi r
  periodic_z : ∀ r : Vec3, psi (r + L.Lz • EuclideanSpace.single 2 1) = psi r
  memLp_psi : MeasureTheory.MemLp psi 2 (MeasureTheory.volume.restrict L.domain)
  memLp_grad : ∀ j : Fin 3,
    MeasureTheory.MemLp (fun r => grad r j) 2 (MeasureTheory.volume.restrict L.domain)
  weakDeriv : ∀ j : Fin 3, ∀ φ : Vec3 → ℂ,
    ContDiff ℝ 1 φ →
    (∀ r : Vec3, φ (r + L.Lx • EuclideanSpace.single 0 1) = φ r) →
    (∀ r : Vec3, φ (r + L.Ly • EuclideanSpace.single 1 1) = φ r) →
    (∀ r : Vec3, φ (r + L.Lz • EuclideanSpace.single 2 1) = φ r) →
    (∫ r in L.domain, psi r * fderiv ℝ φ r (EuclideanSpace.single j 1)) =
      -(∫ r in L.domain, grad r j * φ r)
  memLp_four : MeasureTheory.MemLp psi 4 (MeasureTheory.volume.restrict L.domain)
  memLp_five : MeasureTheory.MemLp psi 5 (MeasureTheory.volume.restrict L.domain)

def torusMass {L : BoxParams} (ψ : TorusState3D L) : ℝ := ∫ r in L.domain, ‖ψ.psi r‖ ^ 2
def torusKinetic {L : BoxParams} (P : PhysicalParams) (ψ : TorusState3D L) : ℝ :=
  (P.hbar ^ 2 / (2 * P.mass)) *
    ((∫ r in L.domain, ‖ψ.grad r 0‖ ^ 2) +
     (∫ r in L.domain, ‖ψ.grad r 1‖ ^ 2) +
     (∫ r in L.domain, ‖ψ.grad r 2‖ ^ 2))
def torusContact {L : BoxParams} (P : PhysicalParams) (ψ : TorusState3D L) : ℝ :=
  (P.g / 2) * (∫ r in L.domain, (‖ψ.psi r‖ ^ 2) ^ 2)
def torusDipolar {L : BoxParams} (P : PhysicalParams) (c0 : ℝ) (ψ : TorusState3D L) : ℝ :=
  (P.Cdd / (2 * L.vol)) *
    (∑' n : Fin 3 → ℤ, if n = 0 then 0 else
      (kHatZSq (L.kVec n) - 1 / 3) * ‖torusRhoHat L ψ.psi n‖ ^ 2) +
    c0 * (torusMass ψ) ^ 2
def torusLHY {L : BoxParams} (P : PhysicalParams) (ψ : TorusState3D L) : ℝ :=
  (2 / 5) * P.gammaQF * (∫ r in L.domain, (‖ψ.psi r‖ ^ 2) ^ ((5 : ℝ) / 2))
def torusEnergy {L : BoxParams} (P : PhysicalParams) (c0 : ℝ) (ψ : TorusState3D L) : ℝ :=
  torusKinetic P ψ + torusContact P ψ + torusDipolar P c0 ψ + torusLHY P ψ
def torusUniformEnergy (L : BoxParams) (P : PhysicalParams) (c0 rhoBar : ℝ) : ℝ :=
  (P.g / 2) * rhoBar ^ 2 * L.vol + c0 * (rhoBar * L.vol) ^ 2 +
    (2 / 5) * P.gammaQF * rhoBar ^ ((5 : ℝ) / 2) * L.vol
def finitePeriodM (P : PhysicalParams) (rhoBar : ℝ) : ℝ :=
  let sr := Real.sqrt (rhoBar / rhoEq P);
  -(alphaEff P * rhoBar ^ 2 / 2) *
    sInf {y : ℝ | ∃ t : ℝ, 0 ≤ t ∧
      y = (2 / 3) * sr * (t ^ 3 + 2 * t ^ 2 + 3 * t + 3 / 2) - (t + 1) ^ 2}
def rho1Avg {L : BoxParams} (ψ : TorusState3D L) (x : ℝ) : ℝ :=
  (L.Ly * L.Lz)⁻¹ *
    intervalIntegral (fun y =>
      intervalIntegral (fun z => ‖ψ.psi (WithLp.toLp 2 ![x, y, z])‖ ^ 2)
        0 L.Lz MeasureTheory.volume)
      0 L.Ly MeasureTheory.volume
def uBar1 {L : BoxParams} (ψ : TorusState3D L) : ℝ :=
  L.Lx⁻¹ * intervalIntegral (fun x => Real.sqrt (rho1Avg ψ x)) 0 L.Lx MeasureTheory.volume
def leggettUpperBound {L : BoxParams} (ψ : TorusState3D L) (rhoBar : ℝ) : ℝ :=
  if IntervalIntegrable (fun x => rhoBar / rho1Avg ψ x) MeasureTheory.volume 0 L.Lx ∧
     (∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioc 0 L.Lx)), 0 < rho1Avg ψ x) then
    (L.Lx⁻¹ * intervalIntegral (fun x => rhoBar / rho1Avg ψ x) 0 L.Lx MeasureTheory.volume)⁻¹
  else 0

/-- Waveguide domain `Ω_wg = [0, L_x) × ℝ²`. -/
def waveguideDomain (Lx : ℝ) : Set Vec3 := {r : Vec3 | 0 ≤ r 0 ∧ r 0 < Lx}
def waveguideRhoHat (Lx : ℝ) (psi : Vec3 → ℂ) (nx : ℤ) (ky kz : ℝ) : ℂ :=
  let k : Vec3 := WithLp.toLp 2 ![2 * Real.pi * (nx : ℝ) / Lx, ky, kz]
  ∫ r in waveguideDomain Lx, Complex.exp (-Complex.I * ((inner ℝ k r : ℝ) : ℂ)) *
    ((‖psi r‖ ^ 2 : ℝ) : ℂ)
def waveguideRhoBar (Lx : ℝ) (psi : Vec3 → ℂ) (y z : ℝ) : ℝ :=
  Lx⁻¹ * intervalIntegral (fun x => ‖psi (WithLp.toLp 2 ![x, y, z])‖ ^ 2)
    0 Lx MeasureTheory.volume

/-- Concrete periodic waveguide state `ψ ∈ Σ_{V,wg}` with `x`-independent confining potential `V(y, z) ≥ 0`.
No kinetic inequality is baked in; weak derivatives tie `grad` directly to `psi`. -/
structure WaveguideState3D (Lx : ℝ) (Vwg : ℝ → ℝ → ℝ) where
  psi : Vec3 → ℂ
  grad : Vec3 → Fin 3 → ℂ
  hLx : 0 < Lx
  hV_nonneg : ∀ y z : ℝ, 0 ≤ Vwg y z
  periodic_x : ∀ r : Vec3, psi (r + Lx • EuclideanSpace.single 0 1) = psi r
  memLp_psi : MeasureTheory.MemLp psi 2 (MeasureTheory.volume.restrict (waveguideDomain Lx))
  memLp_grad : ∀ j : Fin 3,
    MeasureTheory.MemLp (fun r => grad r j) 2 (MeasureTheory.volume.restrict (waveguideDomain Lx))
  weakDeriv : ∀ j : Fin 3, ∀ φ : Vec3 → ℂ,
    ContDiff ℝ 1 φ → (∃ R : ℝ, ∀ r : Vec3, R < (r 1) ^ 2 + (r 2) ^ 2 → φ r = 0) →
    (∀ r : Vec3, φ (r + Lx • EuclideanSpace.single 0 1) = φ r) →
    (∫ r in waveguideDomain Lx, psi r * fderiv ℝ φ r (EuclideanSpace.single j 1)) =
      -(∫ r in waveguideDomain Lx, grad r j * φ r)
  memLp_four : MeasureTheory.MemLp psi 4 (MeasureTheory.volume.restrict (waveguideDomain Lx))
  memLp_five : MeasureTheory.MemLp psi 5 (MeasureTheory.volume.restrict (waveguideDomain Lx))
  integrable_V :
    MeasureTheory.Integrable (fun r : Vec3 => Vwg (r 1) (r 2) * ‖psi r‖ ^ 2)
      (MeasureTheory.volume.restrict (waveguideDomain Lx))

def waveguideEnergy {Lx : ℝ} {Vwg : ℝ → ℝ → ℝ} (P : PhysicalParams)
    (ψ : WaveguideState3D Lx Vwg) : ℝ :=
  (P.hbar ^ 2 / (2 * P.mass)) *
    ((∫ r in waveguideDomain Lx, ‖ψ.grad r 0‖ ^ 2) +
     (∫ r in waveguideDomain Lx, ‖ψ.grad r 1‖ ^ 2) +
     (∫ r in waveguideDomain Lx, ‖ψ.grad r 2‖ ^ 2)) +
  (∫ r in waveguideDomain Lx, Vwg (r 1) (r 2) * ‖ψ.psi r‖ ^ 2) +
  (P.g / 2) * (∫ r in waveguideDomain Lx, (‖ψ.psi r‖ ^ 2) ^ 2) +
  (P.Cdd / (2 * Lx)) *
    (∑' nx : ℤ,
      (∫ ky : ℝ, ∫ kz : ℝ,
        (kHatZSq (WithLp.toLp 2 ![2 * Real.pi * (nx : ℝ) / Lx, ky, kz]) - 1 / 3) *
          ‖waveguideRhoHat Lx ψ.psi nx ky kz‖ ^ 2) / (2 * Real.pi) ^ 2) +
  (2 / 5) * P.gammaQF * (∫ r in waveguideDomain Lx, (‖ψ.psi r‖ ^ 2) ^ ((5 : ℝ) / 2))

/-! ## 7. Collective Modes, Moments, and Thomson--Dirichlet Dual (Theorem 4) -/

def densityMoment (ψ : H1State3D) (F : Vec3 → ℝ) : ℝ := ∫ r : Vec3, F r * rho ψ r
def inertiaRigidY (P : PhysicalParams) (ψ : H1State3D) : ℝ :=
  P.mass * densityMoment ψ (fun r => (r 0) ^ 2 + (r 2) ^ 2)
def inertiaIrrotY (P : PhysicalParams) (ψ : H1State3D) : ℝ :=
  let mx := densityMoment ψ (fun r => (r 0) ^ 2)
  let mz := densityMoment ψ (fun r => (r 2) ^ 2)
  P.mass * (mz - mx) ^ 2 / (mz + mx)
def kappaTrap (P : PhysicalParams) (V : TrapParams) (ψ : H1State3D) : ℝ :=
  P.mass * (V.omegaX ^ 2 - V.omegaZ ^ 2) *
    (densityMoment ψ (fun r => (r 2) ^ 2) - densityMoment ψ (fun r => (r 0) ^ 2))
def kappaDipolar (P : PhysicalParams) (ψ : H1State3D) : ℝ :=
  P.Cdd * ((∫ k : Vec3, (kHatXSq k - kHatZSq k) * ‖rhoHat ψ k‖ ^ 2) / (2 * Real.pi) ^ 3)
def quadrupoleDipolarR (P : PhysicalParams) (ψ : H1State3D) : ℝ :=
  3 * P.Cdd *
    ((∫ k : Vec3, kHatZSq k * (1 - kHatZSq k) * (1 - 3 * kHatZSq k) * ‖rhoHat ψ k‖ ^ 2) /
      (2 * Real.pi) ^ 3)
def scissorsDipolarS (P : PhysicalParams) (ψ : H1State3D) : ℝ :=
  P.Cdd *
    ((∫ k : Vec3, (1 - 2 * kHatZSq k) * (kHatXSq k + kHatZSq k - 8 * kHatXSq k * kHatZSq k) *
      ‖rhoHat ψ k‖ ^ 2) / (2 * Real.pi) ^ 3)
def IsAxisymmetricSpectral (ψ : H1State3D) : Prop :=
  (∫ k : Vec3, kHatXSq k * ‖rhoHat ψ k‖ ^ 2) = (∫ k : Vec3, kHatYSq k * ‖rhoHat ψ k‖ ^ 2) ∧
  (∫ k : Vec3, kHatXSq k * kHatZSq k * ‖rhoHat ψ k‖ ^ 2) =
    (∫ k : Vec3, kHatYSq k * kHatZSq k * ‖rhoHat ψ k‖ ^ 2) ∧
  (∫ k : Vec3, kHatXSq k * (kHatZSq k) ^ 2 * ‖rhoHat ψ k‖ ^ 2) =
    (∫ k : Vec3, kHatYSq k * (kHatZSq k) ^ 2 * ‖rhoHat ψ k‖ ^ 2)
def thomsonSusceptibilityY (P : PhysicalParams) (ψ : H1State3D) : ℝ :=
  sSup {val : ℝ | ∃ χ : Vec3 → ℝ, ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧
    val = P.mass *
      (2 * (∫ r : Vec3, rho ψ r *
          (r 2 * fderiv ℝ χ r (EuclideanSpace.single 0 1) -
           r 0 * fderiv ℝ χ r (EuclideanSpace.single 2 1))) -
       (∫ r : Vec3, rho ψ r *
          ((fderiv ℝ χ r (EuclideanSpace.single 0 1)) ^ 2 +
           (fderiv ℝ χ r (EuclideanSpace.single 1 1)) ^ 2 +
           (fderiv ℝ χ r (EuclideanSpace.single 2 1)) ^ 2)))}

/-! ## 8. Binary Mixtures (Theorem 5) -/

structure BinaryParams where
  hbar : ℝ
  m1 : ℝ
  m2 : ℝ
  g11 : ℝ
  g12 : ℝ
  g22 : ℝ
  d1 : ℝ
  d2 : ℝ
  gammaB : ℝ
  hhbar : 0 < hbar
  hm1 : 0 < m1
  hm2 : 0 < m2
  hgammaB : 0 ≤ gammaB

def binaryDeltaG (B : BinaryParams) : ℝ := B.g12 + Real.sqrt (B.g11 * B.g22)
def gTilde11 (B : BinaryParams) : ℝ := B.g11 - (1 / 3) * B.d1 ^ 2
def gTilde22 (B : BinaryParams) : ℝ := B.g22 - (1 / 3) * B.d2 ^ 2
def gTilde12 (B : BinaryParams) : ℝ := B.g12 - (1 / 3) * B.d1 * B.d2
def binaryKineticFun (B : BinaryParams) (g1 g2 : Vec3 → Fin 3 → ℂ) : ℝ :=
  (B.hbar ^ 2 / (2 * B.m1)) * (gradNormSqFun g1 0 + gradNormSqFun g1 1 + gradNormSqFun g1 2) +
  (B.hbar ^ 2 / (2 * B.m2)) * (gradNormSqFun g2 0 + gradNormSqFun g2 1 + gradNormSqFun g2 2)
def binaryKinetic (B : BinaryParams) (ψ1 ψ2 : H1State3D) : ℝ :=
  binaryKineticFun B ψ1.grad ψ2.grad
def binaryContactIntFun (B : BinaryParams) (p1 p2 : Vec3 → ℂ) : ℝ :=
  ∫ r : Vec3, ((B.g11 / 2) * (rhoFun p1 r) ^ 2 + B.g12 * rhoFun p1 r * rhoFun p2 r +
    (B.g22 / 2) * (rhoFun p2 r) ^ 2)
def binaryContactInt (B : BinaryParams) (ψ1 ψ2 : H1State3D) : ℝ :=
  binaryContactIntFun B ψ1.psi ψ2.psi
def binaryPetrovLHYFun (B : BinaryParams) (p1 p2 : Vec3 → ℂ) : ℝ :=
  (2 / 5) * B.gammaB * (∫ r : Vec3, (B.g11 * rhoFun p1 r + B.g22 * rhoFun p2 r) ^ ((5 : ℝ) / 2))
def binaryPetrovLHY (B : BinaryParams) (ψ1 ψ2 : H1State3D) : ℝ :=
  binaryPetrovLHYFun B ψ1.psi ψ2.psi
def binaryEnergyPetrovFun (B : BinaryParams) (p1 p2 : Vec3 → ℂ) (g1 g2 : Vec3 → Fin 3 → ℂ) : ℝ :=
  binaryKineticFun B g1 g2 + binaryContactIntFun B p1 p2 + binaryPetrovLHYFun B p1 p2
def binaryEnergyPetrov (B : BinaryParams) (ψ1 ψ2 : H1State3D) : ℝ :=
  binaryEnergyPetrovFun B ψ1.psi ψ2.psi ψ1.grad ψ2.grad
def binaryIsoEnergyPetrov (B : BinaryParams) (ψ1 ψ2 : H1State3D) (lam : ℝ) : ℝ :=
  binaryEnergyPetrovFun B (isoScaleFun lam ψ1.psi) (isoScaleFun lam ψ2.psi)
    (isoScaleGrad lam ψ1.grad) (isoScaleGrad lam ψ2.grad)
def IsBinaryScalingStationary (B : BinaryParams) (ψ1 ψ2 : H1State3D) : Prop :=
  HasDerivAt (binaryIsoEnergyPetrov B ψ1 ψ2) 0 1
def nCritBin (B : BinaryParams) (Q3D_L2Sq : ℝ) : ℝ :=
  (5 * Real.sqrt 5 / (3 * Real.sqrt 3 * constCW3 Q3D_L2Sq)) *
    (B.gammaB * (4 * B.g11 * B.g22) ^ ((5 : ℝ) / 4) *
      (B.hbar ^ 2 / Real.sqrt (B.m1 * B.m2)) ^ ((3 : ℝ) / 2) /
      |binaryDeltaG B| ^ ((5 : ℝ) / 2))
def binaryDipolarIntFun (B : BinaryParams) (p1 p2 : Vec3 → ℂ) : ℝ :=
  (1 / 2) * ((∫ k : Vec3,
    (B.g11 + (kHatZSq k - 1 / 3) * B.d1 ^ 2) * ‖rhoHatFun p1 k‖ ^ 2 +
    2 * (B.g12 + (kHatZSq k - 1 / 3) * B.d1 * B.d2) * (rhoHatFun p1 k * star (rhoHatFun p2 k)).re +
    (B.g22 + (kHatZSq k - 1 / 3) * B.d2 ^ 2) * ‖rhoHatFun p2 k‖ ^ 2) / (2 * Real.pi) ^ 3)
def binaryDipolarInt (B : BinaryParams) (ψ1 ψ2 : H1State3D) : ℝ :=
  binaryDipolarIntFun B ψ1.psi ψ2.psi
def binaryDipolarMFFun (B : BinaryParams) (p1 p2 : Vec3 → ℂ) (g1 g2 : Vec3 → Fin 3 → ℂ) : ℝ :=
  binaryKineticFun B g1 g2 + binaryDipolarIntFun B p1 p2
def binaryDipolarMF (B : BinaryParams) (ψ1 ψ2 : H1State3D) : ℝ :=
  binaryDipolarMFFun B ψ1.psi ψ2.psi ψ1.grad ψ2.grad
def binaryDipolarIsoMF (B : BinaryParams) (ψ1 ψ2 : H1State3D) (lam : ℝ) : ℝ :=
  binaryDipolarMFFun B (isoScaleFun lam ψ1.psi) (isoScaleFun lam ψ2.psi)
    (isoScaleGrad lam ψ1.grad) (isoScaleGrad lam ψ2.grad)
def binaryTorusKinetic {L : BoxParams} (B : BinaryParams) (ψ1 ψ2 : TorusState3D L) : ℝ :=
  (B.hbar ^ 2 / (2 * B.m1)) *
    ((∫ r in L.domain, ‖ψ1.grad r 0‖ ^ 2) + (∫ r in L.domain, ‖ψ1.grad r 1‖ ^ 2) +
     (∫ r in L.domain, ‖ψ1.grad r 2‖ ^ 2)) +
  (B.hbar ^ 2 / (2 * B.m2)) *
    ((∫ r in L.domain, ‖ψ2.grad r 0‖ ^ 2) + (∫ r in L.domain, ‖ψ2.grad r 1‖ ^ 2) +
     (∫ r in L.domain, ‖ψ2.grad r 2‖ ^ 2))
def binaryTorusDipolarInt {L : BoxParams} (B : BinaryParams)
    (c0Val : ℝ) (ψ1 ψ2 : TorusState3D L) : ℝ :=
  (1 / (2 * L.vol)) *
    (∑' n : Fin 3 → ℤ, if n = 0 then 0 else
      (B.g11 + (kHatZSq (L.kVec n) - 1 / 3) * B.d1 ^ 2) * ‖torusRhoHat L ψ1.psi n‖ ^ 2 +
      2 * (B.g12 + (kHatZSq (L.kVec n) - 1 / 3) * B.d1 * B.d2) *
        (torusRhoHat L ψ1.psi n * star (torusRhoHat L ψ2.psi n)).re +
      (B.g22 + (kHatZSq (L.kVec n) - 1 / 3) * B.d2 ^ 2) * ‖torusRhoHat L ψ2.psi n‖ ^ 2) +
    c0Val
def binaryTorusDipolarMF {L : BoxParams} (B : BinaryParams)
    (c0Val : ℝ) (ψ1 ψ2 : TorusState3D L) : ℝ :=
  binaryTorusKinetic B ψ1 ψ2 + binaryTorusDipolarInt B c0Val ψ1 ψ2

/-! ## 9. Published External Analytical Theorems (Pure Cited Hypotheses O1--O6) -/

/-- **O1**: Sharp 2D Hardy--Littlewood--Sobolev / `Hdot^{1/2}(ℝ²) ↪ L⁴(ℝ²)` embedding
(Lieb 1983, *Ann. of Math.* 118, Thm 3.1; Lieb--Loss 2001, Thm 4.3 & §8.3). -/
def LiebHLS2D : Prop :=
  ∀ f : MeasureTheory.Lp (α := Vec2) ℂ 2 MeasureTheory.volume,
    MeasureTheory.Integrable
      (fun ξ : Vec2 => ‖ξ‖ * ‖(FourierTransform.fourier f : Vec2 → ℂ) ξ‖ ^ 2)
      MeasureTheory.volume →
    MeasureTheory.MemLp (f : Vec2 → ℂ) 4 MeasureTheory.volume ∧
    (∫ r : Vec2, ‖(f : Vec2 → ℂ) r‖ ^ 4) ≤
      (1 / Real.pi) *
        (2 * Real.pi * ∫ ξ : Vec2, ‖ξ‖ * ‖(FourierTransform.fourier f : Vec2 → ℂ) ξ‖ ^ 2) ^ 2

/-- **O2**: Sharp 2D Weinstein / Gagliardo--Nirenberg inequality
(Weinstein 1983, *Commun. Math. Phys.* 87, Thm B & Prop 2.2). -/
def Weinstein2D (Q2D_L2Sq : ℝ) : Prop :=
  ∀ g : MeasureTheory.Lp (α := Vec2) ℂ 2 MeasureTheory.volume,
    MeasureTheory.Integrable
      (fun ξ : Vec2 => ‖ξ‖ ^ 2 * ‖(FourierTransform.fourier g : Vec2 → ℂ) ξ‖ ^ 2)
      MeasureTheory.volume →
    MeasureTheory.MemLp (g : Vec2 → ℂ) 4 MeasureTheory.volume ∧
    (∫ r : Vec2, ‖(g : Vec2 → ℂ) r‖ ^ 4) ≤
      (2 / Q2D_L2Sq) * (∫ r : Vec2, ‖(g : Vec2 → ℂ) r‖ ^ 2) *
        ((2 * Real.pi) ^ 2 *
          ∫ ξ : Vec2, ‖ξ‖ ^ 2 * ‖(FourierTransform.fourier g : Vec2 → ℂ) ξ‖ ^ 2)

/-- **O3**: Sharp 3D Weinstein / Gagliardo--Nirenberg inequality and radial-decay uniqueness
(Weinstein 1983, *Commun. Math. Phys.* 87, Thm B; Kwong 1989, *Arch. Ration. Mech. Anal.* 105). -/
structure SharpWeinstein3D (Q3D_L2Sq : ℝ) : Prop where
  hQ3D_pos : 0 < Q3D_L2Sq
  bound : ∀ ψ : H1State3D,
    rhoL2Sq ψ ≤ constCW3 Q3D_L2Sq * Real.sqrt (mass ψ) * (gradFullNormSq ψ) ^ ((3 : ℝ) / 2)
  eq_not_const_on_support : ∀ ψ : H1State3D, 0 < mass ψ →
    rhoL2Sq ψ = constCW3 Q3D_L2Sq * Real.sqrt (mass ψ) * (gradFullNormSq ψ) ^ ((3 : ℝ) / 2) →
    ¬ ∃ c : ℝ, ∀ᵐ r ∂MeasureTheory.volume, rho ψ r = 0 ∨ rho ψ r = c

/-- **O4 (Diamagnetic Inequality on `𝕋³_L`)**: Lieb--Loss (2001, Thm 6.17) and
Hoffmann-Ostenhof (1977, Lemma 2): `|ψ| ∈ H¹_per(𝕋³_L)` with `T[|ψ|] ≤ T[ψ]`. -/
def DiamagneticTorus {L : BoxParams} (P : PhysicalParams) (ψ : TorusState3D L) : Prop :=
  ∃ u : TorusState3D L, (∀ r : Vec3, u.psi r = (‖ψ.psi r‖ : ℂ)) ∧
    torusKinetic P u ≤ torusKinetic P ψ

/-- **O4 (Diamagnetic Inequality on Waveguide `Ω_wg`)**: Lieb--Loss (2001, Thm 6.17):
`|ψ| ∈ Σ_{V,wg}` with `|∇|ψ|| ≤ |∇ψ|` a.e. -/
def DiamagneticWaveguide {Lx : ℝ} {Vwg : ℝ → ℝ → ℝ} (ψ : WaveguideState3D Lx Vwg) : Prop :=
  ∃ u : WaveguideState3D Lx Vwg,
    (∀ r : Vec3, u.psi r = (‖ψ.psi r‖ : ℂ)) ∧
    (∀ j : Fin 3, ∀ᵐ r ∂(MeasureTheory.volume.restrict (waveguideDomain Lx)),
      ‖u.grad r j‖ ≤ ‖ψ.grad r j‖)

/-- **O6 (Pure Rellich--Kondrachov Compact Embedding & Hilbert Weak Compactness in `Σ(ℝ³)`)**:
Cazenave (2003, *Semilinear Schrödinger Equations*, Lemma 9.2.2): every bounded sequence in
`Σ(ℝ³)` has a subsequence converging strongly in `L²(ℝ³) ∩ L⁴(ℝ³)` and weakly in `Σ(ℝ³)`
(weak lower semicontinuity of the Hilbert seminorms `‖∇_⊥ ·‖₂²`, `‖∂_z ·‖₂²`, `∫ V |·|²`).
Strong continuity of `interactionEnergy` is NOT assumed here; it is proved in Lean from `L² ∩ L⁴`
convergence and Plancherel. -/
def CompactEmbeddingSigma (V : TrapParams) : Prop :=
  ∀ (u : ℕ → SigmaState3D),
    (∃ M : ℝ, ∀ n : ℕ, mass (u n).toH1State3D ≤ M ∧
      gradFullNormSq (u n).toH1State3D ≤ M ∧
      (∫ r : Vec3, (V.omegaX ^ 2 * (r 0) ^ 2 + V.omegaY ^ 2 * (r 1) ^ 2 + V.omegaZ ^ 2 * (r 2) ^ 2) *
        rho (u n).toH1State3D r) ≤ M) →
    ∃ (φ : ℕ → ℕ) (ψ_star : SigmaState3D), StrictMono φ ∧
      Filter.Tendsto (fun k => ∫ r : Vec3, ‖(u (φ k)).psi r - ψ_star.psi r‖ ^ 2)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k => ∫ r : Vec3, ‖(u (φ k)).psi r - ψ_star.psi r‖ ^ 4)
        Filter.atTop (nhds 0) ∧
      gradPerpNormSq ψ_star.toH1State3D ≤
        Filter.liminf (fun k => gradPerpNormSq (u (φ k)).toH1State3D) Filter.atTop ∧
      gradNormSq ψ_star.toH1State3D 2 ≤
        Filter.liminf (fun k => gradNormSq (u (φ k)).toH1State3D 2) Filter.atTop ∧
      (∫ r : Vec3, (V.omegaX ^ 2 * (r 0) ^ 2 + V.omegaY ^ 2 * (r 1) ^ 2 + V.omegaZ ^ 2 * (r 2) ^ 2) *
        rho ψ_star.toH1State3D r) ≤
        Filter.liminf (fun k => ∫ r : Vec3,
          (V.omegaX ^ 2 * (r 0) ^ 2 + V.omegaY ^ 2 * (r 1) ^ 2 + V.omegaZ ^ 2 * (r 2) ^ 2) *
            rho (u (φ k)).toH1State3D r) Filter.atTop

/-! ## 10. Pure-Term Parameter Constructors (Comparator-Safe, Zero Tactics) -/

def mkDipolarParams (hbar m g gammaQF ε : ℝ)
    (hh : 0 < hbar) (hm : 0 < m) (hg : 0 < g) (hgam : 0 < gammaQF) : PhysicalParams :=
  ⟨hbar, m, g, 3 * g * max ε 0, gammaQF, hh, hm,
    mul_nonneg (mul_nonneg (le_of_lt (show (0 : ℝ) < 3 from zero_lt_three)) hg.le) (le_max_right ε 0),
    hgam.le⟩

def mkRescaledTrap (omegaBar κ : ℝ) (hwb : 0 < omegaBar) : TrapParams :=
  TrapParams.axisym
    (omegaBar * (max κ 0) ^ (-(1 : ℝ) / 3))
    (omegaBar * (max κ 0) ^ ((2 : ℝ) / 3))
    (mul_nonneg hwb.le (Real.rpow_nonneg (le_max_right κ 0) _))
    (mul_nonneg hwb.le (Real.rpow_nonneg (le_max_right κ 0) _))

def mkEffBinaryParams (B : BinaryParams) (g0 m0 : ℝ) (hg0 : 0 < g0) (hm0 : 0 < m0) :
    PhysicalParams :=
  ⟨B.hbar, m0, -(|binaryDeltaG B| / 2), 0, B.gammaB * g0 ^ ((5 : ℝ) / 2),
    B.hhbar, hm0, le_rfl, mul_nonneg B.hgammaB (Real.rpow_nonneg hg0.le _)⟩

end DipolarFluid
end
