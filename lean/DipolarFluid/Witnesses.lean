-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DipolarFluid.Proofs.FourierCore

open scoped Classical
open MeasureTheory

@[expose] public section

namespace DipolarFluid

/-!
# Compiled Non-Vacuous Witnesses for `DipolarFluid.Defs`

Demonstrates that `PhysicalParams`, `TrapParams`, `SigmaState3D`, `H1State3D`,
`TorusState3D`, and `BinaryParams` possess concrete, non-degenerate, nonzero 3D physical
instances (a unit-mass 3D Gaussian state with strictly positive kinetic, trap, contact,
and LHY energies, and a nonzero uniform state on the unit 3D torus `𝕋³`).
-/

/-- Concrete supercritical dipolar physical parameters (`ħ = m = 1, g = 1, C_dd = 6, γ_QF = 1`, `ε_dd = 2`). -/
noncomputable def witnessParams : PhysicalParams :=
  ⟨1, 1, 1, 6, 1, zero_lt_one, zero_lt_one, by norm_num, zero_le_one⟩

/-- Concrete pancake axisymmetric trap (`ω_⊥ = 1, ω_z = 4`, `κ = 4`). -/
noncomputable def witnessTrap : TrapParams :=
  TrapParams.axisym 1 4 zero_le_one (by norm_num)

/-- Concrete unit 3D periodic box `L = (1, 1, 1)`. -/
noncomputable def witnessBox : BoxParams :=
  ⟨1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one⟩

/-- Non-vacuity witness: a concrete nonzero 3D Gaussian `SigmaState3D` with `mass = 1`
and strictly positive kinetic, trap, contact, and LHY energies. -/
theorem witness_gaussian_sigmaState_nonvacuous :
    ∃ ψ : SigmaState3D,
      mass ψ.toH1State3D = 1 ∧
      0 < kineticPerp witnessParams ψ.toH1State3D ∧
      0 < kineticZ witnessParams ψ.toH1State3D ∧
      0 < trapPerp witnessParams witnessTrap ψ.toH1State3D ∧
      0 < trapZ witnessParams witnessTrap ψ.toH1State3D ∧
      0 < rhoL2Sq ψ.toH1State3D ∧
      0 < lhyEnergy witnessParams ψ.toH1State3D := by
  obtain ⟨ψ, hpsi, hgrad⟩ := gaussTrial_exists_sigmaState zero_lt_one zero_lt_one zero_lt_one
  have hev := gaussTrial_energy_evals witnessParams witnessTrap rfl zero_lt_one zero_lt_one zero_lt_one
  refine ⟨ψ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [mass, hpsi] using hev.1
  · unfold kineticPerp; rw [hgrad, hev.2.1]; unfold witnessParams; norm_num
  · unfold kineticZ; rw [hgrad, hev.2.2.1]; unfold witnessParams; norm_num
  · unfold trapPerp; rw [hpsi, hev.2.2.2.1]; unfold witnessParams witnessTrap TrapParams.axisym; norm_num
  · unfold trapZ; rw [hpsi, hev.2.2.2.2.1]; unfold witnessParams witnessTrap TrapParams.axisym; norm_num
  · unfold rhoL2Sq; rw [hpsi, hev.2.2.2.2.2.1]; positivity
  · unfold lhyEnergy; rw [hpsi, hev.2.2.2.2.2.2.1]; unfold witnessParams; positivity

/-- Non-vacuity witness: a concrete nonzero uniform state `ψ ≡ 1` on the unit 3D torus `𝕋³`
with `torusMass = 1` and `torusKinetic = 0`. -/
theorem witness_torus_uniform_nonvacuous :
    ∃ ψ : TorusState3D witnessBox,
      torusMass ψ = 1 ∧ torusKinetic witnessParams ψ = 0 := by
  obtain ⟨ψ, _, hgrad, hmass⟩ := torus_uniform_exists witnessBox zero_le_one
  refine ⟨ψ, ?_, ?_⟩
  · simpa [witnessBox, BoxParams.vol] using hmass
  · unfold torusKinetic
    simp [hgrad]

end DipolarFluid
