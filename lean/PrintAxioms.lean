-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DipolarFluid

/-!
Type checks and axiom printouts of all 19 public paper statements in
`DipolarFluid.Paper.Statements`. Every statement depends solely on Lean's
three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

#check @DipolarFluid.lemma_0_a_axial_cone
#print axioms DipolarFluid.lemma_0_a_axial_cone
#check @DipolarFluid.lemma_0_b_shear_virial
#print axioms DipolarFluid.lemma_0_b_shear_virial
#check @DipolarFluid.theorem_1_a_prolateness
#print axioms DipolarFluid.theorem_1_a_prolateness
#check @DipolarFluid.theorem_1_b_weinstein_floors
#print axioms DipolarFluid.theorem_1_b_weinstein_floors
#check @DipolarFluid.theorem_1_c_dipolar_sharpening
#print axioms DipolarFluid.theorem_1_c_dipolar_sharpening
#check @DipolarFluid.theorem_1_d_energy_bracket
#print axioms DipolarFluid.theorem_1_d_energy_bracket
#check @DipolarFluid.corollary_1_1_corridors
#print axioms DipolarFluid.corollary_1_1_corridors
#check @DipolarFluid.theorem_2_a_unbounded_below
#print axioms DipolarFluid.theorem_2_a_unbounded_below
#check @DipolarFluid.theorem_2_b_pancake_barrier_and_minimizer
#print axioms DipolarFluid.theorem_2_b_pancake_barrier_and_minimizer
#check @DipolarFluid.theorem_2_c_contact_collapse
#print axioms DipolarFluid.theorem_2_c_contact_collapse
#check @DipolarFluid.theorem_3_a_no_modulation
#print axioms DipolarFluid.theorem_3_a_no_modulation
#check @DipolarFluid.theorem_3_b_uniformity_threshold
#print axioms DipolarFluid.theorem_3_b_uniformity_threshold
#check @DipolarFluid.theorem_3_c_finite_period_and_leggett
#print axioms DipolarFluid.theorem_3_c_finite_period_and_leggett
#check @DipolarFluid.theorem_4_a_breathing_bounds
#print axioms DipolarFluid.theorem_4_a_breathing_bounds
#check @DipolarFluid.theorem_4_b_compass_tilt_and_inertia
#print axioms DipolarFluid.theorem_4_b_compass_tilt_and_inertia
#check @DipolarFluid.theorem_4_c_hyperbolic_scissors
#print axioms DipolarFluid.theorem_4_c_hyperbolic_scissors
#check @DipolarFluid.theorem_5_a_density_lock
#print axioms DipolarFluid.theorem_5_a_density_lock
#check @DipolarFluid.theorem_5_b_binary_floor
#print axioms DipolarFluid.theorem_5_b_binary_floor
#check @DipolarFluid.theorem_5_c_dipolar_trichotomy
#print axioms DipolarFluid.theorem_5_c_dipolar_trichotomy
#check @DipolarFluid.witness_gaussian_sigmaState_nonvacuous
#print axioms DipolarFluid.witness_gaussian_sigmaState_nonvacuous
#check @DipolarFluid.witness_torus_uniform_nonvacuous
#print axioms DipolarFluid.witness_torus_uniform_nonvacuous
