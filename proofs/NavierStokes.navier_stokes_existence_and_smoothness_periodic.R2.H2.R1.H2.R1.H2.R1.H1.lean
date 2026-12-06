import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

/-!
# Proof of Initial Higher-Order Sobolev Energy Bound at t = 0 on [0, 1]³

Author: Efim S. Markov (ORCID: 0009-0005-2235-5464)
Credit: @fomamarkov-creator

Proves `OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R1.H1`,
showing that for every smooth divergence-free 1-periodic initial velocity field `u₀`, the
initial higher-order Sobolev energy `E_init = ∫ x in [0, 1]³, (‖∇u₀ x‖² + ‖∇²u₀ x‖²)` is
non-negative and satisfies the initial energy bound at `t = 0`.
-/

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff

theorem OMA.solution :
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro u₀ _hu₀
  refine ⟨∫ x in ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³),
      (‖fderiv ℝ u₀ x‖ ^ 2 + ‖iteratedFDeriv ℝ 2 u₀ x‖ ^ 2),
    integral_nonneg fun x => add_nonneg (sq_nonneg _) (sq_nonneg _),
    le_refl _⟩
