import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H3.R1 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H3
-- Credit: @fomamarkov-creator

/-!
# Reduction of Finite Spectral Cutoff to Vacuum Collapse and Boundary Uniqueness
Author: Efim S. Markov (ORCID: 0009-0005-2235-5464)

Decomposes `OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1.H3` into two steps:
1. `H1` (proved): If the energy–momentum projection vanishes on `(0, m + 1)` for all `m : ℕ`,
   then every state collapses to a scalar multiple of the vacuum and all two-point Wightman
   vacuum expectations of `centeredTrace` vanish.
2. `H2`: Streater–Wightman boundary uniqueness in `orderedTube 2` implying `T.traceTwo r = 0`
   and contradicting `T.nonfree` (`TraceTest.shortDistance`).
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills

/-- Step 1: Vanishing of all two-point Wightman vacuum expectations of `centeredTrace`
when every finite energy band `(0, m + 1)` has zero spectral projection. -/
def H1 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C) (k : ℕ),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    (∀ m : ℕ, T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < (m : ℝ) + 1} = 0) →
    ∀ f₁ f₂ : TestFunction,
      T.theory.fields.vacuumExpectation
        ![T.toLabel 4 T.centeredTrace, T.toLabel 4 T.centeredTrace] ![f₁, f₂] = 0

/-- Step 2: Boundary uniqueness on `orderedTube 2` yielding a contradiction with `TraceTest`
whenever all two-point Wightman expectations of `centeredTrace` vanish. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C) (k : ℕ),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    (∀ f₁ f₂ : TestFunction,
      T.theory.fields.vacuumExpectation
        ![T.toLabel 4 T.centeredTrace, T.toLabel 4 T.centeredTrace] ![f₁, f₂] = 0) →
    False

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1.H3 := by
  intro h1 h2 g C order T k hn hsimple hreg hord hprop hcurv hstress _
  by_contra hnone
  push_neg at hnone
  exact h2 g C order T k hn hsimple hreg hord hprop hcurv hstress
    (h1 g C order T k hn hsimple hreg hord hprop hcurv hstress hnone)

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1



