import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_H1
import Mathlib.Tactic

/-!
# Proof of Exponential Grönwall Closure for Enstrophy on [0, T)

Author: Efim S. Markov (ORCID: 0009-0005-2235-5464)
Credit: @fomamarkov-creator

Proves `OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_H1.H2`,
showing that any continuous non-negative function `Z : ℝ → ℝ` on `[0, T)` satisfying the
integral Grönwall inequality `Z(t) ≤ Z₀ + ∫ s in 0..t, K(s) * Z(s)` with continuous `K(s) ≥ 0`
and `∫ s in 0..t, K(s) ≤ M_K` is uniformly bounded by `E₁ = Z₀ * Real.exp M_K` on `[0, T)`.
-/

open Set MeasureTheory intervalIntegral Real

namespace NSPeriodicGronwallProof

lemma gronwall_integral_bound {T : ℝ} (_hT : 0 < T)
    {Z K : ℝ → ℝ} {Z₀ M_K : ℝ}
    (hZ_cont : ContinuousOn Z (Ico 0 T))
    (hK_cont : ContinuousOn K (Ico 0 T))
    (hK_nn : ∀ t ∈ Ico 0 T, 0 ≤ K t)
    (hZ₀ : 0 ≤ Z₀)
    (_hMK : 0 ≤ M_K)
    (hK_int : ∀ t ∈ Ico 0 T, (∫ s in (0 : ℝ)..t, K s) ≤ M_K)
    (hZ_ineq : ∀ t ∈ Ico 0 T, Z t ≤ Z₀ + ∫ s in (0 : ℝ)..t, K s * Z s) :
    ∀ t ∈ Ico 0 T, Z t ≤ Z₀ * Real.exp M_K := by
  intro t ht
  let b := (t + T) / 2
  have htb : t < b := by dsimp [b]; linarith [ht.2]
  have hbT : b < T := by dsimp [b]; linarith [ht.2]
  have hb0 : 0 ≤ b := by linarith [ht.1, htb]
  have hsub : Icc 0 b ⊆ Ico 0 T := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 hbT⟩
  have hKZ_cont : ContinuousOn (fun s => K s * Z s) (Icc 0 b) :=
    (hK_cont.mono hsub).mul (hZ_cont.mono hsub)
  have hK_cont_b : ContinuousOn K (Icc 0 b) := hK_cont.mono hsub
  have hKZ_ioo : ContinuousOn (fun s => K s * Z s) (Ioo 0 b) := hKZ_cont.mono Ioo_subset_Icc_self
  have hK_ioo : ContinuousOn K (Ioo 0 b) := hK_cont_b.mono Ioo_subset_Icc_self
  let W : ℝ → ℝ := fun r => Z₀ + ∫ s in (0 : ℝ)..r, K s * Z s
  let A : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, K s
  let F : ℝ → ℝ := fun r => W r * Real.exp (-A r)
  have hW_deriv : ∀ r ∈ Ioo 0 b, HasDerivAt W (K r * Z r) r := by
    intro r hr
    have hint : IntervalIntegrable (fun s => K s * Z s) volume 0 r :=
      (hKZ_cont.mono (uIcc_subset_Icc ⟨le_refl 0, hb0⟩ ⟨hr.1.le, hr.2.le⟩)).intervalIntegrable
    have h1 := integral_hasDerivAt_right hint
      (hKZ_ioo.stronglyMeasurableAtFilter isOpen_Ioo r hr)
      (hKZ_ioo.continuousAt (Ioo_mem_nhds hr.1 hr.2))
    simpa [W] using h1.const_add Z₀
  have hA_deriv : ∀ r ∈ Ioo 0 b, HasDerivAt A (K r) r := by
    intro r hr
    have hint : IntervalIntegrable K volume 0 r :=
      (hK_cont_b.mono (uIcc_subset_Icc ⟨le_refl 0, hb0⟩ ⟨hr.1.le, hr.2.le⟩)).intervalIntegrable
    exact integral_hasDerivAt_right hint
      (hK_ioo.stronglyMeasurableAtFilter isOpen_Ioo r hr)
      (hK_ioo.continuousAt (Ioo_mem_nhds hr.1 hr.2))
  have hF_deriv : ∀ r ∈ Ioo 0 b,
      HasDerivAt F ((K r * Z r - K r * W r) * Real.exp (-A r)) r := by
    intro r hr
    have he := ((hA_deriv r hr).neg).exp
    have hp := (hW_deriv r hr).mul he
    convert hp using 1
    dsimp only [Pi.neg_apply]
    ring
  have hF_cont : ContinuousOn F (Icc 0 b) := by
    have hint_w : IntegrableOn (fun s => K s * Z s) (uIcc 0 b) :=
      (hKZ_cont.mono (by simp [hb0])).integrableOn_Icc
    have hint_a : IntegrableOn K (uIcc 0 b) :=
      (hK_cont_b.mono (by simp [hb0])).integrableOn_Icc
    have hW_c : ContinuousOn W (Icc 0 b) :=
      continuousOn_const.add ((continuousOn_primitive_interval hint_w).mono (by simp [hb0]))
    have hA_c : ContinuousOn A (Icc 0 b) :=
      (continuousOn_primitive_interval hint_a).mono (by simp [hb0])
    exact hW_c.mul (Real.continuous_exp.comp_continuousOn hA_c.neg)
  have hF_anti : AntitoneOn F (Icc 0 b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 b) hF_cont
      (fun r hr => (hF_deriv r (by simpa [interior_Icc] using hr)).differentiableAt.differentiableWithinAt) fun r hr => ?_
    have hr' : r ∈ Ioo 0 b := by simpa [interior_Icc] using hr
    rw [(hF_deriv r hr').deriv]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
    have hZW : Z r ≤ W r := hZ_ineq r (hsub ⟨hr'.1.le, hr'.2.le⟩)
    have hKr : 0 ≤ K r := hK_nn r (hsub ⟨hr'.1.le, hr'.2.le⟩)
    nlinarith
  have hF_le : F t ≤ F 0 := hF_anti ⟨le_refl 0, hb0⟩ ⟨ht.1, htb.le⟩ ht.1
  have hF0 : F 0 = Z₀ := by simp [F, W, A]
  rw [hF0] at hF_le
  have hZt : Z t ≤ W t := hZ_ineq t ht
  have hWt : W t ≤ Z₀ * Real.exp (A t) := by
    have hpos := Real.exp_pos (A t)
    have hmul := mul_le_mul_of_nonneg_right hF_le hpos.le
    have hcancel : F t * Real.exp (A t) = W t := by
      dsimp [F]
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    linarith
  exact hZt.trans (hWt.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hK_int t ht)) hZ₀))

end NSPeriodicGronwallProof

open NSPeriodicGronwallProof

theorem OMA.solution :
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_H1.H2 := by
  intro T hT Z K Z₀ M_K hZ_cont hK_cont _hZ_nn hK_nn hZ₀ hMK hK_int hZ_ineq
  refine ⟨Z₀ * Real.exp M_K, mul_nonneg hZ₀ (Real.exp_pos M_K).le, ?_⟩
  exact gronwall_integral_bound hT hZ_cont hK_cont hK_nn hZ₀ hMK hK_int hZ_ineq
