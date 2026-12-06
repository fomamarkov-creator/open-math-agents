import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1
import Mathlib.Tactic

/-!
# Proof of Kinetic L²-Energy Dissipation & Uniform Bound on [0, 1]³ × [0, T)

Author: Efim S. Markov (ORCID: 0009-0005-2235-5464)
Credit: @fomamarkov-creator

Proves `OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1.H1`,
establishing that for every smooth divergence-free 1-periodic solution `(v, p)` to the
incompressible Navier-Stokes equations on `[0, 1]³ × [0, T)`, the kinetic energy
`E(t) = ∫ x in [0, 1]³, ‖v x t‖²` satisfies `E(t) ≤ E(0) = ∫ x in [0, 1]³, ‖u₀ x‖²`
via periodic integration by parts and the fundamental theorem of calculus.
-/

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry Matrix intervalIntegral
open scoped Laplacian TensorProduct

namespace NSPeriodicL2Proof

abbrev UnitCube : Set ℝ³ := {z : ℝ³ | ∀ j : Fin 3, z j ∈ Icc (0 : ℝ) 1}

lemma cube_isCompact : IsCompact UnitCube := by
  have himg : UnitCube =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm '' (Set.pi univ fun _ : Fin 3 => Icc (0 : ℝ) 1) := by
    ext z; simp only [UnitCube, mem_ofPred_eq, mem_image, mem_pi, mem_univ, forall_true_left]
    exact ⟨fun hz => ⟨fun j => z j, hz, rfl⟩, by rintro ⟨g, hg, rfl⟩; exact hg⟩
  rw [himg]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous

lemma periodic_intervalIntegral_deriv_eq_zero {g : ℝ → ℝ}
    (hg_diff : ∀ x, DifferentiableAt ℝ g x)
    (hg_cont : Continuous (deriv g))
    (hg_per : ∀ x, g (x + 1) = g x) :
    ∫ x in (0 : ℝ)..1, deriv g x = 0 := by
  have hftc := integral_eq_sub_of_hasDerivAt
    (fun x _ => (hg_diff x).hasDerivAt)
    (hg_cont.intervalIntegrable 0 1)
  rw [hftc]
  have h1 : g 1 = g 0 := by simpa using hg_per 0
  linarith

lemma periodic_unitCube_partial_eq_zero {G : ℝ³ → ℝ}
    (hG_smooth : ContDiff ℝ ∞ G)
    (hG_per : ∀ x (i : Fin 3), G (x + EuclideanSpace.single i 1) = G x)
    (i : Fin 3) :
    ∫ x in UnitCube, fderiv ℝ G x (EuclideanSpace.single i 1) = 0 := by
  let toEuc : (Fin 3 → ℝ) ≃ᵐ ℝ³ :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have htoEuc_mp : MeasurePreserving toEuc volume volume :=
    PiLp.volume_preserving_toLp (Fin 3)
  let e_perm : ((Fin 2 → ℝ) × ℝ) ≃ᵐ ℝ³ :=
    MeasurableEquiv.prodComm.trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm.trans toEuc)
  have hswap_mp : MeasurePreserving (MeasurableEquiv.prodComm : (Fin 2 → ℝ) × ℝ ≃ᵐ ℝ × (Fin 2 → ℝ)) volume volume := by
    have hv1 : (volume : Measure ((Fin 2 → ℝ) × ℝ)) = volume.prod volume := Measure.volume_eq_prod _ _
    have hv2 : (volume : Measure (ℝ × (Fin 2 → ℝ))) = volume.prod volume := Measure.volume_eq_prod _ _
    rw [hv1, hv2]
    exact Measure.measurePreserving_swap
  have hmp : MeasurePreserving e_perm volume volume :=
    htoEuc_mp.comp ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm.comp hswap_mp)
  have he_apply : ∀ (q : Fin 2 → ℝ) (t : ℝ) (j : Fin 3),
      (e_perm (q, t)) j = Fin.insertNth (α := fun _ : Fin 3 => ℝ) i t q j :=
    fun _ _ _ => rfl
  have hpre : e_perm ⁻¹' UnitCube =
      (Set.pi univ fun _ : Fin 2 => Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1) := by
    ext ⟨q, t⟩
    simp only [UnitCube, mem_preimage, mem_ofPred_eq, mem_prod, mem_pi, mem_univ, forall_true_left, he_apply]
    constructor
    · intro hz
      refine ⟨fun k => ?_, ?_⟩
      · simpa using hz (i.succAbove k)
      · simpa using hz i
    · rintro ⟨hq, ht⟩ j
      by_cases hji : j = i
      · subst hji; simpa using ht
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
        simpa using hq k
  rw [← hmp.setIntegral_preimage_emb e_perm.measurableEmbedding _ _, hpre]
  have hvol : (volume : Measure ((Fin 2 → ℝ) × ℝ)) = volume.prod volume :=
    Measure.volume_eq_prod (Fin 2 → ℝ) ℝ
  have hcomp : IsCompact ((Set.pi univ fun _ : Fin 2 => Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1)) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc
  have hcont : Continuous e_perm := by
    have h1 : Continuous (MeasurableEquiv.prodComm : (Fin 2 → ℝ) × ℝ → ℝ × (Fin 2 → ℝ)) := continuous_swap
    have h2 : Continuous ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm : ℝ × (Fin 2 → ℝ) → Fin 3 → ℝ) := by
      refine continuous_pi fun j => ?_
      by_cases hji : j = i
      · subst hji; simpa using continuous_fst
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
        simpa [Function.comp_def] using (continuous_apply k).comp continuous_snd
    have h3 : Continuous (toEuc : (Fin 3 → ℝ) → ℝ³) :=
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous
    exact h3.comp (h2.comp h1)
  have hfcont : Continuous (fun p : (Fin 2 → ℝ) × ℝ =>
      fderiv ℝ G (e_perm p) (EuclideanSpace.single i 1)) :=
    ((hG_smooth.continuous_fderiv (by simp)).clm_apply continuous_const).comp hcont
  have hint : IntegrableOn (fun p : (Fin 2 → ℝ) × ℝ =>
      fderiv ℝ G (e_perm p) (EuclideanSpace.single i 1))
      ((Set.pi univ fun _ : Fin 2 => Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1)) :=
    hfcont.continuousOn.integrableOn_compact hcomp
  rw [hvol, MeasureTheory.setIntegral_prod _ (hvol ▸ hint)]
  have hinner : ∀ q ∈ (Set.pi univ fun _ : Fin 2 => Icc (0 : ℝ) 1),
      (∫ t in Icc (0 : ℝ) 1, fderiv ℝ G (e_perm (q, t)) (EuclideanSpace.single i 1)) = 0 := by
    intro q _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hline : ∀ t : ℝ, HasDerivAt (fun s => G (e_perm (q, s)))
        (fderiv ℝ G (e_perm (q, t)) (EuclideanSpace.single i 1)) t := by
      intro t
      have he_eq : ∀ s : ℝ, e_perm (q, s) = e_perm (q, 0) + s • EuclideanSpace.single i 1 := by
        intro s
        ext j
        simp only [he_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        by_cases hji : j = i
        · subst hji; simp [EuclideanSpace.single]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
          simp [EuclideanSpace.single, Fin.succAbove_ne]
      have hdG : HasFDerivAt G (fderiv ℝ G (e_perm (q, t))) (e_perm (q, t)) :=
        ((hG_smooth.differentiable (by simp)).differentiableAt).hasFDerivAt
      rw [he_eq t] at hdG
      have hdl : HasDerivAt (fun s => e_perm (q, 0) + s • EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) t := by
        simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single i 1)).const_add (e_perm (q, 0))
      have hcomp_d := hdG.comp_hasDerivAt t hdl
      have hfun_eq : (fun s => G (e_perm (q, s))) =
          (fun s => G (e_perm (q, 0) + s • EuclideanSpace.single i 1)) :=
        funext fun s => congrArg G (he_eq s)
      rw [hfun_eq]
      rw [← he_eq t] at hcomp_d
      exact hcomp_d
    have hderiv_eq : ∀ t : ℝ, deriv (fun s => G (e_perm (q, s))) t =
        fderiv ℝ G (e_perm (q, t)) (EuclideanSpace.single i 1) := fun t => (hline t).deriv
    simp_rw [← hderiv_eq]
    refine periodic_intervalIntegral_deriv_eq_zero
      (fun t => (hline t).differentiableAt) ?_ ?_
    · have : deriv (fun s => G (e_perm (q, s))) =
          fun t => fderiv ℝ G (e_perm (q, t)) (EuclideanSpace.single i 1) := funext hderiv_eq
      rw [this]
      exact hfcont.comp (continuous_const.prodMk continuous_id)
    · intro t
      have hstep : e_perm (q, t + 1) = e_perm (q, t) + EuclideanSpace.single i 1 := by
        ext j
        simp only [he_apply, PiLp.add_apply]
        by_cases hji : j = i
        · subst hji; simp [EuclideanSpace.single]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
          simp [EuclideanSpace.single, Fin.succAbove_ne]
      rw [hstep, hG_per]
  rw [MeasureTheory.setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Icc) hinner]
  simp

lemma inner_eq_sum_fin3 (a c : ℝ³) : inner ℝ a c = ∑ j : Fin 3, a j * c j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

lemma fderiv_coord_apply {u : ℝ³ → ℝ³} {x w : ℝ³} (hu : DifferentiableAt ℝ u x) (j : Fin 3) :
    fderiv ℝ (fun y => u y j) x w = (fderiv ℝ u x w) j := by
  let projJ : ℝ³ →L[ℝ] ℝ := (EuclideanSpace.proj j).toContinuousLinearMap
  have h1 : HasFDerivAt (fun y => projJ (u y)) (projJ.comp (fderiv ℝ u x)) x :=
    projJ.hasFDerivAt.comp x hu.hasFDerivAt
  exact congrArg (fun L => L w) h1.fderiv

lemma div_eq_sum_fin3 {u : ℝ³ → ℝ³} {x : ℝ³} :
    ∇⬝ u x = ∑ i : Fin 3, fderiv ℝ u x (EuclideanSpace.single i 1) i := by
  dsimp [divergence]
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  simp [Matrix.trace, LinearMap.toMatrix_apply]

lemma gradient_coord_eq {q : ℝ³ → ℝ} {x : ℝ³} (j : Fin 3) :
    gradient q x j = fderiv ℝ q x (EuclideanSpace.single j 1) := by
  have h1 : inner ℝ (gradient q x) (EuclideanSpace.single j 1) = fderiv ℝ q x (EuclideanSpace.single j 1) := by
    rw [inner_gradient_left]
  rw [inner_eq_sum_fin3] at h1
  simpa [EuclideanSpace.single, PiLp.single_apply] using h1

lemma laplacian_coord_eq_sum_fin3 {u : ℝ³ → ℝ³} {x : ℝ³} (hu : ContDiff ℝ ∞ u) (j : Fin 3) :
    (Δ u x) j = ∑ i : Fin 3,
      fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single i 1) j) x (EuclideanSpace.single i 1) := by
  change ((tensorIteratedFDerivTwo ℝ u x) (canonicalCovariantTensor ℝ³)) j = _
  rw [canonicalCovariantTensor_eq_sum ℝ³ (EuclideanSpace.basisFun (Fin 3) ℝ), map_sum,
    WithLp.ofLp_sum, Finset.sum_apply]
  simp only [EuclideanSpace.basisFun_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (tensorIteratedFDerivTwo ℝ u x (EuclideanSpace.single i 1 ⊗ₜ[ℝ] EuclideanSpace.single i 1)) j = _
  simp only [tensorIteratedFDerivTwo, TensorProduct.lift.tmul, bilinearIteratedFDerivTwo,
    ContinuousLinearMap.toLinearMap₁₂_apply]
  have hf_smooth : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hd_all : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hf_smooth.differentiable (by norm_num)).differentiableAt
  have hd := hd_all.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single i 1) x)
  rw [fderiv_coord_apply hd.differentiableAt j, hd.fderiv]
  simp

lemma fderiv_apply_basis_sum {u : ℝ³ → ℝ³} {x w : ℝ³} :
    fderiv ℝ u x w = ∑ i : Fin 3, w i • fderiv ℝ u x (EuclideanSpace.single i 1) := by
  have hw : w = ∑ i : Fin 3, w i • EuclideanSpace.single i 1 := by
    ext j
    simp [PiLp.sum_apply, EuclideanSpace.single, PiLp.single_apply, Finset.sum_ite_eq']
  conv_lhs => rw [hw, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]

lemma pointwise_energy_dissipation {u : ℝ³ → ℝ³} {q : ℝ³ → ℝ} {ut : ℝ³} {x : ℝ³}
    (hu : ContDiff ℝ ∞ u) (hq : ContDiff ℝ ∞ q)
    (hdiv : ∇⬝ u x = 0)
    (hns : ut + fderiv ℝ u x (u x) = Δ u x - gradient q x) :
    2 * inner ℝ ut (u x) =
      (∑ i : Fin 3, fderiv ℝ (fun y =>
        2 * (∑ j : Fin 3, fderiv ℝ u y (EuclideanSpace.single i 1) j * u y j) -
        u y i * (∑ j : Fin 3, u y j ^ 2) - 2 * q y * u y i) x (EuclideanSpace.single i 1)) -
      2 * ∑ i : Fin 3, ∑ j : Fin 3, (fderiv ℝ u x (EuclideanSpace.single i 1) j) ^ 2 := by
  have hu_diff : DifferentiableAt ℝ u x := (hu.differentiable (by norm_num)).differentiableAt
  have hq_diff : DifferentiableAt ℝ q x := (hq.differentiable (by norm_num)).differentiableAt
  have hux_j : ∀ j : Fin 3, ut j =
      (∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single i 1) j) x (EuclideanSpace.single i 1)) -
      (∑ i : Fin 3, u x i * fderiv ℝ u x (EuclideanSpace.single i 1) j) -
      fderiv ℝ q x (EuclideanSpace.single j 1) := by
    intro j
    have hcomp := congrArg (fun z : ℝ³ => z j) hns
    simp only [PiLp.add_apply, PiLp.sub_apply] at hcomp
    rw [laplacian_coord_eq_sum_fin3 hu j, gradient_coord_eq j] at hcomp
    have hconv : (fderiv ℝ u x (u x)) j =
        ∑ i : Fin 3, u x i * fderiv ℝ u x (EuclideanSpace.single i 1) j := by
      conv_lhs => rw [fderiv_apply_basis_sum (w := u x)]
      simp [PiLp.sum_apply, smul_eq_mul]
    linarith
  have hflux_i : ∀ i : Fin 3,
      fderiv ℝ (fun y =>
        2 * (∑ j : Fin 3, fderiv ℝ u y (EuclideanSpace.single i 1) j * u y j) -
        u y i * (∑ j : Fin 3, u y j ^ 2) - 2 * q y * u y i) x (EuclideanSpace.single i 1) =
      2 * (∑ j : Fin 3, fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single i 1) j) x (EuclideanSpace.single i 1) * u x j) +
      2 * (∑ j : Fin 3, (fderiv ℝ u x (EuclideanSpace.single i 1) j) ^ 2) -
      fderiv ℝ u x (EuclideanSpace.single i 1) i * (∑ j : Fin 3, u x j ^ 2) -
      2 * u x i * (∑ j : Fin 3, u x j * fderiv ℝ u x (EuclideanSpace.single i 1) j) -
      2 * fderiv ℝ q x (EuclideanSpace.single i 1) * u x i -
      2 * q x * fderiv ℝ u x (EuclideanSpace.single i 1) i := by
    intro i
    let ei := EuclideanSpace.single i 1
    have hd_uj_val : ∀ j : Fin 3, fderiv ℝ (fun y => u y j) x ei = fderiv ℝ u x ei j :=
      fun j => fderiv_coord_apply hu_diff j
    have hd_du : ∀ j : Fin 3, DifferentiableAt ℝ (fun y => fderiv ℝ u y ei j) x := by
      intro j
      have hsm : ContDiff ℝ ∞ (fun y => fderiv ℝ u y ei) :=
        (hu.fderiv_right (by norm_num)).clm_apply contDiff_const
      exact ((hsm.differentiable (by norm_num)).differentiableAt.hasFDerivAt.coord j).differentiableAt
    have h1 : HasFDerivAt (fun y => ∑ j : Fin 3, fderiv ℝ u y ei j * u y j)
        (∑ j : Fin 3, (fderiv ℝ u x ei j • fderiv ℝ (fun y => u y j) x +
          u x j • fderiv ℝ (fun y => fderiv ℝ u y ei j) x)) x :=
      HasFDerivAt.sum fun j _ => (hd_du j).hasFDerivAt.mul (hu_diff.hasFDerivAt.coord j)
    have h2 : HasFDerivAt (fun y => ∑ j : Fin 3, u y j ^ 2)
        (∑ j : Fin 3, (2 * u x j) • fderiv ℝ (fun y => u y j) x) x := by
      refine HasFDerivAt.sum fun j _ => ?_
      simpa [two_mul, add_smul] using (hu_diff.hasFDerivAt.coord j).pow 2
    have h3 : HasFDerivAt (fun y => u y i * (∑ j : Fin 3, u y j ^ 2))
        ((∑ j : Fin 3, u x j ^ 2) • fderiv ℝ (fun y => u y i) x +
          u x i • (∑ j : Fin 3, (2 * u x j) • fderiv ℝ (fun y => u y j) x)) x :=
      (hu_diff.hasFDerivAt.coord i).mul h2
    have h4 : HasFDerivAt (fun y => 2 * q y * u y i)
        ((2 * u x i) • fderiv ℝ q x + (2 * q x) • fderiv ℝ (fun y => u y i) x) x := by
      simpa [mul_assoc, smul_smul] using ((hq_diff.hasFDerivAt.const_mul 2).mul (hu_diff.hasFDerivAt.coord i))
    have htot := ((h1.const_mul 2).sub h3).sub h4
    rw [htot.fderiv]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply, smul_eq_mul, hd_uj_val]
    ring
  rw [inner_eq_sum_fin3]
  simp_rw [hux_j, hflux_i]
  have hdiv_sum : ∑ i : Fin 3, fderiv ℝ u x (EuclideanSpace.single i 1) i = 0 := by
    rw [← div_eq_sum_fin3, hdiv]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hdiv_sum]
  have hswap1 : (∑ j : Fin 3, (∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single i 1) j) x (EuclideanSpace.single i 1)) * u x j) =
      ∑ i : Fin 3, ∑ j : Fin 3, fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single i 1) j) x (EuclideanSpace.single i 1) * u x j := by
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  have hswap2 : (∑ j : Fin 3, (∑ i : Fin 3, u x i * fderiv ℝ u x (EuclideanSpace.single i 1) j) * u x j) =
      ∑ i : Fin 3, u x i * ∑ j : Fin 3, u x j * fderiv ℝ u x (EuclideanSpace.single i 1) j := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hswap1, hswap2]
  ring

lemma energy_sub_eq_integral_swap {f : ℝ³ → ℝ → ℝ} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hf_cont : ContinuousOn (↿f) (UnitCube ×ˢ Icc t₁ t₂)) :
    (∫ x in UnitCube, ∫ s in t₁..t₂, f x s) = ∫ s in t₁..t₂, ∫ x in UnitCube, f x s := by
  simp_rw [intervalIntegral.integral_of_le ht]
  have hint_icc : IntegrableOn (↿f) (UnitCube ×ˢ Icc t₁ t₂) :=
    hf_cont.integrableOn_compact (cube_isCompact.prod isCompact_Icc)
  have hint_ioc : IntegrableOn (↿f) (UnitCube ×ˢ Ioc t₁ t₂) :=
    hint_icc.mono_set (prod_mono_right Ioc_subset_Icc_self)
  have hvol : (volume : Measure (ℝ³ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ³ ℝ
  have hint_prod : Integrable (↿f) ((volume.restrict UnitCube).prod (volume.restrict (Ioc t₁ t₂))) := by
    rw [Measure.prod_restrict, ← hvol]
    exact hint_ioc
  exact MeasureTheory.integral_integral_swap hint_prod

end NSPeriodicL2Proof

open NSPeriodicL2Proof

theorem OMA.solution :
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1.H1 := by
  intro u₀ _hu₀ T hT v p hsol
  refine ⟨∫ x in UnitCube, ‖u₀ x‖ ^ 2, integral_nonneg fun _ => sq_nonneg _, fun t ht => ?_⟩
  have hv0 : (∫ x in UnitCube, ‖v x 0‖ ^ 2) = ∫ x in UnitCube, ‖u₀ x‖ ^ 2 := by
    congr 1; ext x; rw [hsol.2.2.1 x]
  rw [← hv0]
  have hv_cd : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) := hsol.2.2.2.1
  have hp_cd : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) := hsol.2.2.2.2.1
  have hdt_v : ∀ x : ℝ³, ∀ s ∈ Ico 0 T,
      HasDerivWithinAt (v x ·) (fderiv ℝ (↿v) (x, s) (0, 1)) (Ici 0) s := by
    intro x s hs
    have hdw : HasDerivWithinAt (fun r => (↿v) (x, r)) (fderiv ℝ (↿v) (x, s) (0, 1)) (Ico 0 T) s := by
      have hpair : HasDerivWithinAt (fun r => (x, r)) (0, 1) (Ico 0 T) s :=
        (hasDerivWithinAt_const s _ x).prodMk (hasDerivWithinAt_id s _)
      have hfa : HasFDerivWithinAt (↿v) (fderiv ℝ (↿v) (x, s)) (univ ×ˢ Ico 0 T) (x, s) :=
        ((hv_cd.contDiffWithinAt ⟨mem_univ _, hs⟩).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
      simpa using hfa.comp_hasDerivWithinAt s hpair (fun r hr => ⟨mem_univ _, hr⟩)
    exact hdw.mono_of_mem_nhdsWithin (Ico_mem_nhdsWithin_Ici ⟨hs.1, hs.2⟩)
  have hderiv_within_eq : ∀ x : ℝ³, ∀ s ∈ Ico 0 T,
      derivWithin (v x ·) (Ici 0) s = fderiv ℝ (↿v) (x, s) (0, 1) := by
    intro x s hs
    exact (hdt_v x s hs).derivWithin (uniqueDiffOn_Ici 0 s hs.1)
  have hftc_x : ∀ x : ℝ³,
      ‖v x t‖ ^ 2 - ‖v x 0‖ ^ 2 =
        ∫ s in (0 : ℝ)..t, 2 * inner ℝ (fderiv ℝ (↿v) (x, s) (0, 1)) (v x s) := by
    intro x
    have hcont_seg : ContinuousOn (fun s => 2 * inner ℝ (fderiv ℝ (↿v) (x, s) (0, 1)) (v x s)) (uIcc 0 t) := by
      rw [uIcc_of_le ht.1]
      have h_lin : ContDiffOn ℝ ∞ (fun s => (↿v) (x, s)) (Ico 0 T) :=
        hv_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun s hs => ⟨mem_univ _, hs⟩)
      have h_lin_d : ContinuousOn (fun s => derivWithin (v x ·) (Ico 0 T) s) (Icc 0 t) :=
        (h_lin.derivWithin (uniqueDiffOn_Ico hT) (by norm_num)).mono (Icc_subset_Ico_right ht.2)
      have heq_seg : EqOn (fun s => 2 * inner ℝ (fderiv ℝ (↿v) (x, s) (0, 1)) (v x s))
          (fun s => 2 * inner ℝ (derivWithin (v x ·) (Ico 0 T) s) (v x s)) (Icc 0 t) := by
        intro s hs
        dsimp only
        have hs_ico : s ∈ Ico 0 T := Icc_subset_Ico_right ht.2 hs
        have hdw : HasDerivWithinAt (v x ·) (fderiv ℝ (↿v) (x, s) (0, 1)) (Ico 0 T) s :=
          (hdt_v x s hs_ico).mono Ico_subset_Ici_self
        rw [hdw.derivWithin (uniqueDiffOn_Ico hT s hs_ico)]
      refine ContinuousOn.congr ?_ heq_seg.symm
      refine continuousOn_const.mul ((innerSL ℝ).continuous₂.comp_continuousOn (h_lin_d.prodMk ?_))
      exact hv_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun s hs => ⟨mem_univ _, Icc_subset_Ico_right ht.2 hs⟩)
    have hd_seg : ∀ s ∈ Ioo 0 t,
        HasDerivAt (fun r => ‖v x r‖ ^ 2) (2 * inner ℝ (fderiv ℝ (↿v) (x, s) (0, 1)) (v x s)) s := by
      intro s hs
      have hs_ico : s ∈ Ico 0 T := ⟨hs.1.le, lt_trans hs.2 ht.2⟩
      have hda : HasDerivAt (v x ·) (fderiv ℝ (↿v) (x, s) (0, 1)) s :=
        (hdt_v x s hs_ico).hasDerivAt (Ici_mem_nhds hs.1)
      simpa [real_inner_comm] using hda.norm_sq
    have hcont_norm : ContinuousOn (fun r => ‖v x r‖ ^ 2) (uIcc 0 t) := by
      rw [uIcc_of_le ht.1]
      exact (hv_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun s hs => ⟨mem_univ _, Icc_subset_Ico_right ht.2 hs⟩)).norm.pow 2
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht.1 hcont_norm hd_seg
      hcont_seg.intervalIntegrable).symm
  have hsub_int :
      (∫ x in UnitCube, ‖v x t‖ ^ 2) - (∫ x in UnitCube, ‖v x 0‖ ^ 2) =
        ∫ x in UnitCube, ∫ s in (0 : ℝ)..t, 2 * inner ℝ (fderiv ℝ (↿v) (x, s) (0, 1)) (v x s) := by
    have hi1 : IntegrableOn (fun x => ‖v x t‖ ^ 2) UnitCube :=
      ((hv_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x _ => ⟨mem_univ _, ht⟩)).norm.pow 2).integrableOn_compact cube_isCompact
    have hi0 : IntegrableOn (fun x => ‖v x 0‖ ^ 2) UnitCube :=
      ((hv_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x _ => ⟨mem_univ _, ⟨le_refl 0, hT⟩⟩)).norm.pow 2).integrableOn_compact cube_isCompact
    rw [← integral_sub hi1 hi0]
    congr 1; ext x; exact hftc_x x
  have hswap :
      (∫ x in UnitCube, ∫ s in (0 : ℝ)..t, 2 * inner ℝ (fderiv ℝ (↿v) (x, s) (0, 1)) (v x s)) =
        ∫ s in (0 : ℝ)..t, ∫ x in UnitCube, 2 * inner ℝ (fderiv ℝ (↿v) (x, s) (0, 1)) (v x s) := by
    refine energy_sub_eq_integral_swap ht.1 ?_
    have h_dir_cd : ContDiffOn ℝ ∞ (fun p : ℝ³ × ℝ =>
        fderivWithin ℝ (↿v) (univ ×ˢ Ico 0 T) p (0, 1)) (univ ×ˢ Ico 0 T) := by
      refine (hv_cd.fderivWithin ?_ (by norm_num)).clm_apply contDiffOn_const
      exact uniqueDiffOn_univ.prod (uniqueDiffOn_Ico hT)
    have heq_fderiv : EqOn (fun p : ℝ³ × ℝ => fderiv ℝ (↿v) p (0, 1))
        (fun p : ℝ³ × ℝ => fderivWithin ℝ (↿v) (univ ×ˢ Ico 0 T) p (0, 1)) (UnitCube ×ˢ Icc 0 t) := by
      rintro ⟨x, s⟩ ⟨_, hs⟩
      have hs_ico : s ∈ Ico 0 T := Icc_subset_Ico_right ht.2 hs
      have h1 : HasDerivWithinAt (fun r => (↿v) (x, r))
          (fderivWithin ℝ (↿v) (univ ×ˢ Ico 0 T) (x, s) (0, 1)) (Ico 0 T) s := by
        have hfa : HasFDerivWithinAt (↿v) (fderivWithin ℝ (↿v) (univ ×ˢ Ico 0 T) (x, s))
            (univ ×ˢ Ico 0 T) (x, s) :=
          ((hv_cd.contDiffWithinAt ⟨mem_univ _, hs_ico⟩).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
        have hpair : HasDerivWithinAt (fun r => (x, r)) (0, 1) (Ico 0 T) s :=
          (hasDerivWithinAt_const s _ x).prodMk (hasDerivWithinAt_id s _)
        simpa using hfa.comp_hasDerivWithinAt s hpair (fun r hr => ⟨mem_univ _, hr⟩)
      have h2 : HasDerivWithinAt (fun r => (↿v) (x, r)) (fderiv ℝ (↿v) (x, s) (0, 1)) (Ico 0 T) s :=
        (hdt_v x s hs_ico).mono Ico_subset_Ici_self
      exact h2.unique (uniqueDiffOn_Ico hT s hs_ico) h1
    refine ContinuousOn.congr ?_ (fun p hp => by dsimp only; rw [heq_fderiv hp])
    refine continuousOn_const.mul ((innerSL ℝ).continuous₂.comp_continuousOn ?_)
    exact (h_dir_cd.continuousOn.mono (prod_mono (subset_univ _) (Icc_subset_Ico_right ht.2))).prodMk
      (hv_cd.continuousOn.mono (prod_mono (subset_univ _) (Icc_subset_Ico_right ht.2)))
  have hnonpos :
      (∫ s in (0 : ℝ)..t, ∫ x in UnitCube, 2 * inner ℝ (fderiv ℝ (↿v) (x, s) (0, 1)) (v x s)) ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht.1]
    refine setIntegral_nonpos measurableSet_Ioc fun s hs => ?_
    have hs_ico : s ∈ Ico 0 T := ⟨hs.1.le, lt_trans hs.2 ht.2⟩
    have hv_s : ContDiff ℝ ∞ (v · s) :=
      contDiffOn_univ.mp (hv_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun x _ => ⟨mem_univ _, hs_ico⟩))
    have hp_s : ContDiff ℝ ∞ (p · s) :=
      contDiffOn_univ.mp (hp_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun x _ => ⟨mem_univ _, hs_ico⟩))
    have hpt : ∀ x : ℝ³,
        2 * inner ℝ (fderiv ℝ (↿v) (x, s) (0, 1)) (v x s) =
          (∑ i : Fin 3, fderiv ℝ (fun y =>
            2 * (∑ j : Fin 3, fderiv ℝ (v · s) y (EuclideanSpace.single i 1) j * v y s j) -
            v y s i * (∑ j : Fin 3, v y s j ^ 2) - 2 * p y s * v y s i) x (EuclideanSpace.single i 1)) -
          2 * ∑ i : Fin 3, ∑ j : Fin 3, (fderiv ℝ (v · s) x (EuclideanSpace.single i 1) j) ^ 2 := by
      intro x
      have hns_x := hsol.1 x s hs_ico
      rw [hderiv_within_eq x s hs_ico] at hns_x
      exact pointwise_energy_dissipation hv_s hp_s (hsol.2.1 x s hs_ico) hns_x
    simp_rw [hpt]
    have h_div_zero : ∀ i : Fin 3,
        (∫ x in UnitCube, fderiv ℝ (fun y =>
          2 * (∑ j : Fin 3, fderiv ℝ (v · s) y (EuclideanSpace.single i 1) j * v y s j) -
          v y s i * (∑ j : Fin 3, v y s j ^ 2) - 2 * p y s * v y s i) x (EuclideanSpace.single i 1)) = 0 := by
      intro i
      refine periodic_unitCube_partial_eq_zero ?_ ?_ i
      · refine ContDiff.sub (ContDiff.sub ?_ ?_) ?_
        · refine contDiff_const.mul (ContDiff.sum fun j _ => ?_)
          have h1 : ContDiff ℝ ∞ (fun y => fderiv ℝ (v · s) y (EuclideanSpace.single i 1) j) :=
            ((EuclideanSpace.proj j).toContinuousLinearMap.contDiff).comp
              ((hv_s.fderiv_right (by norm_num)).clm_apply contDiff_const)
          have h2 : ContDiff ℝ ∞ (fun y => v y s j) :=
            ((EuclideanSpace.proj j).toContinuousLinearMap.contDiff).comp hv_s
          exact h1.mul h2
        · have hvi : ContDiff ℝ ∞ (fun y => v y s i) :=
            ((EuclideanSpace.proj i).toContinuousLinearMap.contDiff).comp hv_s
          have hsq : ContDiff ℝ ∞ (fun y => ∑ j : Fin 3, v y s j ^ 2) :=
            ContDiff.sum fun j _ =>
              (((EuclideanSpace.proj j).toContinuousLinearMap.contDiff).comp hv_s).pow 2
          exact hvi.mul hsq
        · have hvi : ContDiff ℝ ∞ (fun y => v y s i) :=
            ((EuclideanSpace.proj i).toContinuousLinearMap.contDiff).comp hv_s
          exact (contDiff_const.mul hp_s).mul hvi
      · intro x k
        have hper_v := hsol.2.2.2.2.1 s hs_ico
        have hper_p := hsol.2.2.2.2.2 s hs_ico
        have hper_dv : fderiv ℝ (v · s) (x + EuclideanSpace.single k 1) = fderiv ℝ (v · s) x := by
          have hshift : (fun y => v (y + EuclideanSpace.single k 1) s) = (v · s) := by
            ext y; exact congrArg (fun z : ℝ³ => z _) (hper_v y k)
          have hfa : HasFDerivAt (fun y => v (y + EuclideanSpace.single k 1) s)
              ((fderiv ℝ (v · s) (x + EuclideanSpace.single k 1)).comp (ContinuousLinearMap.id ℝ ℝ³)) x :=
            (((hv_s.differentiable (by norm_num)).differentiableAt).hasFDerivAt).comp x
              ((hasFDerivAt_id x).add_const (EuclideanSpace.single k 1))
          rw [hshift] at hfa
          simpa using hfa.fderiv.symm
        have hv_eq : v (x + EuclideanSpace.single k 1) s = v x s := hper_v x k
        have hp_eq : p (x + EuclideanSpace.single k 1) s = p x s := hper_p x k
        simp [hper_dv, hv_eq, hp_eq]
    have hint_flux : ∀ i : Fin 3,
        IntegrableOn (fun x => fderiv ℝ (fun y =>
          2 * (∑ j : Fin 3, fderiv ℝ (v · s) y (EuclideanSpace.single i 1) j * v y s j) -
          v y s i * (∑ j : Fin 3, v y s j ^ 2) - 2 * p y s * v y s i) x (EuclideanSpace.single i 1)) UnitCube := by
      intro i
      refine Continuous.integrableOn_compact cube_isCompact ?_
      have hsm : ContDiff ℝ ∞ (fun y =>
          2 * (∑ j : Fin 3, fderiv ℝ (v · s) y (EuclideanSpace.single i 1) j * v y s j) -
          v y s i * (∑ j : Fin 3, v y s j ^ 2) - 2 * p y s * v y s i) := by
        refine ContDiff.sub (ContDiff.sub ?_ ?_) ?_
        · refine contDiff_const.mul (ContDiff.sum fun j _ => ?_)
          exact (((EuclideanSpace.proj j).toContinuousLinearMap.contDiff).comp
            ((hv_s.fderiv_right (by norm_num)).clm_apply contDiff_const)).mul
            (((EuclideanSpace.proj j).toContinuousLinearMap.contDiff).comp hv_s)
        · exact (((EuclideanSpace.proj i).toContinuousLinearMap.contDiff).comp hv_s).mul
            (ContDiff.sum fun j _ =>
              (((EuclideanSpace.proj j).toContinuousLinearMap.contDiff).comp hv_s).pow 2)
        · exact (contDiff_const.mul hp_s).mul
            (((EuclideanSpace.proj i).toContinuousLinearMap.contDiff).comp hv_s)
      exact (hsm.continuous_fderiv (by simp)).clm_apply continuous_const
    have hint_diss : IntegrableOn (fun x =>
        2 * ∑ i : Fin 3, ∑ j : Fin 3, (fderiv ℝ (v · s) x (EuclideanSpace.single i 1) j) ^ 2) UnitCube := by
      refine Continuous.integrableOn_compact cube_isCompact ?_
      refine continuous_const.mul (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_)
      have hc : Continuous (fun x => fderiv ℝ (v · s) x (EuclideanSpace.single i 1) j) :=
        (EuclideanSpace.proj j).continuous.comp
          ((hv_s.continuous_fderiv (by simp)).clm_apply continuous_const)
      exact hc.pow 2
    rw [integral_sub (integrableOn_finset_sum.mpr fun i _ => hint_flux i) hint_diss,
      integral_finset_sum _ fun i _ => hint_flux i]
    simp_rw [h_div_zero, Finset.sum_const_zero, zero_sub, neg_nonpos]
    refine integral_nonneg fun x => ?_
    positivity
  linarith
