module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import NHBandPoisson.GaussianInverseMoment

/-! A subquadratic power singularity is integrable in the plane and
remains so after multiplication by a Cauchy pole at another point. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology

namespace NHBandPoisson

theorem integrableOn_crossoverArc_dist_rpow (c : ℂ) (r α : ℝ) (hα : α<2) :
    IntegrableOn (fun z : ℂ ↦ ‖z-c‖^(-α)) (ball c r) := by
  have hdim : 1≤Module.finrank ℝ ℂ := by rw [Complex.finrank_real_complex]; norm_num
  have hα' : α<(Module.finrank ℝ ℂ:ℝ) := by
    simpa only [Complex.finrank_real_complex,Nat.cast_ofNat] using hα
  have hMeas : Measurable (fun z : ℂ ↦ ‖z‖^(-α)) :=
    (measurable_realRpow_const (-α)).comp continuous_norm.measurable
  have h₀ : IntegrableOn (fun z : ℂ ↦ ‖z‖^(-α)) (ball 0 r) :=
    integrableOn_ball_of_norm_le_rpow hdim hα' (C:=1)
      (Eventually.of_forall fun z ↦ by rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _),one_mul])
      hMeas.aestronglyMeasurable
  have hPre : (fun z : ℂ ↦ z+(-c)) ⁻¹' ball 0 r=ball c r := by
    ext z
    change z+(-c)∈ball 0 r ↔ z∈ball c r
    simp only [mem_ball,dist_eq_norm,sub_eq_add_neg,neg_zero,add_zero]
  have hMP := (measurePreserving_add_right (volume : Measure ℂ) (-c)).restrict_preimage
    (measurableSet_ball (x:=0) (ε:=r))
  rw [hPre] at hMP
  simpa only [IntegrableOn,Function.comp_def,sub_eq_add_neg] using hMP.integrable_comp_of_integrable h₀

theorem integrableOn_crossoverArc_weighted_dist_power
    {f : ℂ→ℝ} {c p : ℂ} {r C α : ℝ} (hα : α<2)
    (hMeas : AEStronglyMeasurable f (volume : Measure ℂ))
    (hR : r≤‖c-p‖/2) (hcp : c≠p)
    (hBound : ∀ᵐ z ∂(volume : Measure ℂ).restrict (ball c r), |f z|≤C*‖z-c‖^(-α)) :
    IntegrableOn (fun z ↦ ‖z-p‖⁻¹*f z) (ball c r) := by
  have hNorm : 0<‖c-p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hcp)
  have hM : Measurable (fun z : ℂ ↦ ‖z-p‖⁻¹) :=
    (continuous_norm.comp (continuous_id.sub continuous_const)).measurable.inv
  refine ((integrableOn_crossoverArc_dist_rpow c r α hα).const_mul ((‖c-p‖/2)⁻¹*C)).mono'
    (hM.aestronglyMeasurable.mul hMeas).restrict ?_
  filter_upwards [hBound,ae_restrict_mem measurableSet_ball] with z hz hr
  have hDist : ‖c-p‖/2≤‖z-p‖ := by
    have hT := norm_sub_le (z-p) (z-c)
    rw [show (z-p)-(z-c)=c-p by ring] at hT
    have h := mem_ball.mp hr
    rw [dist_eq_norm] at h
    linarith
  have hInv : ‖z-p‖⁻¹≤(‖c-p‖/2)⁻¹ := inv_anti₀ (by positivity) hDist
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact (mul_le_mul hInv hz (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem integrable_crossoverArc_weighted_of_branch_power
    {f : ℂ→ℝ} {p : ℂ} {S : Set ℂ} (hp : p∉S)
    (hCompact : HasCompactSupport f) (hMeas : AEStronglyMeasurable f (volume : Measure ℂ))
    (hOrdinary : ∀ c∉S, ContinuousAt f c)
    (hBranch : ∀ c∈S, ∃ r>0, ∃ C≥0, ∃ α : ℝ, α<2 ∧
      ∀ᵐ z ∂(volume : Measure ℂ).restrict (ball c r), |f z|≤C*‖z-c‖^(-α)) :
    Integrable (fun z ↦ ‖z-p‖⁻¹*f z) := by
  let F (z : ℂ) := ‖z-p‖⁻¹*f z
  have hM : Measurable (fun z : ℂ ↦ ‖z-p‖⁻¹) :=
    (continuous_norm.comp (continuous_id.sub continuous_const)).measurable.inv
  have hFM : AEStronglyMeasurable F (volume : Measure ℂ) :=
    hM.aestronglyMeasurable.mul hMeas
  have hLocal : LocallyIntegrable F (volume : Measure ℂ) := by
    intro c
    by_cases hc : c∈S
    · obtain ⟨r,hr,C,hC,α,hα,hBranchC⟩ := hBranch c hc
      have hcp : c≠p := fun h ↦ hp (h ▸ hc)
      let r₀ := min r (‖c-p‖/2)
      have hr₀ : 0<r₀ := lt_min hr (half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hcp)))
      refine ⟨ball c r₀,ball_mem_nhds _ hr₀,?_⟩
      apply integrableOn_crossoverArc_weighted_dist_power hα hMeas (min_le_right _ _) hcp
      exact ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (min_le_left _ _)) hBranchC
    · let C := ‖f c‖+1
      have hC : 0≤C := by unfold C; positivity
      have hNear := (hOrdinary c hc).norm.tendsto.eventually_lt_const (show ‖f c‖<C by unfold C; linarith)
      obtain ⟨r,hr,hR⟩ := Metric.eventually_nhds_iff.mp hNear
      by_cases hcp : c=p
      · subst c
        refine ⟨ball p r,ball_mem_nhds _ hr,?_⟩
        refine ((integrableOn_crossoverArc_dist_rpow p r 1 (by norm_num)).const_mul C).mono'
          hFM.restrict ?_
        filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
        have hfz := (hR (mem_ball.mp hz)).le
        rw [Real.norm_eq_abs] at hfz
        unfold F
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity),Real.rpow_neg_one,mul_comm C]
        exact mul_le_mul_of_nonneg_left hfz (by positivity)
      · let r₀ := min r (‖c-p‖/2)
        have hr₀ : 0<r₀ := lt_min hr (half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hcp)))
        refine ⟨ball c r₀,ball_mem_nhds _ hr₀,?_⟩
        apply integrableOn_crossoverArc_weighted_dist_power (α:=0) (by norm_num) hMeas
          (min_le_right _ _) hcp
        filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
        have h : z∈ball c r := ball_subset_ball (min_le_left _ _) hz
        simpa only [neg_zero,Real.rpow_zero,mul_one,← Real.norm_eq_abs] using (hR (mem_ball.mp h)).le
  have hSupport : Function.support F⊆tsupport f := by
    intro z hz
    by_contra h
    have hz₀ : f z=0 := by
      by_contra hf
      exact h (subset_tsupport f hf)
    exact hz (by simp [F,hz₀])
  exact (integrableOn_iff_integrable_of_support_subset hSupport).mp
    (hLocal.integrableOn_isCompact hCompact)

theorem integrable_inv_dist_mul_norm_fderiv_of_branch_power
    {g : ℂ→ℂ} {S : Set ℂ} (hS : IsClosed S) {p : ℂ} (hp : p∉S)
    (hCompact : HasCompactSupport g) (hg : ContDiffOn ℝ 1 g Sᶜ)
    (hBranch : ∀ c∈S, ∃ r>0, ∃ C≥0, ∃ α : ℝ, α<2 ∧
      ∀ᵐ z ∂(volume : Measure ℂ).restrict (ball c r),
        ‖fderiv ℝ g z‖≤C*‖z-c‖^(-α)) :
    Integrable (fun z ↦ ‖z-p‖⁻¹*‖fderiv ℝ g z‖) := by
  let F (z : ℂ) := ‖fderiv ℝ g z‖
  have hSupport : Function.support F⊆tsupport g := by
    intro z hz
    by_contra h
    have hz0 : g =ᶠ[𝓝 z] (fun _ ↦ 0) := by
      have hn : ∀ᶠ w in 𝓝 z, w∉tsupport g := isClosed_closure.isOpen_compl.mem_nhds h
      filter_upwards [hn] with w hw
      by_contra h'
      exact hw (subset_tsupport g h')
    have hD : fderiv ℝ (fun _ : ℂ ↦ (0:ℂ)) z=0 :=
      (hasFDerivAt_const (𝕜:=ℝ) (0:ℂ) z).fderiv
    exact hz (by simp only [F,hz0.fderiv_eq (𝕜:=ℝ),hD,norm_zero])
  have hCF : HasCompactSupport F :=
    hCompact.of_isClosed_subset isClosed_closure (closure_minimal hSupport isClosed_closure)
  refine integrable_crossoverArc_weighted_of_branch_power hp hCF
    (measurable_fderiv ℝ g).norm.aestronglyMeasurable ?_ ?_
  · intro c hc
    exact ((hg.contDiffAt (hS.isOpen_compl.mem_nhds hc)).continuousAt_fderiv (by simp)).norm
  · intro c hc
    obtain ⟨r,hr,C,hC,α,hα,hd⟩ := hBranch c hc
    exact ⟨r,hr,C,hC,α,hα,hd.mono fun z hz ↦ by
      simpa only [F,abs_of_nonneg (norm_nonneg _)] using hz⟩

end NHBandPoisson
