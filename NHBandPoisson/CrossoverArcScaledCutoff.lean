module

public import NHBandPoisson.CrossoverArcRestrictionSmooth
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! A fixed smooth bump yields cutoff bounds at every interpolation radius. -/

@[expose] public noncomputable section

open Complex MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

theorem crossoverWirtingerBar_eq_zero_of_eventuallyEq_const {f : ℂ→ℂ} {z c : ℂ}
    (h : f =ᶠ[𝓝 z] (fun _ ↦ c)) : crossoverWirtingerBar f z=0 := by
  unfold crossoverWirtingerBar
  rw [h.fderiv_eq, fderiv_const_apply]
  simp

theorem exists_crossoverArcScaledCutoff :
    ∃ C≥(0:ℝ), ∀ J>0, ∃ χ : ℂ→ℂ, ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧
      (∀ z, ‖χ z‖≤1) ∧
      (∀ z, ‖z‖≤J → χ z=1 ∧ crossoverWirtingerBar χ z=0) ∧
      (∀ z, 2*J≤‖z‖ → χ z=0 ∧ crossoverWirtingerBar χ z=0) ∧
      ∀ z, ‖crossoverWirtingerBar χ z‖≤C/J := by
  let b : ContDiffBump (0:ℂ) := ⟨5/4,7/4,by norm_num,by norm_num⟩
  let B (z : ℂ) : ℂ := b z
  have hB : ContDiff ℝ 1 B := ofRealCLM.contDiff.comp b.contDiff
  have hBC : HasCompactSupport B := b.hasCompactSupport.comp_left Complex.ofReal_zero
  obtain ⟨C,hC⟩ := (crossoverWirtingerBar_hasCompactSupport hBC).exists_bound_of_continuous
    (crossoverWirtingerBar_continuous hB)
  have hC₀ : 0≤C := (norm_nonneg _).trans (hC 0)
  refine ⟨C,hC₀,?_⟩
  intro J hJ
  let L : ℂ→L[ℝ] ℂ := J⁻¹ • ContinuousLinearMap.id ℝ ℂ
  let χ := B ∘ L
  have hL (z : ℂ) : ‖L z‖=‖z‖/J := by
    unfold L
    rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_eq_abs, abs_inv, abs_of_pos hJ,div_eq_inv_mul]
  have hχdiff : ContDiff ℝ 1 χ := hB.comp L.contDiff
  have hLarge (z : ℂ) (hz : 2*J≤‖z‖) : b.rOut<‖L z‖ := by
    have h := (le_div_iff₀ hJ).mpr hz
    change (7:ℝ)/4<‖L z‖
    rw [hL]
    linarith
  have hZero (z : ℂ) (hz : b.rOut<‖L z‖) : χ z=0 := by
    unfold χ B
    simp only [Function.comp_apply,Complex.ofReal_eq_zero]
    exact b.zero_of_le_dist (by simpa only [dist_zero_right] using hz.le)
  have hCompact : HasCompactSupport χ := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℂ) (2*J))
    intro z hz
    by_contra h
    have hz' : 2*J≤‖z‖ := by
      exact (le_of_lt (lt_of_not_ge (by simpa only [mem_closedBall,dist_zero_right] using h)))
    exact hz (hZero z (hLarge z hz'))
  refine ⟨χ,hχdiff,hCompact,?_,?_,?_,?_⟩
  · intro z
    change ‖((b (L z):ℝ):ℂ)‖≤1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg b.nonneg]
    exact b.le_one
  · intro z hz
    have hSmall : ‖L z‖<b.rIn := by
      have h := (div_le_one hJ).mpr hz
      change ‖L z‖<(5:ℝ)/4
      rw [hL]
      linarith
    have hev : χ =ᶠ[𝓝 z] (fun _ ↦ (1:ℂ)) := by
      have hopen : IsOpen {z : ℂ | ‖L z‖<b.rIn} :=
        isOpen_lt L.continuous.norm continuous_const
      filter_upwards [hopen.mem_nhds hSmall] with y hy
      have hy' : L y ∈ closedBall (0:ℂ) b.rIn := by
        rw [mem_closedBall,dist_zero_right]
        exact (show ‖L y‖<b.rIn from hy).le
      change ((b (L y):ℝ):ℂ)=1
      rw [b.one_of_mem_closedBall hy',Complex.ofReal_one]
    exact ⟨hev.eq_of_nhds, crossoverWirtingerBar_eq_zero_of_eventuallyEq_const hev⟩
  · intro z hz
    have h := hLarge z hz
    have hev : χ =ᶠ[𝓝 z] (fun _ ↦ (0:ℂ)) := by
      have hopen : IsOpen {z : ℂ | b.rOut<‖L z‖} :=
        isOpen_lt continuous_const L.continuous.norm
      filter_upwards [hopen.mem_nhds h] with y hy
      exact hZero y hy
    exact ⟨hZero z h, crossoverWirtingerBar_eq_zero_of_eventuallyEq_const hev⟩
  · intro z
    have he : fderiv ℝ χ z=(fderiv ℝ B (L z)).comp L :=
      (((hB.differentiable one_ne_zero _).hasFDerivAt).comp z L.hasFDerivAt).fderiv
    have hd : crossoverWirtingerBar χ z=J⁻¹ • crossoverWirtingerBar B (L z) := by
      unfold crossoverWirtingerBar
      rw [he]
      let D := fderiv ℝ B (L z)
      change (D (J⁻¹ • (1:ℂ))+I*D (J⁻¹ • I))/2=J⁻¹ • ((D 1+I*D I)/2)
      rw [D.map_smul,D.map_smul]
      simp only [Complex.real_smul]
      ring
    rw [hd,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hJ,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (inv_nonneg.mpr hJ.le)

end NHBandPoisson
