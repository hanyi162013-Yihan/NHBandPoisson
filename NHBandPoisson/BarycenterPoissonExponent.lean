module

public import NHBandPoisson.UniformLocationGridIntegral
public import NHBandPoisson.BarycenterLaplaceApproximation
public import Mathlib.MeasureTheory.Integral.Prod

/-! The physical-location Laplace exponents for equal discrete pieces
approximate the exponent with a uniform location in the unit interval. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal CompactlySupported

namespace NHBandPoisson

theorem exists_compactlySupported_locationSections {B : Set ℂ} (hB : Bornology.IsBounded B)
    (f : C(ℂ×ℝ,ℝ)) (hf : 0≤f) :
    ∃ g : ℝ→ C_c(ℂ,ℝ),(∀ t,0≤g t) ∧ ∀ t,∀ w∈B,g t w=f (w,t) := by
  obtain ⟨R,_,hBR⟩ := hB.subset_ball_lt 0 (0:ℂ)
  obtain ⟨c,hOne,hc,_,h01⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (isCompact_closedBall (0:ℂ) R) (isOpen_ball (x:=(0:ℂ)) (ε:=R+1))
    (closedBall_subset_ball (by linarith : R<R+1))
  let h (t : ℝ) (w : ℂ) := f (w,t)
  have hCont (t : ℝ) : Continuous (h t) := f.continuous.comp (continuous_id.prodMk continuous_const)
  let g (t : ℝ) : C_c(ℂ,ℝ) := ⟨⟨fun w ↦ c w*h t w,c.continuous.mul (hCont t)⟩,HasCompactSupport.mul_right hc⟩
  refine ⟨g,fun t w ↦ ?_,fun t w hw ↦ ?_⟩
  · exact mul_nonneg (h01 w).1 (hf (w,t))
  · change c w*h t w=f (w,t)
    have hc₁ : c w=1 := hOne (ball_subset_closedBall (hBR hw))
    rw [hc₁,one_mul]

theorem exists_locationSections_uniformModulus {B : Set ℂ} (hB : Bornology.IsBounded B)
    (f : C(ℂ×ℝ,ℝ)) {ξ : ℝ} (hξ : 0<ξ) :
    ∃ d>0,∀ w∈B,∀ x∈Icc (0:ℝ) 1,∀ y∈Icc (0:ℝ) 1,|x-y|≤d → |f (w,x)-f (w,y)|≤ξ := by
  obtain ⟨R,_,hBR⟩ := hB.subset_ball_lt 0 (0:ℂ)
  have hc := (isCompact_closedBall (0:ℂ) R).prod (isCompact_Icc (α:=ℝ) (a:=0) (b:=1))
  obtain ⟨d,hd,hMod⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hc.uniformContinuousOn_of_continuous f.continuous.continuousOn) ξ hξ
  refine ⟨d,hd,fun w hw x hx y hy hxy ↦ ?_⟩
  have hwc := ball_subset_closedBall (hBR hw)
  have h := hMod (w,x) ⟨hwc,hx⟩ (w,y) ⟨hwc,hy⟩
  rw [Real.dist_eq] at h
  apply h
  rw [Prod.dist_eq,dist_self,max_eq_right (dist_nonneg (x:=x) (y:=y)),Real.dist_eq]
  exact hxy

def physicalBarycenterPoissonKernel (fR fL : C(ℂ×ℝ,ℝ)) (p : ℂ×ℝ) : ℝ :=
  1-Real.exp (-(fR p+fL p))

theorem continuous_physicalBarycenterPoissonKernel (fR fL : C(ℂ×ℝ,ℝ)) :
    Continuous (physicalBarycenterPoissonKernel fR fL) :=
  continuous_const.sub ((fR.continuous.add fL.continuous).neg.rexp)

theorem physicalBarycenterPoissonKernel_mem_unitInterval {fR fL : C(ℂ×ℝ,ℝ)}
    (hR : 0≤fR) (hL : 0≤fL) (p : ℂ×ℝ) : physicalBarycenterPoissonKernel fR fL p∈Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (add_nonneg (hR p) (hL p)))),
    sub_le_self _ (Real.exp_pos _).le⟩

def physicalBarycenterPoissonExponent (B : Set ℂ) (fR fL : C(ℂ×ℝ,ℝ)) : ℝ :=
  ∫ w in B,∫ t in Icc (0:ℝ) 1,physicalBarycenterPoissonKernel fR fL (w,t)

def physicalBarycenterGridExponent (k : ℕ) (B : Set ℂ) (fR fL : C(ℂ×ℝ,ℝ)) : ℝ :=
  ∫ w in B,∑ i : Fin (k+1),(1/(k+1:ℝ))*physicalBarycenterPoissonKernel fR fL (w,uniformLocationGrid k i)

theorem physicalBarycenterPoissonExponent_nonneg {B : Set ℂ} {fR fL : C(ℂ×ℝ,ℝ)}
    (hR : 0≤fR) (hL : 0≤fL) : 0≤physicalBarycenterPoissonExponent B fR fL :=
  integral_nonneg fun w ↦ integral_nonneg fun t ↦ (physicalBarycenterPoissonKernel_mem_unitInterval hR hL (w,t)).1

theorem physicalBarycenterGridExponent_nonneg (k : ℕ) {B : Set ℂ} {fR fL : C(ℂ×ℝ,ℝ)}
    (hR : 0≤fR) (hL : 0≤fL) : 0≤physicalBarycenterGridExponent k B fR fL :=
  integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity)
    (physicalBarycenterPoissonKernel_mem_unitInterval hR hL _).1

theorem integrable_physicalBarycenterPoissonKernel_section {B : Set ℂ} (hB : Bornology.IsBounded B)
    {fR fL : C(ℂ×ℝ,ℝ)} (hR : 0≤fR) (hL : 0≤fL) (t : ℝ) :
    Integrable (fun w ↦ physicalBarycenterPoissonKernel fR fL (w,t)) ((volume : Measure ℂ).restrict B) := by
  let := isFiniteMeasure_restrict.mpr (FinitePlanarPoisson.boundedWindow_volume_lt_top hB).ne
  have hCont := (continuous_physicalBarycenterPoissonKernel fR fL).comp
    (continuous_id.prodMk (continuous_const (y:=t)))
  refine Integrable.of_bound hCont.aestronglyMeasurable 1 (ae_of_all _ fun w ↦ ?_)
  have h := physicalBarycenterPoissonKernel_mem_unitInterval hR hL (w,t)
  rw [Real.norm_of_nonneg h.1]
  exact h.2

theorem abs_physicalBarycenterGridExponent_sub_le
    (k : ℕ) {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B)
    {fR fL : C(ℂ×ℝ,ℝ)} (hfR : 0≤fR) (hfL : 0≤fL) {d ξ : ℝ} (hd : 1/(k+1:ℝ)≤d)
    (hFR : ∀ w∈B,∀ x∈Icc (0:ℝ) 1,∀ y∈Icc (0:ℝ) 1,|x-y|≤d → |fR (w,x)-fR (w,y)|≤ξ)
    (hFL : ∀ w∈B,∀ x∈Icc (0:ℝ) 1,∀ y∈Icc (0:ℝ) 1,|x-y|≤d → |fL (w,x)-fL (w,y)|≤ξ) :
    |physicalBarycenterGridExponent k B fR fL-physicalBarycenterPoissonExponent B fR fL|≤
      2*ξ*volume.real B := by
  let K := physicalBarycenterPoissonKernel fR fL
  let μ := (volume : Measure ℂ).restrict B
  let ν := (volume : Measure ℝ).restrict (Icc (0:ℝ) 1)
  let F (w : ℂ) := ∑ i : Fin (k+1),(1/(k+1:ℝ))*K (w,uniformLocationGrid k i)
  let G (w : ℂ) := ∫ t,K (w,t) ∂ν
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (FinitePlanarPoisson.boundedWindow_volume_lt_top hBb).ne
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr
    ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).measure_lt_top (μ:=volume)).ne
  have hK := continuous_physicalBarycenterPoissonKernel fR fL
  have hF : Integrable F μ := integrable_finsetSum _ fun i _ ↦
    (integrable_physicalBarycenterPoissonKernel_section hBb hfR hfL (uniformLocationGrid k i)).const_mul _
  have hGm : StronglyMeasurable G := hK.stronglyMeasurable.integral_prod_right'
  have hGb (w : ℂ) : G w∈Icc (0:ℝ) 1 := by
    have hb (t : ℝ) := physicalBarycenterPoissonKernel_mem_unitInterval hfR hfL (w,t)
    have hKw : Continuous (fun t ↦ K (w,t)) := hK.comp (continuous_const.prodMk continuous_id)
    have hI : Integrable (fun t ↦ K (w,t)) ν := Integrable.of_bound hKw.aestronglyMeasurable 1
      (ae_of_all _ fun t ↦ by rw [Real.norm_of_nonneg (hb t).1]; exact (hb t).2)
    refine ⟨integral_nonneg (fun t ↦ (hb t).1),?_⟩
    calc
      G w ≤ ∫ _ : ℝ,(1:ℝ) ∂ν := integral_mono hI (integrable_const _) fun t ↦ (hb t).2
      _ = 1 := by simp [ν,measureReal_def,Real.volume_Icc]
  have hG : Integrable G μ := Integrable.of_bound hGm.aestronglyMeasurable 1
    (ae_of_all _ fun w ↦ by rw [Real.norm_of_nonneg (hGb w).1]; exact (hGb w).2)
  change |(∫ w,F w ∂μ)-(∫ w,G w ∂μ)|≤_
  rw [← integral_sub hF hG,← Real.norm_eq_abs]
  calc
    _ ≤ ∫ _ : ℂ,2*ξ ∂μ := by
      apply norm_integral_le_of_norm_le (integrable_const (2*ξ))
      filter_upwards [ae_restrict_mem hB] with w hw
      rw [Real.norm_eq_abs]
      apply abs_uniformLocationGrid_sum_sub_integral_le k (fun t ↦ K (w,t))
        (hK.comp (continuous_const.prodMk continuous_id)) hd
      intro x hx y hy hxy
      have hR := hFR w hw x hx y hy hxy
      have hL := hFL w hw x hx y hy hxy
      change |(1-Real.exp (-(fR (w,x)+fL (w,x))))-(1-Real.exp (-(fR (w,y)+fL (w,y))))|≤2*ξ
      rw [show ∀ a b : ℝ,(1-a)-(1-b)=b-a by intros; ring,abs_sub_comm]
      refine (abs_exp_neg_sub_exp_neg_le (add_nonneg (hfR _) (hfL _)) (add_nonneg (hfR _) (hfL _))).trans ?_
      rw [show ∀ a b c d : ℝ,a+b-(c+d)=(a-c)+(b-d) by intros; ring,two_mul]
      exact (abs_add_le _ _).trans (add_le_add hR hL)
    _ = _ := by rw [integral_const,smul_eq_mul,measureReal_restrict_apply_univ,mul_comm]

end NHBandPoisson
