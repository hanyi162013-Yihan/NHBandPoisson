module

public import NHBandPoisson.CrossoverScalarQuarticShift

/-! A coordinate-dependent regression changes a local quartic
average by the size of the regression coefficient times a fixed
local moment. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 8700000 in
theorem integral_abs_crossoverQuarticRowRegression_le
    {Ω I K : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype K] (μ : Measure Ω)
    (u v : K→I→Fin 4→Ω→ℝ) (c : K→ℝ) (a : Ω→ℝ) (r : K→I→Ω→ℝ)
    {W ε B : ℝ} (hW : 0<W) (hε : 0≤ε)
    (ha : ∀ x,0≤a x) (hr : ∀ k i x,ε*a x≤r k i x)
    (hu : ∀ k i j x,|u k i j x|≤r k i x) (hv : ∀ k i j x,|v k i j x|≤ε*a x)
    (hI : ∀ k i,Integrable (fun x ↦ a x*(r k i x)^3) μ)
    (hB : ∀ k i,(∫ x,a x*(r k i x)^3 ∂μ)≤B) :
    (∫ x,|(∑ k,c k*(∑ i,((∏ j,(u k i j x+v k i j x))-(∏ j,u k i j x))))/W| ∂μ)≤
      (32*ε/W)*(Fintype.card I:ℝ)*B*(∑ k,|c k|) := by
  let D (k : K) (i : I) (x : Ω) := (∏ j,(u k i j x+v k i j x))-(∏ j,u k i j x)
  let H (k : K) (i : I) (x : Ω) := (|c k| * (32*ε/W))*(a x*(r k i x)^3)
  have hH (k : K) (i : I) : Integrable (H k i) μ := (hI k i).const_mul _
  have hPoint (k : K) (i : I) (x : Ω) : |c k| * |D k i x|/W≤H k i x := by
    have hR : 0≤r k i x := (mul_nonneg hε (ha x)).trans (hr k i x)
    have h : |D k i x|≤32*(ε*a x)*(r k i x)^3 := by
      change |(∏ j : Fin 4,(u k i j x+v k i j x))-(∏ j : Fin 4,u k i j x)|≤_
      exact abs_prod_four_component_shift_sub_le (fun j ↦ u k i j x) (fun j ↦ v k i j x)
        hR (fun j ↦ hu k i j x) (hr k i x) (fun j ↦ hv k i j x)
    calc
      _ ≤ |c k| * (32*(ε*a x)*(r k i x)^3)/W :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (abs_nonneg _)) hW.le
      _ = H k i x := by unfold H; ring
  have hDom (x : Ω) : |(∑ k,c k*(∑ i,D k i x))/W|≤∑ k,∑ i,H k i x := by
    rw [abs_div,abs_of_pos hW]
    calc
      _ ≤ (∑ k,|c k| * (∑ i,|D k i x|))/W := by
        apply div_le_div_of_nonneg_right _ hW.le
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
      _ = ∑ k,∑ i,|c k| * |D k i x|/W := by
        simp only [Finset.mul_sum,Finset.sum_div]
      _ ≤ _ := Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ hPoint k i x
  change (∫ x,|(∑ k,c k*(∑ i,D k i x))/W| ∂μ)≤_
  calc
    _ ≤ ∫ x,∑ k,∑ i,H k i x ∂μ := by
      exact integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
        (integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun i _ ↦ hH k i) (ae_of_all _ hDom)
    _ = ∑ k,∑ i,∫ x,H k i x ∂μ := by
      rw [integral_finsetSum _ (fun k _ ↦ integrable_finsetSum _ (fun i _ ↦ hH k i))]
      simp_rw [integral_finsetSum _ (fun i _ ↦ hH _ i)]
    _ ≤ ∑ k : K,∑ _ : I,(|c k| * (32*ε/W))*B := by
      apply Finset.sum_le_sum
      intro k _
      apply Finset.sum_le_sum
      intro i _
      rw [show H k i=(fun x ↦ (|c k| * (32*ε/W))*(a x*(r k i x)^3)) from rfl,integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hB k i) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring

set_option maxHeartbeats 8000000 in
theorem integral_abs_crossoverQuarticRowRegression_le_of_fourth
    {Ω I K : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype K] (μ : Measure Ω)
    (u v : K→I→Fin 4→Ω→ℝ) (c : K→ℝ) (a : Ω→ℝ)
    {W ε B : ℝ} (hW : 0<W) (hε : 0≤ε) (hε' : ε≤1)
    (ha : ∀ x,0≤a x) (haM : Measurable a) (huM : ∀ k i j,Measurable (u k i j))
    (hv : ∀ k i j x,|v k i j x|≤ε*a x)
    (haI : Integrable (fun x ↦ (a x)^4) μ) (haB : (∫ x,(a x)^4 ∂μ)≤B)
    (huI : ∀ k i j,Integrable (fun x ↦ |u k i j x|^4) μ)
    (huB : ∀ k i j,(∫ x,|u k i j x|^4 ∂μ)≤B) :
    (∫ x,|(∑ k,c k*(∑ i,((∏ j,(u k i j x+v k i j x))-(∏ j,u k i j x))))/W| ∂μ)≤
      (160*ε/W)*(Fintype.card I:ℝ)*B*(∑ k,|c k|) := by
  classical
  let S := (Finset.univ : Finset (Fin 4))
  have hS : S.Nonempty := Finset.univ_nonempty
  let U (k : K) (i : I) (j : Fin 4) (x : Ω) := |u k i j x|
  let r (k : K) (i : I) (x : Ω) := max (a x) (S.sup' hS (fun j ↦ U k i j x))
  let g (k : K) (i : I) (x : Ω) := (a x)^4+∑ j,(U k i j x)^4
  have hM (k : K) (i : I) : Measurable (r k i) := by
    have h : Measurable (S.sup' hS (U k i)) :=
      Finset.measurable_sup' hS fun j _ ↦ continuous_abs.measurable.comp (huM k i j)
    have he : r k i=fun x ↦ max (a x) ((S.sup' hS (U k i)) x) := by
      funext x
      rw [Finset.sup'_apply]
    rw [he]
    exact haM.max h
  have hRa (k : K) (i : I) (x : Ω) : a x≤r k i x := le_max_left _ _
  have hRu (k : K) (i : I) (j : Fin 4) (x : Ω) : U k i j x≤r k i x :=
    (Finset.le_sup' (fun j ↦ U k i j x) (Finset.mem_univ j)).trans (le_max_right _ _)
  have hPoint (k : K) (i : I) (x : Ω) : a x*(r k i x)^3≤g k i x := by
    have hR : 0≤r k i x := (ha x).trans (hRa k i x)
    have hStep : a x*(r k i x)^3≤(r k i x)^4 := by
      calc
        _ ≤ r k i x*(r k i x)^3 := mul_le_mul_of_nonneg_right (hRa k i x) (pow_nonneg hR _)
        _ = _ := by ring
    apply hStep.trans
    obtain ⟨j,hj,hjR⟩ := Finset.exists_mem_eq_sup' hS (fun j ↦ U k i j x)
    have hg (j : Fin 4) : (U k i j x)^4≤∑ j,(U k i j x)^4 :=
      Finset.single_le_sum (f:=fun j ↦ (U k i j x)^4) (fun _ _ ↦ by positivity) (Finset.mem_univ j)
    unfold r
    rw [hjR]
    rcases le_total (a x) (U k i j x) with h | h
    · rw [max_eq_right h]
      exact (hg j).trans (le_add_of_nonneg_left (by positivity))
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hG (k : K) (i : I) : Integrable (g k i) μ := haI.add
    (integrable_finsetSum _ fun j _ ↦ huI k i j)
  have hI (k : K) (i : I) : Integrable (fun x ↦ a x*(r k i x)^3) μ :=
    (hG k i).mono' (haM.mul ((hM k i).pow_const _)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (ha x) (pow_nonneg ((ha x).trans (hRa k i x)) _))]
        exact hPoint k i x)
  have hBound (k : K) (i : I) : (∫ x,a x*(r k i x)^3 ∂μ)≤5*B := by
    calc
      _ ≤ ∫ x,g k i x ∂μ := integral_mono (hI k i) (hG k i) (hPoint k i)
      _ = (∫ x,(a x)^4 ∂μ)+∑ j,∫ x,(U k i j x)^4 ∂μ := by
        unfold g
        rw [integral_add haI (integrable_finsetSum _ fun j _ ↦ huI k i j),
          integral_finsetSum _ (fun j _ ↦ huI k i j)]
      _ ≤ B+∑ _ : Fin 4,B := add_le_add haB (Finset.sum_le_sum fun j _ ↦ huB k i j)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  refine (integral_abs_crossoverQuarticRowRegression_le μ u v c a r hW hε ha
    (fun k i x ↦ (mul_le_of_le_one_left (ha x) hε').trans (hRa k i x)) hRu hv hI hBound).trans_eq ?_
  ring

end NHBandPoisson
