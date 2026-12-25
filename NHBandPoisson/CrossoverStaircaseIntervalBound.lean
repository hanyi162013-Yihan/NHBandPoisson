module

public import NHBandPoisson.CrossoverStaircaseMinor
public import NHBandPoisson.GinibreDiagonalIntervalExcursion

/-! The Gaussian disjoint-interval estimate controls weighted causal minors. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

variable {l p : ℕ}
local notation "J" => Fin (l+1)

def crossoverCutHeight (a : Fin l → ℝ) (i : J) : ℝ :=
  ginibreScalarCutIntervalSum (ginibreScalarDiagonalSiteReadout a)
    (ginibreCutInterval (l+1) 0 i.val)

theorem crossoverCutHeight_sub (a : Fin l → ℝ) {i j : J} (h : i≤j) :
    crossoverCutHeight a j-crossoverCutHeight a i=
      ginibreScalarCutIntervalSum (ginibreScalarDiagonalSiteReadout a)
        (ginibreCutInterval (l+1) i.val j.val) := by
  let S := ginibreCutInterval (l+1) 0 i.val
  let T := ginibreCutInterval (l+1) i.val j.val
  have hD : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro k hk ht
    have hS := Finset.mem_Ico.mp (mem_ginibreCutInterval.mp hk)
    have hT := Finset.mem_Ico.mp (mem_ginibreCutInterval.mp ht)
    omega
  have hU : S∪T=ginibreCutInterval (l+1) 0 j.val := by
    ext k
    simp only [S,T,Finset.mem_union,mem_ginibreCutInterval,Finset.mem_Ico,zero_le,true_and]
    have hi : i.val≤j.val := h
    omega
  unfold crossoverCutHeight ginibreScalarCutIntervalSum
  rw [← hU,Finset.sum_union hD]
  exact add_sub_cancel_left _ _

/-- Disjoint intervals from a nonzero minor contribute only one
Gaussian support function, uniformly in the selected rows and columns. -/
theorem norm_det_exp_weighted_crossoverStaircaseMinor_le_intervalSupport_of_le {j : ℕ} (hj : j≤p)
    (r c : Fin j → J) (hr : Monotone r) (hc : Monotone c)
    (a : Fin l → ℝ) (b : ℝ) (t : ℂ) :
    let A : Matrix (Fin j) (Fin j) ℂ := fun i j ↦ t*(Real.exp (b*crossoverCutHeight a (r i)):ℂ)*
      crossoverStaircaseMinor r c i j*(Real.exp (b*crossoverCutHeight a (c j)):ℂ)⁻¹
    ‖A.det‖≤‖t‖^j*Real.exp (|b| * ginibreScalarDiagonalIntervalSupport p a) := by
  classical
  intro A
  by_cases hDet : (crossoverStaircaseMinor r c).det=0
  · unfold A
    rw [det_weighted_crossoverStaircaseMinor,hDet,mul_zero,norm_zero]
    positivity
  obtain ⟨hNorm,hLt,hOrder⟩ := norm_det_exp_weighted_crossoverStaircaseMinor
    r c hr hc (b*crossoverCutHeight a ·) t hDet
  let I (i : Fin j) := ginibreCutInterval (l+1) (c i).val (r i).val
  have hSep {i j : Fin j} (h : i<j) : Disjoint (I i) (I j) := by
    apply Finset.disjoint_left.mpr
    intro k hi hj
    have hi' := Finset.mem_Ico.mp (mem_ginibreCutInterval.mp hi)
    have hj' := Finset.mem_Ico.mp (mem_ginibreCutInterval.mp hj)
    have hSep : (r i).val≤(c j).val := hOrder i j h
    omega
  have hD {i j : Fin j} (h : i≠j) : Disjoint (I i) (I j) :=
    (lt_or_gt_of_ne h).elim hSep (fun h' ↦ (hSep h').symm)
  have hNonempty (i : Fin j) : (I i).Nonempty :=
    ⟨c i,mem_ginibreCutInterval.mpr (Finset.mem_Ico.mpr ⟨le_rfl,hLt i⟩)⟩
  have hInj : Function.Injective I := by
    intro i j hij
    by_contra hne
    obtain ⟨k,hk⟩ := hNonempty i
    exact Finset.disjoint_left.mp (hD hne) hk (hij ▸ hk)
  let ss := Finset.univ.image I
  have hPairs : (ss:Set (Finset J)).PairwiseDisjoint id := by
    intro s hs t ht hst
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
    exact hD (fun h ↦ hst (congrArg I h))
  have hMem : ∀ s∈ss,s∈ginibreCutIntervals (l+1) := by
    intro s hs
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    exact ⟨(c i).val,(r i).val,(r i).isLt.le,rfl⟩
  have hCard : ss.card≤p := Finset.card_image_le.trans (by simpa only [Finset.card_univ,Fintype.card_fin] using hj)
  have hSup := sum_abs_ginibreScalarCutIntervalSum_le_support
    (ginibreScalarDiagonalSiteReadout a) ss p hCard hMem hPairs
  unfold ss at hSup
  rw [Finset.sum_image hInj.injOn] at hSup
  change (∑ i, |ginibreScalarCutIntervalSum (ginibreScalarDiagonalSiteReadout a) (I i)|)≤
    ginibreScalarDiagonalIntervalSupport p a at hSup
  have hHeight :
      (∑ i, (b*crossoverCutHeight a (r i)-b*crossoverCutHeight a (c i)))≤
        |b| * ginibreScalarDiagonalIntervalSupport p a := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hSup (abs_nonneg b))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_sub,crossoverCutHeight_sub a (hLt i).le]
    exact (le_abs_self _).trans_eq (abs_mul _ _)
  rw [show ‖A.det‖=_ from hNorm]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hHeight) (pow_nonneg (norm_nonneg _) _)

theorem norm_det_exp_weighted_crossoverStaircaseMinor_le_intervalSupport
    (r c : Fin p → J) (hr : Monotone r) (hc : Monotone c)
    (a : Fin l → ℝ) (b : ℝ) (t : ℂ) :
    let A : Matrix (Fin p) (Fin p) ℂ := fun i j ↦ t*(Real.exp (b*crossoverCutHeight a (r i)):ℂ)*
      crossoverStaircaseMinor r c i j*(Real.exp (b*crossoverCutHeight a (c j)):ℂ)⁻¹
    ‖A.det‖≤‖t‖^p*Real.exp (|b| * ginibreScalarDiagonalIntervalSupport p a) :=
  norm_det_exp_weighted_crossoverStaircaseMinor_le_intervalSupport_of_le le_rfl r c hr hc a b t

set_option maxHeartbeats 1100000 in
theorem exists_integral_norm_det_exp_weighted_crossoverStaircaseMinor_le
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ C>0, ∃ D>0, ∀ (l p : ℕ) {q W : ℝ}, 0≤q → q≤1-δ → 0<W →
      ∀ (r c : Fin p → Fin (l+1)), Monotone r → Monotone c → ∀ (b : ℝ) (t : ℂ),
      let A (a : Fin l → ℝ) : Matrix (Fin p) (Fin p) ℂ := fun i j ↦
        t*(Real.exp (b*crossoverCutHeight a (r i)):ℂ)*crossoverStaircaseMinor r c i j*
          (Real.exp (b*crossoverCutHeight a (c j)):ℂ)⁻¹
      let μ := ginibreScalarTangentFreeLaw l q W
      Integrable (fun a ↦ ‖(A a).det‖) μ ∧
        (∫ a,‖(A a).det‖ ∂μ) ≤ ‖t‖^p*Real.exp
          (C*|b| * (p:ℝ)*Real.sqrt ((l+1:ℝ)/W)+D*b^2*((l+1:ℝ)/W)) := by
  obtain ⟨C,hC,D,hD,hExp⟩ := exists_integral_exp_ginibreScalarDiagonalIntervalSupport_le hδ hδ'
  refine ⟨C,hC,D,hD,?_⟩
  intro l p q W hq hBW hW r c hr hc b t A μ
  let E (a : Fin l → ℝ) := Real.exp (|b| * ginibreScalarDiagonalIntervalSupport p a)
  let f (a : Fin l → ℝ) := ‖(A a).det‖
  have hExp' := hExp l hq hBW hW p (abs_nonneg b)
  have hB : Integrable (fun a ↦ ‖t‖^p*E a) μ := hExp'.1.const_mul _
  have hH (i : Fin (l+1)) : Measurable (fun a : Fin l → ℝ ↦ crossoverCutHeight a i) := by
    unfold crossoverCutHeight ginibreScalarCutIntervalSum
    apply Finset.measurable_fun_sum
    intro j _
    exact (measurable_pi_apply (j,0)).comp
      ((MeasurableEquiv.toLp 2 (Fin (l+1) × Fin 1 → ℝ)).symm.measurable.comp
        measurable_ginibreScalarDiagonalSiteReadout)
  have hA : Measurable A := by
    unfold A
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    let g (a : Fin l → ℝ) (k : Fin (l+1)) := (Real.exp (b*crossoverCutHeight a k):ℂ)
    have hG (k) : Measurable (fun a ↦ g a k) :=
      Complex.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (hH k)))
    exact ((measurable_const.mul (hG (r i))).mul measurable_const).mul (hG (c j)).inv
  have hf : Measurable f :=
    (continuous_id.matrix_det.norm.measurable.comp hA)
  have hPoint (a : Fin l → ℝ) : f a≤‖t‖^p*E a :=
    norm_det_exp_weighted_crossoverStaircaseMinor_le_intervalSupport r c hr hc a b t
  have hI : Integrable f μ := hB.mono' hf.aestronglyMeasurable
    (ae_of_all _ fun a ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hPoint a)
  refine ⟨hI,?_⟩
  have hLe := integral_mono hI hB hPoint
  change (∫ a,f a ∂μ)≤_
  refine hLe.trans ?_
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (norm_nonneg _) _)
  simpa only [sq_abs] using hExp'.2

end NHBandPoisson
