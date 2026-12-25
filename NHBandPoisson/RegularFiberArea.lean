module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.Compactness.Lindelof

/-! Weighted area formula for a map on its regular set in finite dimension. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Function

namespace NHBandPoisson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem exists_regular_fiber_partition {f : E → E} {s : Set E} {D : E → E →L[ℝ] E}
    (hs : MeasurableSet s) (hf : ∀ z ∈ s, HasStrictFDerivAt f (D z) z)
    (hd : ∀ z ∈ s, (D z).det ≠ 0) :
    ∃ B : ℕ → Set E, (∀ n, MeasurableSet (B n)) ∧ (⋃ n, B n) = s ∧
      Pairwise (Disjoint on B) ∧ ∀ n, InjOn f (B n) := by
  classical
  by_cases he : s.Nonempty
  · have : Nonempty s := he.to_subtype
    let R (z : s) : OpenPartialHomeomorph E E :=
      let L := (D z).toContinuousLinearEquivOfDetNeZero (hd z z.property)
      let h : HasStrictFDerivAt f L.toContinuousLinearMap z := hf z z.property
      h.toOpenPartialHomeomorph f
    have hMem (z : s) : (z : E) ∈ (R z).source :=
      HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
    have hS : s ⊆ ⋃ z : s, (R z).source :=
      fun z hz ↦ mem_iUnion.mpr ⟨⟨z,hz⟩,hMem ⟨z,hz⟩⟩
    obtain ⟨q,hq⟩ := (IsLindelof.of_coe (s := s)).indexed_countable_subcover
      (fun z : s ↦ (R z).source) (fun z ↦ (R z).open_source) hS
    let V (n : ℕ) := (R (q n)).source
    let B (n : ℕ) := s ∩ disjointed V n
    have hU : (⋃ n, B n) = s := by
      simp only [B, ← inter_iUnion, iUnion_disjointed]
      exact inter_eq_left.mpr hq
    refine ⟨B, fun n ↦ hs.inter (MeasurableSet.disjointed
      (fun k ↦ (R (q k)).open_source.measurableSet) n), hU, ?_, ?_⟩
    · intro n m hnm
      exact (disjoint_disjointed V hnm).mono inter_subset_right inter_subset_right
    · intro n
      have h := (R (q n)).injOn
      exact h.mono (inter_subset_right.trans (disjointed_subset V n))
  · have h : s = ∅ := not_nonempty_iff_eq_empty.mp he
    subst s
    exact ⟨fun _ ↦ ∅, by simp, by simp, by simp [Function.onFun, Pairwise], by simp⟩

/-- The sum of a measurable weight over a regular fiber is measurable, and
integrating it counts each source point with the absolute Jacobian determinant. -/
theorem regular_fiber_area (μ : Measure E) [IsAddHaarMeasure μ]
    {f : E → E} {s : Set E} {D : E → E →L[ℝ] E}
    (hs : MeasurableSet s) (hf : ∀ z ∈ s, HasStrictFDerivAt f (D z) z)
    (hd : ∀ z ∈ s, (D z).det ≠ 0) (g : E → ℝ≥0∞) (hg : Measurable g) :
    Measurable (fun w ↦ ∑' z : {z : E | z ∈ s ∧ f z = w}, g z) ∧
      (∫⁻ w, (∑' z : {z : E | z ∈ s ∧ f z = w}, g z) ∂μ) =
        ∫⁻ z in s, ENNReal.ofReal |(D z).det| * g z ∂μ := by
  classical
  obtain ⟨B,hB,hU,hD,hI⟩ := exists_regular_fiber_partition hs hf hd
  have hSub (n : ℕ) : B n ⊆ s := hU ▸ subset_iUnion B n
  have hDer (n : ℕ) (z : E) (hz : z ∈ B n) : HasFDerivWithinAt f (D z) (B n) z :=
    (hf z (hSub n hz)).hasFDerivAt.hasFDerivWithinAt
  let branch (n : ℕ) : E → ℝ≥0∞ :=
    Function.extend ((B n).domRestrict f) (fun z ↦ g z) 0
  have hEmb (n : ℕ) : MeasurableEmbedding ((B n).domRestrict f) :=
    measurableEmbedding_of_fderivWithin (hB n) (hDer n) (hI n)
  have hb (n : ℕ) : Measurable (branch n) :=
    (hEmb n).measurable_extend (hg.comp measurable_subtype_coe) measurable_const
  have hImg (n : ℕ) : MeasurableSet (f '' B n) :=
    measurable_image_of_fderivWithin (hB n) (hDer n) (hI n)
  have hOn (n : ℕ) (z : E) (hz : z ∈ B n) : branch n (f z) = g z :=
    (hEmb n).injective.extend_apply _ _ ⟨z,hz⟩
  have hOff (n : ℕ) (w : E) (hw : w ∉ f '' B n) : branch n w = 0 :=
    Function.extend_apply' _ _ _ (fun ⟨z,hz⟩ ↦ hw ⟨z,z.property,hz⟩)
  have hEq (w : E) : (∑' z : {z : E | z ∈ s ∧ f z = w}, g z) = ∑' n, branch n w := by
    let T : Set ℕ := {n | w ∈ f '' B n}
    have hEx (n : T) : ∃ z, z ∈ B n.val ∧ f z = w := n.property
    let G (n : T) : {z : E | z ∈ s ∧ f z = w} :=
      ⟨(hEx n).choose, hSub n.val (hEx n).choose_spec.1, (hEx n).choose_spec.2⟩
    have hG₁ : Function.Injective G := by
      intro n m hnm
      apply Subtype.ext
      by_contra h
      exact Set.disjoint_left.mp (hD h) (hEx n).choose_spec.1
        (show (G n : E) ∈ B m.val from hnm ▸ (hEx m).choose_spec.1)
    have hG₂ : Function.Surjective G := by
      intro z
      have hz : (z : E) ∈ ⋃ n, B n := hU.symm ▸ z.property.1
      obtain ⟨n,hn⟩ := mem_iUnion.mp hz
      let m : T := ⟨n,⟨z.val,hn,z.property.2⟩⟩
      exact ⟨m,Subtype.ext (hI n (hEx m).choose_spec.1 hn
        ((hEx m).choose_spec.2.trans z.property.2.symm))⟩
    let e : T ≃ {z : E | z ∈ s ∧ f z = w} := Equiv.ofBijective G ⟨hG₁,hG₂⟩
    rw [← e.tsum_eq (fun z ↦ g z)]
    calc
      (∑' n : T, g (e n)) = ∑' n : T, branch n.val w := by
        apply tsum_congr
        intro n
        change g (hEx n).choose = branch n.val w
        exact ((congrArg (branch n.val) (hEx n).choose_spec.2).symm.trans
          (hOn n.val _ (hEx n).choose_spec.1)).symm
      _ = ∑' n, branch n w := by
        rw [tsum_subtype T (fun n : ℕ ↦ branch n w)]
        apply tsum_congr
        intro n
        by_cases hn : n ∈ T
        · exact indicator_of_mem hn _
        · exact (indicator_of_notMem hn _).trans (hOff n w hn).symm
  have hEach (n : ℕ) : (∫⁻ w, branch n w ∂μ) =
      ∫⁻ z in B n, ENNReal.ofReal |(D z).det| * g z ∂μ := by
    have hIndicator : (f '' B n).indicator (branch n) = branch n := by
      funext w
      by_cases hw : w ∈ f '' B n
      · exact indicator_of_mem hw _
      · exact (indicator_of_notMem hw _).trans (hOff n w hw).symm
    rw [← hIndicator, lintegral_indicator (hImg n),
      lintegral_image_eq_lintegral_abs_det_fderiv_mul μ (hB n) (hDer n) (hI n)]
    apply setLIntegral_congr_fun (hB n)
    intro z hz
    simp only [hOn n z hz]
  simp_rw [hEq]
  refine ⟨Measurable.tsum hb, ?_⟩
  rw [lintegral_tsum (fun n ↦ (hb n).aemeasurable)]
  simp_rw [hEach]
  rw [← lintegral_iUnion hB hD, hU]

end NHBandPoisson
