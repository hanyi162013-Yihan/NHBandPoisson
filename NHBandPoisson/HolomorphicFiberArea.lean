module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Norm.Transitivity

/-! The planar area formula for a holomorphic map on its regular set.
The fiber count is measured without choosing a global ordering of the roots. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Function

namespace NHBandPoisson

private theorem hasFDerivAt_real_complex_smul {f : ℂ → ℂ} {x d : ℂ}
    (h : HasDerivAt f d x) :
    HasFDerivAt f ((d • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) x := by
  convert h.hasFDerivAt.restrictScalars ℝ using 1
  ext z
  change d * z = z * d
  exact mul_comm _ _

private theorem det_complex_smul_real (d : ℂ) :
    ((d • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).det = ‖d‖ ^ 2 := by
  change LinearMap.det ((d • LinearMap.id : ℂ →ₗ[ℂ] ℂ).restrictScalars ℝ) = _
  rw [LinearMap.det_restrictScalars, LinearMap.det_smul, Module.finrank_self, pow_one,
    LinearMap.det_id, mul_one, Algebra.norm_complex_eq]
  exact Complex.normSq_eq_norm_sq _

private theorem exists_holomorphic_fiber_partition {f : ℂ → ℂ} {s : Set ℂ}
    (hs : MeasurableSet s) (hf : ∀ z ∈ s, AnalyticAt ℂ f z)
    (hd : ∀ z ∈ s, deriv f z ≠ 0) :
    ∃ B : ℕ → Set ℂ, (∀ n, MeasurableSet (B n)) ∧ (⋃ n, B n) = s ∧
      Pairwise (Disjoint on B) ∧ ∀ n, InjOn f (B n) := by
  classical
  by_cases he : s.Nonempty
  · letI : Nonempty s := he.to_subtype
    let R (z : s) : OpenPartialHomeomorph ℂ ℂ :=
      let L : ℂ ≃L[ℂ] ℂ := .unitsEquivAut ℂ (.mk0 _ (hd z z.property))
      let h : HasStrictFDerivAt f L.toContinuousLinearMap z := (hf z z.property).hasStrictDerivAt
      h.toOpenPartialHomeomorph f
    have hMem (z : s) : (z : ℂ) ∈ (R z).source :=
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

private theorem fiberCount_eq_tsum_image_indicator {f : ℂ → ℂ} {s : Set ℂ} {B : ℕ → Set ℂ}
    (hU : (⋃ n, B n) = s) (hD : Pairwise (Disjoint on B)) (hI : ∀ n, InjOn f (B n))
    (w : ℂ) :
    (↑({z | z ∈ s ∧ f z = w} : Set ℂ).encard : ℝ≥0∞) =
      ∑' n, (f '' B n).indicator (fun _ ↦ (1 : ℝ≥0∞)) w := by
  classical
  let T : Set ℕ := {n | w ∈ f '' B n}
  have hEx (n : T) : ∃ z, z ∈ B n.val ∧ f z = w := n.property
  have hSub (n : ℕ) : B n ⊆ s := hU ▸ subset_iUnion B n
  let G (n : T) : {z : ℂ | z ∈ s ∧ f z = w} :=
    ⟨(hEx n).choose, hSub n.val (hEx n).choose_spec.1, (hEx n).choose_spec.2⟩
  have hG₁ : Function.Injective G := by
    intro n m hnm
    apply Subtype.ext
    by_contra h
    exact Set.disjoint_left.mp (hD h) (hEx n).choose_spec.1
      (show (G n : ℂ) ∈ B m.val from hnm ▸ (hEx m).choose_spec.1)
  have hG₂ : Function.Surjective G := by
    intro z
    have hz : (z : ℂ) ∈ ⋃ n, B n := hU.symm ▸ z.property.1
    obtain ⟨n,hn⟩ := mem_iUnion.mp hz
    let m : T := ⟨n,⟨z.val,hn,z.property.2⟩⟩
    exact ⟨m,Subtype.ext (hI n (hEx m).choose_spec.1 hn
      ((hEx m).choose_spec.2.trans z.property.2.symm))⟩
  rw [← Set.encard_congr (Equiv.ofBijective G ⟨hG₁,hG₂⟩), ← ENNReal.tsum_set_one T]
  change (∑' n : T, (fun _ : ℕ ↦ (1 : ℝ≥0∞)) n.val) = _
  rw [tsum_subtype T (fun _ : ℕ ↦ (1 : ℝ≥0∞))]
  rfl

/-- On a measurable set where a holomorphic map has nonzero derivative,
the number of points in each fiber is measurable and obeys the area formula. -/
theorem holomorphic_fiber_area {f : ℂ → ℂ} {s : Set ℂ}
    (hs : MeasurableSet s) (hf : ∀ z ∈ s, AnalyticAt ℂ f z)
    (hd : ∀ z ∈ s, deriv f z ≠ 0) :
    Measurable (fun w ↦ (↑({z | z ∈ s ∧ f z = w} : Set ℂ).encard : ℝ≥0∞)) ∧
      ∀ g : ℂ → ℝ≥0∞, Measurable g →
        (∫⁻ w, (↑({z | z ∈ s ∧ f z = w} : Set ℂ).encard : ℝ≥0∞) * g w) =
          ∫⁻ z in s, ENNReal.ofReal (‖deriv f z‖ ^ 2) * g (f z) := by
  classical
  obtain ⟨B,hB,hU,hD,hI⟩ := exists_holomorphic_fiber_partition hs hf hd
  let D (z : ℂ) := ((deriv f z • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)
  have hSub (n : ℕ) : B n ⊆ s := hU ▸ subset_iUnion B n
  have hDer (n : ℕ) (z : ℂ) (hz : z ∈ B n) : HasFDerivWithinAt f (D z) (B n) z :=
    (hasFDerivAt_real_complex_smul (hf z (hSub n hz)).differentiableAt.hasDerivAt).hasFDerivWithinAt
  have hImg (n : ℕ) : MeasurableSet (f '' B n) :=
    measurable_image_of_fderivWithin (hB n) (hDer n) (hI n)
  have hEq (w : ℂ) := fiberCount_eq_tsum_image_indicator hU hD hI w
  refine ⟨?_,?_⟩
  · simp_rw [hEq]
    exact Measurable.tsum (fun n ↦ measurable_const.indicator (hImg n))
  · intro g hg
    simp_rw [hEq, ← ENNReal.tsum_mul_right]
    have hProd (n : ℕ) (w : ℂ) : (f '' B n).indicator (fun _ ↦ (1 : ℝ≥0∞)) w * g w =
        (f '' B n).indicator g w := by
      by_cases hw : w ∈ f '' B n <;> simp [hw]
    simp_rw [hProd]
    rw [lintegral_tsum (fun n ↦ (hg.indicator (hImg n)).aemeasurable)]
    simp_rw [lintegral_indicator (hImg _)]
    have hEach (n : ℕ) : (∫⁻ w in f '' B n, g w) =
        ∫⁻ z in B n, ENNReal.ofReal (‖deriv f z‖ ^ 2) * g (f z) := by
      rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hB n) (hDer n) (hI n)]
      have hdet (z : ℂ) : |(D z).det| = ‖deriv f z‖ ^ 2 := by
        dsimp only [D]
        rw [det_complex_smul_real, abs_of_nonneg (sq_nonneg ‖deriv f z‖)]
      simp only [hdet]
    simp_rw [hEach]
    rw [← lintegral_iUnion hB hD, hU]

end NHBandPoisson
