module

public import NHBandPoisson.BandPencilCompanionCount
public import NHBandPoisson.SpectralDiskCount
public import NHBandPoisson.OpenBoxCoprime

/-! Apply the deterministic companion bound to the row-resolvent
quotient of a regular ordinary-path matrix. -/

@[expose] public section

open MeasureTheory Filter Metric Set MeromorphicOn
open scoped Polynomial Matrix ENNReal BigOperators Classical

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem card_filtered_eigenvalues_finset_le_count (A : BandMatrix W ℓ) (S : Set ℂ) :
    (A.charpoly.roots.toFinset.filter (fun w ↦ w∈S)).card≤eigenvalueCountIn A S := by
  classical
  let t := Finset.univ.filter (fun j ↦ orderedEigenvalues A j∈S)
  have he : A.charpoly.roots.toFinset.filter (fun w ↦ w∈S) = t.image (orderedEigenvalues A) := by
    ext w
    rw [Finset.mem_filter,Multiset.mem_toFinset,Finset.mem_image,mem_roots_iff_exists_orderedEigenvalues]
    constructor
    · rintro ⟨⟨j,rfl⟩,hw⟩
      exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨⟨j,rfl⟩,(Finset.mem_filter.mp hj).2⟩
  rw [he]
  exact Finset.card_image_le

theorem shiftedPrincipalMinor_det_ne_zero_at_root_of_coprime (A : BandMatrix W ℓ) (i : Site W ℓ)
    (h : IsCoprime A.charpoly (principalMinor A i).charpoly)
    {w : ℂ} (hw : A.charpoly.IsRoot w) :
    (principalMinor (shiftedBandMatrix A w) i).det≠0 := by
  have hh := (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mp h w
  simp only [Polynomial.coe_aeval_eq_eval] at hh
  have hMinor : (principalMinor A i).charpoly.eval w≠0 := hh.resolve_left (fun hn ↦ hn hw)
  have he : (principalMinor A i).charpoly.eval w =
      (-(principalMinor (shiftedBandMatrix A w) i)).det := by
    rw [Matrix.eval_charpoly]
    apply congrArg Matrix.det
    ext j k
    by_cases hj : j=k
    · subst k
      simp [principalMinor,shiftedBandMatrix,Matrix.sub_apply,Matrix.smul_apply]
    · have h' : j.val≠k.val := fun h ↦ hj (Subtype.ext h)
      simp [principalMinor,shiftedBandMatrix,Matrix.sub_apply,Matrix.smul_apply,hj,h']
  rw [he,Matrix.det_neg] at hMinor
  exact fun hz ↦ hMinor (by rw [hz,mul_zero])

set_option maxHeartbeats 1600000 in
theorem exists_bandPencilCompanionCount_integrated_bound :
    ∃ C>0, ∀ {W ℓ : ℕ} (A : BandMatrix W ℓ) (i : Site W ℓ) (b : BandVector W ℓ)
      (hA : A.charpoly.Separable),
      (∀ w, (shiftedDetPolynomial A).eval w=0 → (rowReplacementDetPolynomial A i b).eval w≠0) →
      ∀ (c : ℂ) {R r : ℝ}, 0<r → 8*r≤R →
      (∫⁻ x in ball c (2*R), (bandPencilCompanionCount A i b x r:ℝ≥0∞))≤
        ENNReal.ofReal C*(ENNReal.ofReal (r/R)*(∫⁻ w in ball c (4*R),
          ENNReal.ofReal |Real.log ‖deriv (rowResolventQuotient A i b) w‖|)+
          ENNReal.ofReal (r*R)*(eigenvalueCountIn A (closedBall c (4*R)):ℝ≥0∞)) := by
  classical
  obtain ⟨C,hC,hDet⟩ := exists_companionCount_integrated_bound
  refine ⟨C,hC,?_⟩
  intro W ℓ A i b hA hNoCancel c R r hr hR
  let f := rowResolventQuotient A i b
  let p := A.charpoly.roots.toFinset
  let X := (BandMatrix W ℓ × BandVector W ℓ) × ℂ
  let Q (p : X) := rowResolventQuotient p.1.1 i p.1.2 p.2
  let P (w : ℂ) : X := ((A,b),w)
  have hQ : Measurable Q := measurable_rowResolventQuotient_joint i
  have hP₀ : Measurable P := measurable_const.prodMk measurable_id
  have hf : Measurable f := by
    change Measurable (Q ∘ P)
    exact hQ.comp hP₀
  have hM : Meromorphic f := meromorphic_rowResolventQuotient A i b
  have hp (w : ℂ) : w∈p ↔ A.charpoly.IsRoot w := by
    change w∈A.charpoly.roots.toFinset ↔ _
    rw [Multiset.mem_toFinset,Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero]
  have hPoles (w : ℂ) :
      (((if w∈p then (-1:ℤ) else 0):ℤ):WithTop ℤ)≤meromorphicOrderAt f w := by
    simpa only [hp] using meromorphicOrderAt_rowResolventQuotient_ge_of_charpoly A i b hA w
  have hN : ∃ w, meromorphicOrderAt (deriv f) w≠⊤ := by
    have hCard : 0<Fintype.card (Site W ℓ) := Fintype.card_pos_iff.mpr ⟨i⟩
    let j : Fin (Fintype.card (Site W ℓ)) := ⟨0,hCard⟩
    let u := orderedEigenvalues A j
    have hu : A.charpoly.IsRoot u := orderedEigenvalues_isRoot A j
    have hPO := meromorphicOrderAt_rowResolventQuotient_eq_neg_one_of_root A hA i b hu
      (hNoCancel u ((eval_shiftedDetPolynomial_eq_zero_iff_isRoot A u).mpr hu))
    refine ⟨u,?_⟩
    change meromorphicOrderAt (deriv (rowResolventQuotient A i b)) u≠⊤
    rw [meromorphicOrderAt_deriv_eq_sub_one (n := (-1:ℤ)) (by norm_num) hPO]
    simp
  let U := closedBall c (5*R/2)
  let s := (↑p:Set ℂ) ∪ (U \ {w | deriv f w≠0})
  have hD : ∀ w, meromorphicOrderAt (deriv f) w≠⊤ :=
    hM.deriv.exists_meromorphicOrderAt_ne_top_iff_forall.mp hN
  have hU : MeromorphicOn (deriv f) U := fun w _ ↦ hM.deriv w
  have hs : s.Finite :=
    p.finite_toSet.union ((isCompact_closedBall c (5*R/2)).finite_sdiff_of_mem_codiscreteWithin
      (hU.eventually_codiscreteWithin_apply_ne_zero fun w _ ↦ hD w))
  have hDet₀ (w : ℂ) (hw : w∉s) : (shiftedDetPolynomial A).eval w≠0 := fun h ↦
    hw (Or.inl ((hp w).mpr ((eval_shiftedDetPolynomial_eq_zero_iff_isRoot A w).mp h)))
  have hGood (w : ℂ) (hw : w∈ball c (5*R/2)) (hn : w∉s) :
      AnalyticAt ℂ f w ∧ deriv f w≠0 := by
    refine ⟨analyticAt_rowResolventQuotient_of_eval_ne_zero A i b (hDet₀ w hn),?_⟩
    intro he
    exact hn (Or.inr ⟨ball_subset_closedBall hw,fun hz ↦ hz he⟩)
  let n (x : ℂ) := bandPencilCompanionCount A i b x r
  let N (p : X) := bandPencilCompanionCount p.1.1 i p.1.2 p.2 r
  have hNmeas : Measurable N := measurable_bandPencilCompanionCount i r
  have hn : Measurable n := by
    change Measurable (N ∘ P)
    exact hNmeas.comp hP₀
  have hE := hDet hf hM p hPoles hN s hs c hr hR hGood n hn
    (fun w hw hs ↦ bandPencilCompanionCount_le A i b w hr (hDet₀ w hs)
      (hGood w (ball_subset_ball (by linarith) hw) hs).2)
  refine hE.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) zero_le)
  have hP : ((p.filter (fun w ↦ w∈closedBall c (4*R))).card:ℝ≥0∞)≤
      (eigenvalueCountIn A (closedBall c (4*R)):ℝ≥0∞) := by
    exact_mod_cast (card_filtered_eigenvalues_finset_le_count A (closedBall c (4*R)))
  exact mul_le_mul_of_nonneg_left hP zero_le

end NHBandPoisson
