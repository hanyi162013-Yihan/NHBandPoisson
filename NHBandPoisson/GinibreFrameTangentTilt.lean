module

public import NHBandPoisson.GinibreFrameTangentCovariance
public import NHBandPoisson.GinibreFrameClippedTilt
public import NHBandPoisson.GinibreFrameRemainderSum

/-! Width-uniform exponential control of the clipped positive-frame action under the tangent law. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace NHBandPoisson

section

variable {k n : ℕ}
local notation "I" => Fin (n+1)
local notation "K" => GinibreHermitianComponent (k+1)
local notation "T" => RingIncrements (n+1)

def ginibreFrameTangentClippedRemainder (ε q : ℝ) (x : K → T) : ℝ :=
  ginibreAdjacentSum (finRotate (n+1))
    (ginibreFrameCoordinateRemainder q ∘ ginibreEuclideanClip ε) (ginibreFrameTangentCoordinates x)

theorem ginibreFrameTangentClippedRemainder_eq_sum {ε q : ℝ} (x : K → T)
    (hBox : ∀ i p, |(x p).val i|≤ε) :
    ginibreFrameTangentClippedRemainder ε q x =
      ∑ i, ginibreFramePairRemainder q (ginibrePositiveFrameTangentField x i,
        ginibrePositiveFrameTangentField x ((finRotate (n+1)).symm i)) := by
  unfold ginibreFrameTangentClippedRemainder ginibreAdjacentSum
  apply Finset.sum_congr rfl
  intro i _
  rw [Function.comp_apply,ginibreEuclideanClip_eq]
  · rw [ginibreFrameCoordinateRemainder,ginibreFramePairComponentMap_adjacent]
    rfl
  · intro p
    simp only [ginibreAdjacentCoordinateMap,gaussianCoordinateMap_apply,ginibreAdjacentCoordinateIndex]
    exact hBox _ _

end

theorem exists_integral_exp_ginibreFrameTangentClippedRemainder_bounds
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) (B : ℝ) :
    ∃ ε₀ C : ℝ, 0<ε₀ ∧ 0<C ∧
      ∀ {n : ℕ}, 3≤n+1 → ∀ {q W ε s : ℝ}, 0≤q → q≤1-δ → 0<W → 0<ε → ε≤ε₀ → |s|≤B →
      let μ := ginibrePositiveFrameTangentGaussian (k+1) n q W
      let F := ginibreFrameTangentClippedRemainder (k:=k) (n:=n) ε q
      let a := C*|s| *(n+1)/W
      Integrable (fun x ↦ Real.exp (s*W*F x)) μ ∧
        Real.exp (-a) ≤ (∫ x, Real.exp (s*W*F x) ∂μ) ∧
        (∫ x, Real.exp (s*W*F x) ∂μ) ≤ Real.exp a := by
  obtain ⟨D,hD,hCov⟩ := exists_ginibreFrameTangentCoordinates_covariance_bound hδ hδ'
  obtain ⟨ε₀,C,hε₀,hC,hTilt⟩ := exists_ginibreFrameClippedTilt_bounds (k:=k) (D*B)
  refine ⟨ε₀,C*D^2,hε₀,by positivity,?_⟩
  intro n hn q W ε s hq hq' hW hε hCut hs μ F a
  let I := Fin (n+1)
  let K := GinibreHermitianComponent (k+1)
  let v := (D/W).toNNReal
  have hv : (v:ℝ)=D/W := Real.coe_toNNReal _ (by positivity)
  have hv' : 0<v := by exact_mod_cast (show 0<(v:ℝ) by rw [hv]; positivity)
  have he (i : I) : (finRotate (n+1)).symm i≠i := by
    intro heq
    apply finRotate_ne_self hn i
    simpa only [Equiv.apply_symm_apply] using (congrArg (finRotate (n+1)) heq).symm
  obtain ⟨S,hS,hSD,hLaw⟩ := hCov (k+1) n hq hq' hW
  have hArgs : (v:ℝ)*|s*W|≤D*B := by
    rw [hv,abs_mul,abs_of_pos hW]
    calc
      _ = D*|s| := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hs hD.le
  have h := hTilt hv' hS hSD (finRotate (n+1)) he hε hCut hq
    (hq'.trans (sub_le_self 1 hδ.le)) (s*W) hArgs
  let Z (z : EuclideanSpace ℝ (I × K)) :=
    Real.exp (s*W*ginibreAdjacentSum (finRotate (n+1))
      (ginibreFrameCoordinateRemainder q ∘ ginibreEuclideanClip ε) z)
  have hI : Integrable Z (Measure.map (ginibreFrameTangentCoordinates (k:=k+1) (n:=n)) μ) := by
    rw [hLaw]
    exact h.1
  have hTransfer := integral_map measurable_ginibreFrameTangentCoordinates.aemeasurable
    hI.aestronglyMeasurable
  have hScale : C*|s*W| *(v:ℝ)^2*Fintype.card I=a := by
    rw [hv,abs_mul,abs_of_pos hW,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    unfold a
    field_simp
  refine ⟨hI.comp_measurable measurable_ginibreFrameTangentCoordinates,?_,?_⟩
  · change Real.exp (-a)≤∫ x, Z (ginibreFrameTangentCoordinates x) ∂μ
    rw [← hTransfer,hLaw,← hScale]
    exact h.2.1
  · change (∫ x, Z (ginibreFrameTangentCoordinates x) ∂μ)≤Real.exp a
    rw [← hTransfer,hLaw,← hScale]
    exact h.2.2

end NHBandPoisson
