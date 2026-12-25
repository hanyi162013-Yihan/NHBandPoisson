module

public import NHBandPoisson.RevisedCoreSourceTail
public import NHBandPoisson.RevisedCoreOrdinaryTest

/-! Identify the source and target norms under the two-end refill.
The end mask depends only on the interior, hence remains fixed under
the conditional probability estimate. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {W n : ℕ} {w : ℂ} {s : ℝ}
local notation "R" => Site W 2
local notation "M" => BandMatrix W 2
local notation "ν" => (revisedCoreEndLaw W)

theorem revisedCore_source_window (hn : 2 ≤ n) (i : R) (v : BandVector W n) :
    ‖(WithLp.toLp 2 (v ∘ revisedCorePair W hn i.1) : EuclideanSpace ℂ R)‖^2 =
      ‖revisedCoreWindow (revisedCoreEnds W hn i).1 v‖^2 := by
  let f : R → RevisedCoreIndex W (revisedCoreEnds W hn i).1 :=
    fun j ↦ ⟨revisedCorePair W hn i.1 j,revisedCorePair_adjacent hn i j⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun j k he ↦ (revisedCorePair W hn i.1).injective (congrArg Subtype.val he)
    · intro j
      obtain ⟨k,hk⟩ := (revisedCorePair_range hn i.1 _).mpr j.property
      exact ⟨k,Subtype.ext hk⟩
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  exact (Equiv.ofBijective f hf).sum_comp (fun j ↦ ‖v j.val‖^2)

theorem revisedCoreRefill_event (hn : 2 ≤ n) (k : Fin n) (w : ℂ)
    (x : OpenDirectedEntry W n → ℂ) (hx : (revisedCoreDirichlet w (assembleOpen x)).det ≠ 0)
    (Z : M) (hy : (revisedCoreCompletion w (revisedCoreRefill hn x Z)).det ≠ 0)
    (i : R) (s : ℝ) :
    let C := revisedCoreCompletion w (revisedCoreRefill hn x Z)
    let V := revisedCoreTraces hn w (assembleOpen x)
    let P := revisedCoreTarget hn k w (assembleOpen x)
    C ∈ revisedCoreEndEvent (revisedCoreEnds W hn i) k (revisedCoreRatioLevel s) ↔
      revisedCoreRatioLevel s * (revisedCoreSource V i Z)^2 <
        ‖revisedCoreImage P i (revisedCoreRestrict V Z)⁻¹‖^2 := by
  intro C V P
  let e := revisedCoreEnds W hn
  let v := C⁻¹.col (e i)
  have hi : (revisedCoreRestrict V Z)⁻¹ = C⁻¹.submatrix e e :=
    Matrix.inv_eq_right_inv (revisedCoreRefill_right_inverse hn w x hx Z hy)
  have hc := revisedCoreRefill_column hn w x hx Z hy i
  have he : revisedCoreImage P i (revisedCoreRestrict V Z)⁻¹ = revisedCoreWindow k v := by
    rw [hi]
    exact PiLp.ext fun j ↦ (congrFun hc j.val).symm
  have hd : revisedCoreImage (V i.1) i (revisedCoreRestrict V Z)⁻¹ =
      WithLp.toLp 2 (v ∘ revisedCorePair W hn i.1) := by
    rw [hi]
    exact PiLp.ext fun j ↦ (congrFun hc (revisedCorePair W hn i.1 j)).symm
  rw [revisedCoreSource,hd,revisedCore_source_window hn i,he]
  rfl

theorem revisedCoreRefill_tail (hW : 0 < W) (hn : 2 ≤ n) (k : Fin n) (w : ℂ)
    (b : Fin 2) (x : OpenDirectedEntry W n → ℂ)
    (hx : (revisedCoreDirichlet w (assembleOpen x)).det ≠ 0)
    (hZ : ∀ᵐ Z ∂ν, (revisedCoreCompletion w (revisedCoreRefill hn x Z)).det ≠ 0)
    (hs : 0 < s) (hb : s ≤ revisedCoreHS W (revisedCoreEndMap hn k w b (assembleOpen x))) :
    ENNReal.ofReal ((W:ℝ)/1024) ≤ ∑ i, ν {Z |
      revisedCoreCompletion w (revisedCoreRefill hn x Z) ∈
        revisedCoreEndEvent (revisedCoreEnds W hn i) k (revisedCoreRatioLevel s)} := by
  let V := revisedCoreTraces hn w (assembleOpen x)
  let P := revisedCoreTarget hn k w (assembleOpen x)
  have hd : ∀ᵐ Z ∂ν, (revisedCoreRestrict V Z).det ≠ 0 := by
    filter_upwards [hZ] with Z hY
    exact (Matrix.isUnit_det_of_right_inverse
      (revisedCoreRefill_right_inverse hn w x hx Z hY)).ne_zero
  refine (ENNReal.ofReal_le_ofReal (revisedCoreEvaluator_ratio_tail hW P V hd b hs hb)).trans_eq ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ measureReal_nonneg]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply measure_congr
  filter_upwards [hZ] with Z hY
  exact propext (revisedCoreRefill_event hn k w x hx Z hY i s).symm

end NHBandPoisson
