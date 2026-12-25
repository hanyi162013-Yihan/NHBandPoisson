module

public import NHBandPoisson.GinibreFrameSuccessiveShiftEnergy
public import NHBandPoisson.GinibreFrameConditionalShear
public import NHBandPoisson.EntryMarginals

/-! The frozen components determine the closing weights, and the independent
last shear supplies the centered Gaussian numerator of the row shift. -/

@[expose] public noncomputable section

open MeasureTheory Matrix

namespace NHBandPoisson

variable {k n : ℕ}
local notation "I" => Fin (n+1)
local notation "D" => Fin k
local notation "R" => GinibreTangentShearComponent k
local notation "T" => RingIncrements (n+1)
local notation "F" => GinibreTangentFrozenComponent k
local notation "K" => GinibreHermitianComponent (k+1)
local notation "X" => HermitianMatrixCoordinates k

def ginibreTangentFrozenLeadingEmbedding (k : ℕ) :
    GinibreHermitianComponent k ↪ GinibreTangentFrozenComponent k where
  toFun := Sum.map Fin.castSucc id
  inj' := Sum.map_injective.mpr ⟨Fin.castSucc_injective k,Function.injective_id⟩

def ginibreTangentFrozenLeadingComponents (f : F → T) : GinibreHermitianComponent k → T :=
  fun j ↦ f (ginibreTangentFrozenLeadingEmbedding k j)

theorem measurable_ginibreTangentFrozenLeadingComponents :
    Measurable (ginibreTangentFrozenLeadingComponents (k:=k) (n:=n)) :=
  measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (ginibreTangentFrozenLeadingEmbedding k j)

theorem measurePreserving_ginibreTangentFrozenLeadingComponents (q W : ℝ) :
    let ρ : Measure T := quadraticRingGaussianIncrementLaw q W n
    MeasurePreserving (ginibreTangentFrozenLeadingComponents (k:=k) (n:=n))
      (Measure.pi fun _ : F ↦ ρ) (ginibrePositiveFrameTangentGaussian k n q W) :=
  measurePreserving_pi_restrict_embedding (ginibreTangentFrozenLeadingEmbedding k) _

def ginibreTangentFrozenLeadingField (f : F → T) (i : I) : X :=
  ginibrePositiveFrameTangentField (ginibreTangentFrozenLeadingComponents f) i

def ginibreTangentFrozenDiagonal (f : F → T) (i : I) : ℝ :=
  (f (.inl (Fin.last k))).val i

def ginibreTangentFrozenClosingWeight (f : F → T) :
    I → Matrix D D ℂ :=
  let y := ginibreFrameTangentFreeCoordinates (ginibreTangentFrozenLeadingComponents f)
  let a := fun i : Fin n ↦ ginibreTangentFrozenDiagonal f i.castSucc
  ginibreFrameClosingRowWeight a (ginibreFrameSuccessiveClosure n k y).1

theorem ginibreFrameTangentField_split_row (x : K → T) (i : I) :
    let y := ginibreTangentRowSplit k n x
    hermitianLastCoordinateSplitEquiv k (ginibrePositiveFrameTangentField x i) =
      (ginibreTangentFrozenDiagonal y.1 i,(star (ginibreTangentConjugateShearRow y.2 i),
        ginibreTangentFrozenLeadingField y.1 i)) := by
  intro y
  have hD (j : Fin (k+1)) : y.1 (.inl j) = x (.inl j) := by
    simpa only [y,ginibreTangentRowIndexSplit_diag,Sum.elim_inl] using
      ginibreTangentRowSplit_read x (.inl j)
  have hRe (p : FlagLowerEntry k) : y.1 (.inr (.inl p)) = x (.inr (.inl (hermitianLeadingUpperEntry p))) := by
    simpa only [y,ginibreTangentRowIndexSplit_leading_re,Sum.elim_inl] using
      ginibreTangentRowSplit_read x (.inr (.inl (hermitianLeadingUpperEntry p)))
  have hIm (p : FlagLowerEntry k) : y.1 (.inr (.inr p)) = x (.inr (.inr (hermitianLeadingUpperEntry p))) := by
    simpa only [y,ginibreTangentRowIndexSplit_leading_im,Sum.elim_inl] using
      ginibreTangentRowSplit_read x (.inr (.inr (hermitianLeadingUpperEntry p)))
  have hU (b : D) : y.2 (.inl b) = x (.inr (.inl (hermitianLastUpperEntry b))) := by
    simpa only [y,ginibreTangentRowIndexSplit_last_re,Sum.elim_inr] using
      ginibreTangentRowSplit_read x (.inr (.inl (hermitianLastUpperEntry b)))
  have hV (b : D) : y.2 (.inr b) = x (.inr (.inr (hermitianLastUpperEntry b))) := by
    simpa only [y,ginibreTangentRowIndexSplit_last_im,Sum.elim_inr] using
      ginibreTangentRowSplit_read x (.inr (.inr (hermitianLastUpperEntry b)))
  rw [hermitianLastCoordinateSplitEquiv_apply]
  apply Prod.ext
  · exact (congrArg (fun z : T ↦ z.val i) (hD _)).symm
  · apply Prod.ext
    · funext b
      apply Complex.ext
      · change (x (.inr (.inl (hermitianLastUpperEntry b)))).val i/Real.sqrt 2 =
          (y.2 (.inl b)).val i/Real.sqrt 2
        rw [hU]
      · change (x (.inr (.inr (hermitianLastUpperEntry b)))).val i/Real.sqrt 2 =
          -(-(y.2 (.inr b)).val i/Real.sqrt 2)
        rw [hV,neg_div,neg_neg]
    · apply Prod.ext
      · funext j
        exact (congrArg (fun z : T ↦ z.val i) (hD j.castSucc)).symm
      · funext p
        exact Complex.ext (by
          change (x (.inr (.inl (hermitianLeadingUpperEntry p)))).val i / Real.sqrt 2 =
            (y.1 (.inr (.inl p))).val i / Real.sqrt 2
          rw [hRe]) (by
          change (x (.inr (.inr (hermitianLeadingUpperEntry p)))).val i / Real.sqrt 2 =
            (y.1 (.inr (.inr p))).val i / Real.sqrt 2
          rw [hIm])

theorem ginibreTangentFreeCoordinates_rankReadout_frozen (x : K → T) :
    let y := ginibreTangentRowSplit k n x
    ginibreFrameRankReadout (ginibreFrameTangentFreeCoordinates x) =
      ((fun i : Fin n ↦ ginibreTangentFrozenLeadingField y.1 i.castSucc),
        ((fun i : Fin n ↦ ginibreTangentFrozenDiagonal y.1 i.castSucc),
          fun i : Fin n ↦ star (ginibreTangentConjugateShearRow y.2 i.castSucc))) := by
  intro y
  have h (i : Fin n) := ginibreFrameTangentField_split_row x i.castSucc
  apply Prod.ext
  · funext i
    exact congrArg Prod.snd (congrArg Prod.snd (h i))
  · apply Prod.ext
    · funext i
      exact congrArg Prod.fst (h i)
    · funext i
      exact congrArg Prod.fst (congrArg Prod.snd (h i))

theorem ginibreTangentFrozenClosingWeight_eq (x : K → T) :
    let r := ginibreFrameRankReadout (ginibreFrameTangentFreeCoordinates x)
    let y := ginibreTangentRowSplit k n x
    ginibreFrameClosingRowWeight r.2.1 (ginibreFrameSuccessiveClosure n k r.1).1 =
      ginibreTangentFrozenClosingWeight y.1 := by
  intro r y
  have h := ginibreTangentFreeCoordinates_rankReadout_frozen x
  change r = _ at h
  rw [h]
  rfl

theorem sum_ginibreTangentConjugateShearRow_vecMul_eq_sub_one
    (E : I → Matrix D D ℂ) (z : R → T) :
    (∑ i, ginibreTangentConjugateShearRow z i ᵥ* E i) =
      ∑ i, ginibreTangentConjugateShearRow z i ᵥ* (E i-1) := by
  simp only [vecMul_sub,vecMul_one,Finset.sum_sub_distrib,sum_ginibreTangentConjugateShearRow,sub_zero]

set_option maxHeartbeats 2200000 in
theorem measurable_ginibreTangentFrozenClosingWeight :
    Measurable (ginibreTangentFrozenClosingWeight (k:=k) (n:=n)) := by
  let y (f : F → T) : Fin n → X :=
    ginibreFrameTangentFreeCoordinates (ginibreTangentFrozenLeadingComponents f)
  let a (f : F → T) (i : Fin n) := ginibreTangentFrozenDiagonal f i.castSucc
  let u (f : F → T) := (ginibreFrameSuccessiveClosure n k (y f)).1
  have hDiag : Measurable (fun f : F → T ↦ (f (.inl (Fin.last k))).val) :=
    measurable_subtype_coe.comp (measurable_pi_apply (Sum.inl (Fin.last k)))
  have hy : Measurable y := measurable_ginibreFrameTangentFreeCoordinates.comp
    measurable_ginibreTangentFrozenLeadingComponents
  have ha : Measurable a := measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.castSucc).comp hDiag
  have hu : Measurable u := ((measurable_ginibreFrameSuccessiveClosure n k).comp hy).fst
  let v (f : F → T) : (Fin n → ℝ) × (Fin n → X) := (a f,u f)
  have hv : Measurable v := ha.prodMk hu
  let w (p : (Fin n → ℝ) × (Fin n → X)) : I → Matrix D D ℂ :=
    ginibreFrameClosingRowWeight p.1 p.2
  have hw : Measurable w := measurable_pi_iff.mpr
    (fun i ↦ measurable_ginibreFrameClosingRowWeight (k:=k) (n:=n) i)
  have he : ginibreTangentFrozenClosingWeight (k:=k) (n:=n) = w ∘ v := rfl
  rw [he]
  exact hw.comp hv

theorem ginibreTangentConjugateShearRow_snoc (z : R → T) :
    Fin.snoc (α := fun _ ↦ D → ℂ) (fun j : Fin n ↦ ginibreTangentConjugateShearRow z j.castSucc)
        (-∑ j : Fin n, ginibreTangentConjugateShearRow z j.castSucc) =
      ginibreTangentConjugateShearRow z := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.snoc_last]
    have h := sum_ginibreTangentConjugateShearRow z
    rw [Fin.sum_univ_castSucc] at h
    exact (eq_neg_of_add_eq_zero_right h).symm
  · rw [Fin.snoc_castSucc]

set_option maxHeartbeats 2500000 in
theorem ginibreFrameSuccessiveClosure_tangent_lastRow (x : K → T) (i : I) :
    let y := ginibreTangentRowSplit k n x
    let E := ginibreTangentFrozenClosingWeight y.1
    let η := ginibreTangentConjugateShearRow y.2
    let c := ginibreFrameRowMeanShift E η
    (hermitianLastCoordinateSplitEquiv k (ginibreFrameCloseCoordinates
      (ginibreFrameSuccessiveClosure n (k+1) (ginibreFrameTangentFreeCoordinates x)).1 i)).2.1 =
      star (η i + c) := by
  intro y E η c
  let r := ginibreFrameRankReadout (ginibreFrameTangentFreeCoordinates x)
  let u := (ginibreFrameSuccessiveClosure n k r.1).1
  have hY : ginibreFrameRankAssemble r.1 r.2.1 r.2.2 = ginibreFrameTangentFreeCoordinates x :=
    ginibreFrameRankAssemble_readout _
  have hC : ginibreFrameCloseCoordinates
      (ginibreFrameSuccessiveClosure n (k+1) (ginibreFrameTangentFreeCoordinates x)).1 =
        ginibreFrameExtendClosedRow r.2.1 u r.2.2 := by
    rw [← hY,ginibreFrameSuccessiveClosure_assemble,ginibreFrameExtendClosedRow_eq_close]
    rfl
  rw [hC]
  let v : I → D → ℂ := Fin.snoc (α := fun _ ↦ D → ℂ) (fun j ↦ star (r.2.2 j))
    (-∑ j, star (r.2.2 j))
  have hV : v = η := by
    have h := ginibreTangentFreeCoordinates_rankReadout_frozen x
    change r = _ at h
    unfold v
    rw [h]
    simp only [star_star]
    exact ginibreTangentConjugateShearRow_snoc y.2
  have hWeights : ginibreFrameClosingRowWeight r.2.1 u = E :=
    ginibreTangentFrozenClosingWeight_eq x
  unfold ginibreFrameExtendClosedRow
  rw [MeasurableEquiv.apply_symm_apply]
  change star (v i + ginibreFrameRowMeanShift (ginibreFrameClosingRowWeight r.2.1 u) v) = _
  rw [hV,hWeights]

end NHBandPoisson
