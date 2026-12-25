module

public import NHBandPoisson.MatrixMarkedPinnedChart
public import NHBandPoisson.UnlabelledIntensity

/-! Remove the branch index in the matrix-marked projective intensity
and average the independent off-diagonal law. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

set_option maxHeartbeats 1100000 in
theorem lintegral_matrixMarkedPinnedDensity_of_split
    {β : Type*} [MeasurableSpace β] (ν : Measure β) [SFinite ν]
    (μ : Measure (BandMatrix W ℓ)) (O : β → BandMatrix W ℓ) (hO : Measurable O)
    (hLaw : μ=((diagonalLaw W ℓ).prod ν).map (fun p : BandVector W ℓ × β ↦ O p.2+Matrix.diagonal p.1))
    (hW : 0<W) (i : Site W ℓ)
    (hGood : ∀ j : Fin (Fintype.card (Site W ℓ)),
      ∀ᵐ b ∂ν, ∀ᵐ d ∂diagonalLaw W ℓ, d∈goodBranchDiagonal (O b) j)
    {H : BandMatrix W ℓ × BandVector W ℓ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ A, ∑ j : Fin (Fintype.card (Site W ℓ)), H (A,pinnedCoordinates i (indexedRightEigenpair j A))
      ∂μ)=∫⁻ x in pinnedDomain i, ∫⁻ b, pinnedIntensityWeight (O b) i x*
        H (pinnedMatrix (O b) i x,x) ∂ν ∂volume := by
  let J (p : BandMatrix W ℓ × BandVector W ℓ) :=
    pinnedIntensityWeight p.1 i p.2 * H (pinnedMatrix p.1 i p.2,p.2)
  let I := Fin (Fintype.card (Site W ℓ))
  let K (j : I) (b : β) :=
    ∫⁻ x in pinnedBranch (O b) i j, J (O b,x)
  have hJ : Measurable J := (measurable_pinnedIntensityWeight i).mul
    (hH.comp ((measurable_pinnedMatrix_joint i).prodMk measurable_snd))
  have hK (j : I) : Measurable (K j) := by
    let S := {p : BandMatrix W ℓ × BandVector W ℓ | p.2∈pinnedBranch p.1 i j}
    have hS : MeasurableSet S := measurableSet_pinnedBranch_joint i j
    have h := ((hJ.indicator hS).lintegral_prod_right' (ν := (volume : Measure (BandVector W ℓ)))).comp
      hO
    convert h using 1
    funext b
    unfold K
    rw [← lintegral_indicator (measurableSet_pinnedBranch (O b) i j)]
    apply lintegral_congr
    intro x
    change (pinnedBranch (O b) i j).indicator (fun y ↦ J (O b,y)) x=S.indicator J (O b,x)
    by_cases hx : x∈pinnedBranch (O b) i j
    · rw [Set.indicator_of_mem hx,Set.indicator_of_mem (show (O b,x)∈S from hx)]
    · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem (show (O b,x)∉S from hx)]
  have hL (j : I) : Measurable (fun A : BandMatrix W ℓ ↦ H (A,pinnedCoordinates i (indexedRightEigenpair j A))) :=
    hH.comp (measurable_id.prodMk ((measurable_pinnedCoordinates i).comp (measurable_indexedRightEigenpair j)))
  have hEq (j : I) : (∫⁻ A, H (A,pinnedCoordinates i (indexedRightEigenpair j A)) ∂μ)=
      ∫⁻ b, K j b ∂ν := by
    rw [lintegral_indexed_matrixMarkedPinnedCoordinates_of_split ν μ O hO hLaw hW i j (hGood j) hH]
    apply lintegral_congr
    intro b
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_pinnedBranch (O b) i j)] with x hx
    change _=pinnedIntensityWeight (O b) i x*H (pinnedMatrix (O b) i x,x)
    rw [pinnedIntensityWeight_eq (O b) i hx.1,mul_assoc]
  have hBranches (b : β) : (∑ j : I, K j b)=
      ∫⁻ x in {x | x∈pinnedDomain i ∧ (pinnedMatrix (O b) i x).charpoly.Separable}, J (O b,x) := by
    unfold K
    have h := lintegral_biUnion_finset (μ := (volume : Measure (BandVector W ℓ)))
      (s := Finset.univ) (t := pinnedBranch (O b) i)
      ((pairwise_disjoint_pinnedBranch (O b) i).set_pairwise _)
      (fun j _ ↦ measurableSet_pinnedBranch (O b) i j) (fun x ↦ J (O b,x))
    simp only [Finset.mem_univ,Set.iUnion_true,iUnion_pinnedBranch] at h
    exact h.symm
  have hJoint : Measurable (fun p : (β) × BandVector W ℓ ↦ J (O p.1,p.2)) :=
    hJ.comp ((hO.comp measurable_fst).prodMk measurable_snd)
  change (∫⁻ A, ∑ j : I, H (A,pinnedCoordinates i (indexedRightEigenpair j A)) ∂μ)=_
  rw [lintegral_finsetSum _ (fun j _ ↦ hL j)]
  simp_rw [hEq]
  rw [← lintegral_finsetSum _ (fun j _ ↦ hK j)]
  simp_rw [hBranches]
  calc
    _ = ∫⁻ b, ∫⁻ x in pinnedDomain i, J (O b,x) ∂volume ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hGood (Fintype.equivFin (Site W ℓ) i)] with b h
      exact setLIntegral_pinnedIntensityWeight_eq_of_ae_separable hW (O b) i
        (h.mono fun d hd ↦ hd.1) (fun x ↦ H (pinnedMatrix (O b) i x,x))
    _ = _ := lintegral_lintegral_swap hJoint.aemeasurable

theorem lintegral_matrixMarkedPinnedDensity (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ)
    {H : BandMatrix W ℓ × BandVector W ℓ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ A, ∑ j : Fin (Fintype.card (Site W ℓ)), H (A,pinnedCoordinates i (indexedRightEigenpair j A))
      ∂matrixLaw W ℓ)=
      ∫⁻ x in pinnedDomain i, ∫⁻ b, pinnedIntensityWeight (assembleOffDiagonal b) i x*
        H (pinnedMatrix (assembleOffDiagonal b) i x,x) ∂offDiagonalLaw W ℓ ∂volume :=
  lintegral_matrixMarkedPinnedDensity_of_split (offDiagonalLaw W ℓ) (matrixLaw W ℓ)
    assembleOffDiagonal (continuous_assembleOffDiagonal W ℓ).measurable (matrixLaw_eq_map_split W ℓ)
    hW i (ae_good_diagonal_given_offDiagonal hW hℓ) hH

end NHBandPoisson
