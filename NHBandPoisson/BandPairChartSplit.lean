module

public import NHBandPoisson.BandPairChartDifferentiability

/-! Split the supported matrix coordinates into the two pivots per row
and the coordinates left free by the pair constraints. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ} {G : BandPairSupport ℓ}

def bandPairSplitRows (q : BandPairPivots G W) (y : BandPairRows G W) :
    BandPairChartCoordinates q :=
  ((fun r ↦ y r (bandPairDiagonalLabel G r),fun r ↦ y r (q r)),
    fun r j ↦ y r j.val)

def bandPairJoinRows (q : BandPairPivots G W) (x : BandPairChartCoordinates q) :
    BandPairRows G W :=
  fun r j ↦ if hd : j≠bandPairDiagonalLabel G r then
    if hq : j≠q r then x.2 r ⟨j,hd,hq⟩ else x.1.2 r
  else x.1.1 r

theorem bandPairJoinRows_splitRows (q : BandPairPivots G W) (y : BandPairRows G W) :
    bandPairJoinRows q (bandPairSplitRows q y)=y := by
  funext r j
  by_cases hd : j=bandPairDiagonalLabel G r
  · subst j
    simp [bandPairJoinRows,bandPairSplitRows]
  by_cases hq : j=q r
  · subst j
    simp [bandPairJoinRows,bandPairSplitRows,hd]
  · simp [bandPairJoinRows,bandPairSplitRows,hd,hq]

theorem bandPairSplitRows_joinRows (q : BandPairPivots G W)
    (hq : ∀ r, q r≠bandPairDiagonalLabel G r) (x : BandPairChartCoordinates q) :
    bandPairSplitRows q (bandPairJoinRows q x)=x := by
  rcases x with ⟨⟨v,w⟩,b⟩
  apply Prod.ext
  · apply Prod.ext
    · funext r
      simp [bandPairSplitRows,bandPairJoinRows]
    · funext r
      simp [bandPairSplitRows,bandPairJoinRows,hq r]
  · funext r j
    simp [bandPairSplitRows,bandPairJoinRows,j.property.1,j.property.2]

def bandPairSplitRowsLinear (q : BandPairPivots G W) :
    BandPairRows G W →ₗ[ℂ] BandPairChartCoordinates q where
  toFun := bandPairSplitRows q
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def bandPairSplitRowsContinuousLinear (q : BandPairPivots G W) :
    BandPairRows G W →L[ℂ] BandPairChartCoordinates q :=
  (bandPairSplitRowsLinear q).toContinuousLinearMap

noncomputable def bandPairSplitRowsEquiv (q : BandPairPivots G W)
    (hq : ∀ r, q r≠bandPairDiagonalLabel G r) :
    BandPairRows G W ≃L[ℂ] BandPairChartCoordinates q :=
  (LinearEquiv.ofBijective (bandPairSplitRowsLinear q)
    ⟨Function.LeftInverse.injective (bandPairJoinRows_splitRows q),
      Function.RightInverse.surjective (bandPairSplitRows_joinRows q hq)⟩).toContinuousLinearEquiv

noncomputable def bandPinnedPairChart (q : BandPairPivots G W) (i : Site W ℓ)
    (x : BandPairChartCoordinates q) : BandPairChartCoordinates q :=
  bandPairSplitRows q (bandPinnedPairChartRows q i x)

theorem differentiableAt_bandPinnedPairChart (q : BandPairPivots G W) (i : Site W ℓ)
    (x : BandPairChartCoordinates q) (hx : bandPinnedPairVector i x.1∈bandPairChartDomain q) :
    DifferentiableAt ℂ (bandPinnedPairChart q i) x := by
  exact (bandPairSplitRowsContinuousLinear q).differentiableAt.comp x
    (differentiableAt_bandPinnedPairChartRows q i x hx)

theorem bandPinnedPairChart_free (q : BandPairPivots G W) (i : Site W ℓ)
    (x : BandPairChartCoordinates q) :
    (bandPinnedPairChart q i x).2=x.2 := by
  funext r j
  change rowAtTwoActions (bandPairRestrictedVector G (pinnedVector i x.1.1) r)
    (bandPairRestrictedVector G (pinnedVector i x.1.2) r) (bandPairDiagonalLabel G r) (q r)
    (x.1.1 i*pinnedVector i x.1.1 r) (x.1.2 i*pinnedVector i x.1.2 r)
    (bandPairZeroFill q x.2 r) j.val=x.2 r j
  rw [rowAtTwoActions_eq_apply_of_ne _ _ _ _ _ j.property.1 j.property.2]
  simp only [bandPairZeroFill,dite_eq_left j.property]

end NHBandPoisson
