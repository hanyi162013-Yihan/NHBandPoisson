module

public import NHBandPoisson.PeriodicSpectralSelectorAnchor
public import NHBandPoisson.PeriodicNearestBlockProfiles

/-! On the finite periodic ring, selecting the eigenline at a
given radial rank preserves the exact anchor and centered laws. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped Matrix ComplexConjugate Classical

namespace NHBandPoisson

variable {W L : ℕ}

local notation "Index" => Fin (Fintype.card (Site W L))

def periodicRadialRankLineIndex (left : Bool) (s : ℝ) (z : ℂ) (r : Index) (A : BandMatrix W L) : Index :=
  finiteRankedReadout (fun j ↦ ‖(periodicLocationPoints false left s z A j).1‖) id r r.val

theorem measurable_periodicRadialRankLineIndex (left : Bool) (s : ℝ) (z : ℂ) (r : Index) :
    Measurable (periodicRadialRankLineIndex left s z r) := by
  have hP (j : Index) : Measurable (fun A : BandMatrix W L ↦ (periodicLocationPoints false left s z A j).1) :=
    (measurable_fst.comp measurable_snd).comp
      ((measurable_pi_apply (left, j)).comp (measurable_periodicBarycenterAtoms s z))
  exact measurable_finiteRankedReadout _ (fun j ↦ continuous_norm.measurable.comp (hP j))
    (fun _ j ↦ id j) (fun _ ↦ measurable_const) r r.val

theorem finiteTieRank_periodicRadialRankLineIndex (left : Bool) (s : ℝ) (z : ℂ)
    (r : Index) (A : BandMatrix W L) :
    finiteTieRank (fun j ↦ ‖(periodicLocationPoints false left s z A j).1‖)
      (periodicRadialRankLineIndex left s z r A) = r.val := by
  let f (j : Index) := ‖(periodicLocationPoints false left s z A j).1‖
  let g (j : Index) := toLex (f j, j)
  have hG : Injective g := fun _ _ h ↦ congrArg (fun a ↦ (ofLex a).2) h
  obtain ⟨j, hj⟩ := exists_finiteStrictRank_eq g hG (q := r.val)
    (by simpa only [Fintype.card_fin] using r.isLt)
  have ht : finiteTieRank f j = r.val := hj
  change finiteTieRank f (finiteRankedReadout f id r r.val) = r.val
  rw [finiteRankedReadout_eq _ _ ht]
  exact ht

theorem periodicNearestBlockProfile_eq_radialRankLineIndex (left : Bool) (s : ℝ) (z : ℂ)
    (r : Index) (A : BandMatrix W L) :
    periodicNearestBlockProfile left s z A r.val =
      ((periodicLocationPoints false left s z A (periodicRadialRankLineIndex left s z r A)).1,
        periodicProfileMark left A (periodicRadialRankLineIndex left s z r A)) := by
  rw [periodicNearestBlockProfile,
    finiteRankedReadout_eq _ _ (finiteTieRank_periodicRadialRankLineIndex left s z r A)]

variable [NeZero L]

theorem periodicLocationPoints_fst_rotateRingBlocks (left : Bool) (s : ℝ) (z : ℂ) (a : Fin L)
    (A : BandMatrix W L) (j : Index) :
    (periodicLocationPoints false left s z (rotateRingBlocks a A) j).1 =
      (periodicLocationPoints false left s z A j).1 := by
  cases left
  · change (s : ℂ) * (orderedEigenvalues (rotateRingBlocks a A) j - z) = (s : ℂ) * (orderedEigenvalues A j - z)
    rw [orderedEigenvalues_rotateRingBlocks]
  · change (s : ℂ) * (conj (orderedEigenvalues (rotateRingBlocks a A)ᴴ j) - z) =
      (s : ℂ) * (conj (orderedEigenvalues Aᴴ j) - z)
    have hAdj : (rotateRingBlocks a A)ᴴ = rotateRingBlocks a Aᴴ := by
      simp only [rotateRingBlocks, Matrix.conjTranspose_submatrix]
    rw [hAdj, orderedEigenvalues_rotateRingBlocks]

theorem periodicRadialRankLineIndex_rotateRingBlocks (left : Bool) (s : ℝ) (z : ℂ) (r : Index)
    (a : Fin L) (A : BandMatrix W L) :
    periodicRadialRankLineIndex left s z r (rotateRingBlocks a A) = periodicRadialRankLineIndex left s z r A := by
  unfold periodicRadialRankLineIndex
  simp_rw [periodicLocationPoints_fst_rotateRingBlocks]

def periodicRadialRankAnchorLaw (left : Bool) (s : ℝ) (z : ℂ) (r : Index) : Measure (BandMatrix W L × Fin L) :=
  selectedLineAnchorLaw left (periodicRadialRankLineIndex left s z r)

def periodicRadialRankCenteredLaw (left : Bool) (s : ℝ) (z : ℂ) (r : Index) : Measure (BandMatrix W L) :=
  centeredSelectedEigenlineLaw left (periodicRadialRankLineIndex left s z r)

theorem map_periodicRadialRankAnchorLaw_orderedEigenvalues (left : Bool) (s : ℝ) (z : ℂ) (r : Index) :
    (periodicRadialRankAnchorLaw left s z r).map (fun p ↦ (orderedEigenvalues p.1, p.2)) =
      ((matrixLaw W L).map orderedEigenvalues).prod (uniformOn (univ : Set (Fin L))) :=
  map_selectedLineAnchorLaw_eq_product left (measurable_periodicRadialRankLineIndex left s z r)
    (periodicRadialRankLineIndex_rotateRingBlocks left s z r) orderedEigenvalues measurable_orderedEigenvalues
    orderedEigenvalues_rotateRingBlocks

theorem map_periodicRadialRankAnchorLaw_centerAtRingAnchor (left : Bool) (s : ℝ) (z : ℂ) (r : Index) :
    (periodicRadialRankAnchorLaw left s z r).map centerAtRingAnchor =
      (periodicRadialRankCenteredLaw left s z r).prod (uniformOn (univ : Set (Fin L))) :=
  map_selectedLineAnchorLaw_centerAtRingAnchor left (measurable_periodicRadialRankLineIndex left s z r)
    (periodicRadialRankLineIndex_rotateRingBlocks left s z r)

theorem isProbabilityMeasure_periodicRadialRankCenteredLaw (left : Bool) (s : ℝ) (z : ℂ) (r : Index) :
    IsProbabilityMeasure (periodicRadialRankCenteredLaw left s z r) :=
  isProbabilityMeasure_centeredSelectedEigenlineLaw left (measurable_periodicRadialRankLineIndex left s z r)
    (periodicRadialRankLineIndex_rotateRingBlocks left s z r)

end NHBandPoisson
