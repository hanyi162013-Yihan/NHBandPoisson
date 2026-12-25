module

public import NHBandPoisson.MarkedLocationCellMatching
public import NHBandPoisson.PhysicalBarycenterLaplaceObservables

/-! The four orientations and location readouts enumerate the same
unfolded spectral labels, up to an exact spectral bijection. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Classical Matrix ComplexConjugate

namespace NHBandPoisson

variable {W L : ℕ}

abbrev RightSpectralWindowLabels (s : ℝ) (z : ℂ) (a : BandMatrix W L) (B : Set ℂ) :=
  SpectralWindowLabels (periodicLocationPoints false false s z a) B

theorem periodicLocationPoints_fst_eq_barycenter (maximizer b : Bool) (s : ℝ) (z : ℂ)
    (a : BandMatrix W L) (j : Fin (Fintype.card (Site W L))) :
    (periodicLocationPoints maximizer b s z a j).1=(periodicLocationPoints false b s z a j).1 := by
  cases maximizer
  · rfl
  · exact periodicMaximizerAtoms_spectrum_eq_barycenter s z a (b,j)

theorem card_periodicLocationPoints_fst_eq_right (maximizer b : Bool) (s : ℝ) (z : ℂ)
    (a : BandMatrix W L) (w : ℂ) :
    Fintype.card {j // (periodicLocationPoints maximizer b s z a j).1=w}=
      Fintype.card {j // (periodicLocationPoints false false s z a j).1=w} := by
  rw [Fintype.card_subtype,Fintype.card_subtype,Finset.card_filter,Finset.card_filter]
  simp_rw [periodicLocationPoints_fst_eq_barycenter maximizer b s z a]
  cases b
  · rfl
  · change (∑ j,if (s:ℂ)*(conj (orderedEigenvalues aᴴ j)-z)=w then (1:ℕ) else 0)=
      ∑ j,if (s:ℂ)*(orderedEigenvalues a j-z)=w then (1:ℕ) else 0
    rw [sum_orderedEigenvalues_adjoint a (fun u ↦ if (s:ℂ)*(conj u-z)=w then (1:ℕ) else 0)]
    simp only [starRingEnd_apply,star_star]

theorem exists_equiv_periodicLocationSpectralWindowLabels
    (maximizer b : Bool) (s : ℝ) (z : ℂ) (a : BandMatrix W L) (B : Set ℂ) :
    ∃ e : RightSpectralWindowLabels s z a B ≃ SpectralWindowLabels (periodicLocationPoints maximizer b s z a) B,
      ∀ j,(spectralWindowPoint j).1=(spectralWindowPoint (e j)).1 := by
  classical
  let u (i : Fin (Fintype.card (Site W L))) := (periodicLocationPoints false false s z a i).1
  let v (i : Fin (Fintype.card (Site W L))) := (periodicLocationPoints maximizer b s z a i).1
  let C (w : ℂ) : Set ℂ := {w}
  have hDis : Pairwise (fun i j ↦ Disjoint (C i) (C j)) := by
    intro i j hij
    exact Set.disjoint_singleton.mpr hij
  have hCard (w : ℂ) : Fintype.card {i // u i∈C w}=Fintype.card {i // v i∈C w} :=
    (card_periodicLocationPoints_fst_eq_right maximizer b s z a w).symm
  obtain ⟨e,he⟩ := exists_equiv_of_equal_cell_card u v hDis
    (fun i ↦ ⟨u i,mem_singleton _⟩) (fun i ↦ ⟨v i,mem_singleton _⟩) hCard
  have hSpectral (i : Fin (Fintype.card (Site W L))) : u i=v (e i) := by
    obtain ⟨w,hu,hv⟩ := he i
    exact (mem_singleton_iff.mp hu).trans (mem_singleton_iff.mp hv).symm
  have hB (i : Fin (Fintype.card (Site W L))) : u i∈B ↔ v (e i)∈B := by rw [hSpectral i]
  let f : RightSpectralWindowLabels s z a B ≃ SpectralWindowLabels (periodicLocationPoints maximizer b s z a) B :=
    Equiv.subtypeEquiv e hB
  exact ⟨f,fun j ↦ hSpectral j.val⟩

end NHBandPoisson
