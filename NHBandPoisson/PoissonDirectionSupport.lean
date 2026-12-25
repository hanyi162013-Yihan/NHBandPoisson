module

public import NHBandPoisson.PoissonDirectionEntries
public import NHBandPoisson.OpenGapDiagonalMoment
public import NHBandPoisson.RingFirstBlockStep

/-! A block of the interval is an entire block of the ambient graph.
On an interior block the shifted row support is contained in the three-block
window, even when the interval occupies the full ring. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n L : ℕ}

variable {m : ℕ} {p : Fin (m+1)} {a : Fin n} {i : Site W n}


def DirectionPlacement (e : Site W n ↪ Site W L) (a : Fin n) (y : Fin W) : Prop :=
  ∀ t : Site W L, t.1 = (e (a,y)).1 ↔ ∃ k, t = e (a,k)

theorem directionPlacement_open (a : Fin n) (y : Fin W) :
    DirectionPlacement (Function.Embedding.refl _) a y := by
  intro t
  exact ⟨fun h ↦ ⟨t.2,Prod.ext h rfl⟩,by rintro ⟨k,rfl⟩; rfl⟩

theorem directionPlacement_ring (s : ℕ) (h : s+n ≤ L) (a : Fin n) (y : Fin W) :
    DirectionPlacement (boxIntervalSiteEmbedding W s h) a y := by
  intro t
  exact ⟨fun he ↦ ⟨t.2,Prod.ext he rfl⟩,by rintro ⟨k,rfl⟩; rfl⟩

theorem DirectionSupported.shift {e : Site W n ↪ Site W L} {X : BandMatrix W L}
    (h : DirectionSupported e a X) (w : ℂ) : DirectionSupported e a (shiftedBandMatrix X w) := by
  intro y t ht
  have hn : e (a,y) ≠ t := fun he ↦ ht ⟨directionCenter a y,he⟩
  simp [shiftedBandMatrix,h y t ht,hn]

theorem directionSupported_open {X : BandMatrix W n} (h : openPathSupportedMatrix X) (a : Fin n) :
    DirectionSupported (Function.Embedding.refl _) a X := by
  intro y t ht
  exact h (a,y) t (fun ha ↦ ht ⟨⟨t,ha⟩,rfl⟩)

theorem directionSupported_ring {X : BandMatrix W L} (h : ringPathSupportedMatrix X)
    (s : ℕ) (hl : s+n ≤ L) (ha : 0 < a.val) (ha' : a.val+1 < n) :
    DirectionSupported (boxIntervalSiteEmbedding W s hl) a X := by
  intro y t ht
  apply h
  intro hAdj
  obtain ⟨ho,hlow,hup⟩ := revisedCore_interior_adjacent hl a ha ha' t.1 hAdj
  let b : Fin n := ⟨t.1.val - s,by omega⟩
  have hb : s+b.val = t.1.val := by unfold b; simp; omega
  have he : OpenAdjacent a b := by
    rcases ho with hh|hh|hh
    · left
      apply Fin.ext
      have hval : s + a.val = t.1.val := congrArg Fin.val hh
      omega
    · change s + a.val + 1 = t.1.val at hh
      exact Or.inr (Or.inl (by omega))
    · change t.1.val + 1 = s + a.val at hh
      exact Or.inr (Or.inr (by omega))
  exact ht ⟨⟨(b,t.2),he⟩,Prod.ext (Fin.ext hb) rfl⟩

def DirectionReference (e : Site W n ↪ Site W L) (i : Site W n) (a : Fin n) (w : ℂ)
    (X : BandMatrix W L) : Prop :=
  let T := shiftedBandMatrix X w
  DirectionSupported e a T ∧ T.det ≠ 0 ∧ T⁻¹ (e (a,i.2)) (e i) ≠ 0

theorem directionReference_open (hW : 0<W) (i : Site W n) (a : Fin n) (w : ℂ) :
    ∀ᵐ X ∂openMatrixLaw W n, DirectionReference (Function.Embedding.refl _) i a w X := by
  filter_upwards [ae_openMatrixLaw_supported W n,ae_open_shiftedBandMatrix_det_ne_zero hW w,
    ae_openResolventEntry_ne_zero hW w (a,i.2) i] with X hs hd hx
  exact ⟨(directionSupported_open hs a).shift w,hd,hx⟩

theorem directionReference_ring (hW : 0<W) (i : Site W n) (w : ℂ) (s : ℕ) (hl : s+n ≤ L)
    (ha : 0<a.val) (ha' : a.val+1<n) :
    ∀ᵐ X ∂matrixLaw W L, DirectionReference (boxIntervalSiteEmbedding W s hl) i a w X := by
  let e := boxIntervalSiteEmbedding W s hl
  filter_upwards [ae_ringMatrixLaw_supported W L,ae_ring_shiftedBandMatrix_det_ne_zero hW w,
    ae_ringResolventEntry_ne_zero hW w (e (a,i.2)) (e i)] with X hs hd hx
  exact ⟨(directionSupported_ring hs s hl ha ha').shift w,hd,hx⟩

end NHBandPoisson

