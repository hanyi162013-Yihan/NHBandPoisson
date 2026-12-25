module

public import NHBandPoisson.PoissonDirectionConditionalBound
public import NHBandPoisson.RevisedCoreArcGeometry
public import NHBandPoisson.RingMassRatioBound

/-! The line identity on a periodic arc. A cyclic arc may cross the cut in
the numbering of the blocks. Its interior windows are exactly the ambient
ring neighborhoods, with no restriction on the position of the source. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Matrix

namespace NHBandPoisson

variable {W L n m : ℕ} {a : Fin n} {i : Site W n} {p : Fin (m+1)}

abbrev DirectionRingIndex (W : ℕ) (r : Fin L) :=
  {j : Site W L // Adjacent r j.1}

namespace RevisedCoreArc

variable (B : RevisedCoreArc (Adjacent (ℓ:=L)) n)

def directionIndex (W : ℕ) (a : Fin n) :
    RevisedCoreIndex W a ↪ DirectionRingIndex W (B.block a) where
  toFun j := ⟨B.site W j.val,B.bond _ _ j.property⟩
  inj' _ _ h := Subtype.ext ((B.site W).injective (congrArg Subtype.val h))

theorem directionIndex_surjective (W : ℕ) (ha : ¬ revisedCoreEnd a) :
    Function.Surjective (B.directionIndex W a) := by
  intro j
  obtain ⟨k,hk,he⟩ := B.interior a ha _ j.property
  exact ⟨⟨(k,j.val.2),hk⟩,Subtype.ext (Prod.ext he rfl)⟩

def directionEquiv (W : ℕ) (ha : ¬ revisedCoreEnd a) :
    RevisedCoreIndex W a ≃ DirectionRingIndex W (B.block a) :=
  Equiv.ofBijective _ ⟨(B.directionIndex W a).injective,B.directionIndex_surjective W ha⟩

theorem directionEntry (R : DirectionRows i a p) : R.EntryLaw (B.site W) (matrixLaw W L) := by
  let e := B.site W
  have h (t : RowOffPin p × RevisedCoreIndex W a) :
      Adjacent (R.pair e t).1.1 (R.pair e t).2.1 := by
    change Adjacent (B.block (R.sites t.1.val).1) (B.block t.2.val.1)
    rw [R.block]
    exact B.bond _ _ t.2.property
  let g : (RowOffPin p × RevisedCoreIndex W a) ↪ DirectedEntry W L :=
    ⟨fun t ↦ ⟨R.pair e t,h t⟩,fun _ _ hh ↦ (R.pair e).injective (congrArg Subtype.val hh)⟩
  apply R.entry_of_sample e assemble (continuous_assemble _ _).measurable g
  intro x j k
  change assemble x (R.pair e (j,k)).1 (R.pair e (j,k)).2 = _
  simp [assemble,h (j,k)]
  rfl

theorem directionSupport (ha : ¬ revisedCoreEnd a) {X : BandMatrix W L}
    (hs : ringPathSupportedMatrix X) : DirectionSupported (B.site W) a X := by
  intro y t ht
  apply hs
  intro h
  obtain ⟨k,hk,he⟩ := B.interior a ha t.1 h
  exact ht ⟨⟨(k,t.2),hk⟩,Prod.ext he rfl⟩

theorem directionLine (hW : 0<W) (i : Site W n) (ha : ¬ revisedCoreEnd a) (w : ℂ) :
    ∀ᵐ X ∂matrixLaw W L, DirectionLineLaw (matrixLaw W L)
      (fun Y ↦ directionColumn (B.site W) i a w (directionRefresh (B.block a) (X,Y))) w := by
  have hplace (a : Fin n) (y : Fin W) : DirectionPlacement (B.site W) a y :=
    fun t ↦ ⟨fun h ↦ ⟨t.2,Prod.ext h rfl⟩,by rintro ⟨k,rfl⟩; rfl⟩
  apply directionLine_at (B.site W) w hW directionRefresh_matrixLaw hplace
    (fun R ↦ B.directionEntry R)
  filter_upwards [ae_ringMatrixLaw_supported W L,ae_ring_shiftedBandMatrix_det_ne_zero hW w,
    ae_ringResolventEntry_ne_zero hW w (B.site W (a,i.2)) (B.site W i)] with X hs hd hx
  exact ⟨(B.directionSupport ha hs).shift w,hd,hx⟩

end RevisedCoreArc

end NHBandPoisson
