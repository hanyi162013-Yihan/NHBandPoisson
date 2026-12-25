module

public import NHBandPoisson.RevisedCorePad
public import NHBandPoisson.RevisedCorePropagation

/-! An open interval or a periodic arc cuts out a fresh open sample if
the bonds between its two endpoints are omitted. The pullback preserves
the full homogeneous equations at every interior row. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set

namespace NHBandPoisson

variable {W L n m : ℕ}

abbrev RevisedCoreEntries (W : ℕ) (Q : Fin L → Fin L → Prop) :=
  {p : Site W L × Site W L // Q p.1.1 p.2.1}

def revisedCoreAssemble (Q : Fin L → Fin L → Prop) [DecidableRel Q]
    (x : RevisedCoreEntries W Q → ℂ) : BandMatrix W L :=
  Matrix.of fun i j ↦ if h : Q i.1 j.1 then x ⟨(i,j),h⟩ else 0

def revisedCoreAmbientLaw (W : ℕ) (Q : Fin L → Fin L → Prop) [DecidableRel Q] :=
  (Measure.pi (fun _ : RevisedCoreEntries W Q ↦ entryLaw W)).map (revisedCoreAssemble Q)

theorem continuous_revisedCoreAssemble (W : ℕ) (Q : Fin L → Fin L → Prop) [DecidableRel Q] :
    Continuous (revisedCoreAssemble (W:=W) Q) := by
  apply continuous_matrix
  intro i j
  by_cases h : Q i.1 j.1
  · simp only [revisedCoreAssemble,Matrix.of_apply,dite_eq_left h]
    exact continuous_apply _
  · simp only [revisedCoreAssemble,Matrix.of_apply,dite_eq_right h]
    exact continuous_const

structure RevisedCoreArc (Q : Fin L → Fin L → Prop) (m : ℕ) where
  block : Fin m ↪ Fin L
  bond : ∀ i j, OpenAdjacent i j → Q (block i) (block j)
  interior : ∀ i, ¬ revisedCoreEnd i → ∀ b, Q (block i) b →
    ∃ j, OpenAdjacent i j ∧ block j = b

namespace RevisedCoreArc

variable {Q : Fin L → Fin L → Prop} (A : RevisedCoreArc Q m)

def site (W : ℕ) : Site W m ↪ Site W L where
  toFun i := (A.block i.1,i.2)
  inj' := fun _ _ h ↦ Prod.ext (A.block.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2

def entry (W : ℕ) : OpenDirectedEntry W m ↪ RevisedCoreEntries W Q where
  toFun p := ⟨(A.site W p.val.1,A.site W p.val.2),A.bond _ _ p.property⟩
  inj' := by
    intro i j h
    have h := Prod.mk.inj (Subtype.ext_iff.mp h)
    exact Subtype.ext (Prod.ext ((A.site W).injective h.1) ((A.site W).injective h.2))

def pull (X : BandMatrix W L) : BandMatrix W m :=
  Matrix.of fun i j ↦ if OpenAdjacent i.1 j.1 then X (A.site W i) (A.site W j) else 0

theorem continuous_pull (W : ℕ) : Continuous (A.pull (W:=W)) := by
  apply continuous_matrix
  intro i j
  by_cases h : OpenAdjacent i.1 j.1
  · simp only [pull,Matrix.of_apply,ite_eq_left h]
    exact continuous_id.matrix_elem _ _
  · simp only [pull,Matrix.of_apply,ite_eq_right h]
    exact continuous_const

theorem preserving [DecidableRel Q] (W : ℕ) :
    MeasurePreserving A.pull (revisedCoreAmbientLaw W Q) (openMatrixLaw W m) := by
  have h := measurePreserving_pi_restrict_embedding (A.entry W) (entryLaw W)
  have ha : MeasurePreserving assembleOpen (openSampleLaw W m) (openMatrixLaw W m) :=
    ⟨(continuous_assembleOpen W m).measurable,rfl⟩
  refine ⟨(A.continuous_pull W).measurable,?_⟩
  rw [revisedCoreAmbientLaw,Measure.map_map (A.continuous_pull W).measurable
    (continuous_revisedCoreAssemble W Q).measurable]
  have he : A.pull ∘ revisedCoreAssemble (W:=W) Q =
      assembleOpen ∘ (fun x : RevisedCoreEntries W Q → ℂ ↦ x ∘ A.entry W) := by
    funext x
    ext i j
    by_cases hij : OpenAdjacent i.1 j.1
    · have hb : Q (A.site W i).1 (A.site W j).1 := A.bond _ _ hij
      simp only [Function.comp_apply,pull,revisedCoreAssemble,assembleOpen,Matrix.of_apply,
        ite_eq_left hij,dite_eq_left hij,dite_eq_left hb]
      rfl
    · simp [pull,assembleOpen,hij]
  rw [he]
  exact (ha.comp h).map_eq

theorem uses {E : Type*} {S : Set (Fin L)} (hS : ∀ i, ¬ revisedCoreEnd i → A.block i ∈ S)
    {F : BandMatrix W m → E} (hF : RevisedCoreUsesRows {i | ¬ revisedCoreEnd i} F) :
    RevisedCoreUsesRows S (F ∘ A.pull) := by
  intro X Y h
  apply hF
  intro i hi j
  simp only [pull,Matrix.of_apply,h (A.site W i) (hS i.1 hi) (A.site W j)]

theorem pull_eq (X : BandMatrix W L)
    (hX : ∀ i j : Site W L, ¬ Q i.1 j.1 → X i j = 0) (i : Site W m)
    (hi : ¬ revisedCoreEnd i.1) (w : ℂ) (v : BandVector W L) :
    (shiftedBandMatrix (A.pull X) w *ᵥ (v ∘ A.site W)) i =
      (shiftedBandMatrix X w *ᵥ v) (A.site W i) := by
  have he (j : Site W m) : A.pull X i j = X (A.site W i) (A.site W j) := by
    by_cases h : OpenAdjacent i.1 j.1
    · simp [pull,h]
    · have hh : ¬ Q (A.site W i).1 (A.site W j).1 := by
        intro h'
        obtain ⟨k,hk,he⟩ := A.interior _ hi _ h'
        exact h ((A.block.injective he : k = j.1) ▸ hk)
      simp [pull,h,hX _ _ hh]
  have hm : (A.pull X *ᵥ (v ∘ A.site W)) i = (X *ᵥ v) (A.site W i) := by
    change (∑ j, A.pull X i j * v (A.site W j)) = ∑ j, X (A.site W i) j * v j
    rw [sum_eq_sum_embedding_of_zero_outside (A.site W) (fun j ↦ X (A.site W i) j * v j)]
    · simp_rw [he]
    · intro j hj
      have hh : ¬ Q (A.site W i).1 j.1 := by
        intro h'
        obtain ⟨k,_,hk⟩ := A.interior _ hi _ h'
        exact hj ⟨(k,j.2),Prod.ext hk rfl⟩
      rw [hX _ _ hh,zero_mul]
  simp only [shiftedBandMatrix,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    Pi.sub_apply,Pi.smul_apply,Function.comp_apply,hm]

theorem ae_pull_eq [DecidableRel Q] (W : ℕ) (w : ℂ) :
    ∀ᵐ X ∂revisedCoreAmbientLaw W Q, ∀ i : Site W m, ¬ revisedCoreEnd i.1 →
    ∀ v : BandVector W L, (shiftedBandMatrix (A.pull X) w *ᵥ (v ∘ A.site W)) i =
      (shiftedBandMatrix X w *ᵥ v) (A.site W i) := by
  have hs : ∀ᵐ X ∂revisedCoreAmbientLaw W Q,
      ∀ i j : Site W L, ¬ Q i.1 j.1 → X i j = 0 := by
    have h : MeasurableSet {X : BandMatrix W L | ∀ i j : Site W L, ¬ Q i.1 j.1 → X i j = 0} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter
        fun _ ↦ (isClosed_eq (continuous_id.matrix_elem i j) continuous_const).measurableSet
    rw [revisedCoreAmbientLaw,ae_map_iff (continuous_revisedCoreAssemble W Q).measurable.aemeasurable h]
    exact Filter.Eventually.of_forall fun x i j hij ↦ by simp [revisedCoreAssemble,hij]
  filter_upwards [hs] with X hX
  exact fun i hi ↦ A.pull_eq X hX i hi w

end RevisedCoreArc

end NHBandPoisson
