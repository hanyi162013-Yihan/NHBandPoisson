module

public import NHBandPoisson.CyclicBlockGeometry

/-! Any short cyclic block ball whose labels change lies in a thin
collar of a label-change edge. -/

@[expose] public section

open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing

namespace NHBandPoisson

variable {I : Type*} {L : ℕ} [NeZero L]

noncomputable def cyclicLabelBoundary (f : Fin L → I) : Finset (Fin L) := by
  classical
  exact Finset.univ.filter (fun b ↦ f (b+1)≠f b)

noncomputable def cyclicLabelCollar (f : Fin L → I) (r : ℕ) : Finset (Fin L) := by
  classical
  exact (cyclicLabelBoundary f).biUnion (fun b ↦ cyclicBlockBall b r)

theorem mem_cyclicLabelBoundary {f : Fin L → I} {b : Fin L} :
    b ∈ cyclicLabelBoundary f ↔ f (b+1)≠f b := by
  classical
  simp [cyclicLabelBoundary]

theorem mem_cyclicLabelCollar {f : Fin L → I} {r : ℕ} {b : Fin L} :
    b ∈ cyclicLabelCollar f r ↔ ∃ a∈cyclicLabelBoundary f,cyclicBlockDistance a b≤r := by
  classical
  simp only [cyclicLabelCollar,Finset.mem_biUnion,mem_cyclicBlockBall]

theorem card_cyclicLabelCollar_le (f : Fin L → I) (r : ℕ) :
    (cyclicLabelCollar f r).card≤(cyclicLabelBoundary f).card*(2*r+1) := by
  classical
  unfold cyclicLabelCollar
  calc
    _≤∑ a∈cyclicLabelBoundary f,(cyclicBlockBall a r).card := Finset.card_biUnion_le
    _≤∑ _a∈cyclicLabelBoundary f,(2*r+1) :=
      Finset.sum_le_sum fun a _ ↦ card_cyclicBlockBall_le a r
    _=_ := by simp [Finset.sum_const]

theorem eq_label_of_mem_cyclicBlockBall_of_notMem_cyclicLabelCollar
    {f : Fin L → I} {c b : Fin L} {r : ℕ}
    (hc : c∉cyclicLabelCollar f r) (hb : b∈cyclicBlockBall c r) : f b=f c := by
  let p (j : ℕ) := c+(((j:ℤ)-(r:ℤ):ℤ):Fin L)
  have hP (j : ℕ) (hj : j≤2*r) : p j∈cyclicBlockBall c r := by
    unfold cyclicBlockBall
    exact Finset.mem_image.mpr ⟨(j:ℤ)-(r:ℤ),Finset.mem_Icc.mpr (by omega),rfl⟩
  have hNo (j : ℕ) (hj : j≤2*r) : p j∉cyclicLabelBoundary f := by
    intro h
    apply hc
    apply mem_cyclicLabelCollar.mpr
    exact ⟨p j,h,by rw [cyclicBlockDistance_comm]; exact mem_cyclicBlockBall.mp (hP j hj)⟩
  have hNext (j : ℕ) : p (j+1)=p j+1 := by
    unfold p
    push_cast
    abel
  have hEq (j : ℕ) (hj : j≤2*r) : f (p j)=f (p 0) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj' : j≤2*r := by omega
      have h := not_ne_iff.mp (fun h ↦ hNo j hj' (mem_cyclicLabelBoundary.mpr h))
      rw [hNext,h]
      exact ih hj'
  have hCenter : p r=c := by simp [p]
  obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hb
  have ht' := Finset.mem_Icc.mp ht
  let j := (t+(r:ℤ)).toNat
  have hj₀ : (j:ℤ)=t+(r:ℤ) := Int.toNat_of_nonneg (by omega)
  have hj : j≤2*r := by omega
  have hB : p j=b := by unfold p; rw [hj₀,add_sub_cancel_right]; exact he
  rw [← hB,← hCenter]
  exact (hEq j hj).trans (hEq r (by omega)).symm

theorem cyclicBlockBall_subset_cyclicLabelCollar_of_mem
    {f : Fin L → I} {c : Fin L} {r : ℕ}
    (hc : c∈cyclicLabelCollar f r) :
    cyclicBlockBall c r⊆cyclicLabelCollar f (2*r) := by
  obtain ⟨a,ha,hDist⟩ := mem_cyclicLabelCollar.mp hc
  intro b hb
  have hB := mem_cyclicBlockBall.mp hb
  refine mem_cyclicLabelCollar.mpr ⟨a,ha,?_⟩
  exact (cyclicBlockDistance_triangle a c b).trans (by omega)

end NHBandPoisson
