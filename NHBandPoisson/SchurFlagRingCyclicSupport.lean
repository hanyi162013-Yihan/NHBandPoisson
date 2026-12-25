module

public import NHBandPoisson.CyclicSiteIntervals
public import NHBandPoisson.SchurFlagCyclicWitness
public import NHBandPoisson.SimpleSpectrum

/-! The cyclic shift of the consecutive site order is supported on the
actual periodic block band. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix BigOperators

namespace NHBandPoisson

variable {W L n k : ℕ}

def schurRingSiteIndex (h : L * W = n+1) : Site W L ≃ Fin (n+1) :=
  (linearSiteIndex W L).trans (finCongr h)

@[simp] theorem schurRingSiteIndex_val (h : L * W = n+1) (r : Site W L) :
    (schurRingSiteIndex h r).val = r.2.val + W * r.1.val := rfl

private theorem adjacent_of_schurRingSiteIndex_succ (h : L * W = n+1)
    (r t : Site W L)
    (ht : (schurRingSiteIndex h t).val = ((schurRingSiteIndex h r).val+1) % (n+1)) :
    Adjacent r.1 t.1 := by
  have hW : 0 < W := lt_of_le_of_lt (Nat.zero_le _) r.2.isLt
  by_cases ha : r.2.val + 1 < W
  · let u : Site W L := (r.1,⟨r.2.val+1,ha⟩)
    have hb : W * r.1.val + W ≤ n+1 := by
      rw [← h, Nat.mul_comm L W, ← Nat.mul_succ]
      exact Nat.mul_le_mul_left W (Nat.succ_le_of_lt r.1.isLt)
    have hlt : (schurRingSiteIndex h r).val + 1 < n+1 := by
      rw [schurRingSiteIndex_val]
      omega
    have hu : schurRingSiteIndex h t = schurRingSiteIndex h u := by
      apply Fin.ext
      rw [ht,Nat.mod_eq_of_lt hlt]
      simp only [schurRingSiteIndex_val,u]
      omega
    have eq : t = u := (schurRingSiteIndex h).injective hu
    rw [eq]
    exact Or.inl rfl
  · let b : Fin L := ⟨(r.1.val+1)%L,Nat.mod_lt _ (Nat.zero_lt_of_lt r.1.isLt)⟩
    let u : Site W L := (b,⟨0,hW⟩)
    have hLast : r.2.val+1 = W := by omega
    have he : (schurRingSiteIndex h r).val + 1 = W * (r.1.val+1) := by
      rw [schurRingSiteIndex_val,Nat.mul_succ]
      omega
    have hu : schurRingSiteIndex h t = schurRingSiteIndex h u := by
      apply Fin.ext
      rw [ht,he,schurRingSiteIndex_val,← h,Nat.mul_comm L W,Nat.mul_mod_mul_left]
      simp [u,b]
    have eq : t = u := (schurRingSiteIndex h).injective hu
    rw [eq]
    exact Or.inr (Or.inl rfl)

theorem schurCyclicShift_off_ringSupport (h : L * W = n+1)
    (r t : Site W L) (ht : ¬Adjacent r.1 t.1) :
    schurCyclicShift n (schurRingSiteIndex h r) (schurRingSiteIndex h t) = 0 := by
  have he : (schurRingSiteIndex h t).val ≠ ((schurRingSiteIndex h r).val+1)%(n+1) :=
    fun hh ↦ ht (adjacent_of_schurRingSiteIndex_succ h r t hh)
  exact ite_eq_right he

/-- The supported entry assignment realizing the directed cyclic shift. -/
def schurRingCyclicWitness (h : L * W = n+1) (e : DirectedEntry W L) : ℂ :=
  schurCyclicShift n (schurRingSiteIndex h e.val.1) (schurRingSiteIndex h e.val.2)

theorem assemble_schurRingCyclicWitness (h : L * W = n+1) :
    (assemble (schurRingCyclicWitness h)).submatrix
      (schurRingSiteIndex h).symm (schurRingSiteIndex h).symm = schurCyclicShift n := by
  ext i j
  let r := (schurRingSiteIndex h).symm i
  let t := (schurRingSiteIndex h).symm j
  have he : (assemble (schurRingCyclicWitness h)) r t =
      schurCyclicShift n (schurRingSiteIndex h r) (schurRingSiteIndex h t) := by
    by_cases hp : Adjacent r.1 t.1
    · simp only [assemble,dite_eq_left hp,schurRingCyclicWitness]
    · rw [schurCyclicShift_off_ringSupport h r t hp]
      exact dite_eq_right hp
  change (assemble (schurRingCyclicWitness h)) r t = _
  simpa only [r,t,Equiv.apply_symm_apply] using he

def schurRingPivotBlock (h : L * W = n+1) (hk : k ≤ W) (b : Fin L) : Fin k ↪ Fin (n+1) where
  toFun j := schurRingSiteIndex h (b,Fin.castLE hk j)
  inj' _ _ hij := Fin.ext (congrArg (fun r : Site W L ↦ r.2.val) ((schurRingSiteIndex h).injective hij))

theorem schurRingPivotBlock_is_consecutive (h : L * W = n+1)
    (hk : k ≤ W) (hW : 0 < W) (b : Fin L) (j : Fin k)
    (hk' : k ≤ n+1) :
    schurRingPivotBlock h hk b j =
      schurRingSiteIndex h (b,⟨0,hW⟩) + Fin.castLE hk' j := by
  apply Fin.ext
  change j.val + W*b.val = ((0+W*b.val)+j.val)%(n+1)
  have hlt : ((0+W*b.val)+j.val) < n+1 := by
    have hb : W * b.val + W ≤ n+1 := by
      rw [← h,Nat.mul_comm L W,← Nat.mul_succ]
      exact Nat.mul_le_mul_left W (Nat.succ_le_of_lt b.isLt)
    have hj := j.isLt.trans_le hk
    omega
  rw [Nat.mod_eq_of_lt hlt]
  omega

end NHBandPoisson
