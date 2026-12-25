module

public import NHBandPoisson.Eigenlines
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! An algebraic witness for nonvanishing principal-minor resultants on the ring. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

def scalarCycle (W ℓ : ℕ) : Equiv.Perm (Site W ℓ) :=
  (finProdFinEquiv.trans (finRotate (ℓ * W))).trans finProdFinEquiv.symm

theorem scalarCycle_reaches (i j : Site W ℓ) :
    ∃ k : ℕ, (scalarCycle W ℓ)^[k] i = j := by
  let e : Site W ℓ ≃ Fin (ℓ * W) := finProdFinEquiv
  let : NeZero (ℓ * W) := (e i).neZero
  let step := finRotate (ℓ * W)
  let d := e j - e i
  have he (k : ℕ) : e ((scalarCycle W ℓ)^[k] i) = step^[k] (e i) := by
    induction k with
    | zero => rfl
    | succ k hk =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change e (e.symm (step (e ((scalarCycle W ℓ)^[k] i)))) = _
      rw [e.apply_symm_apply, hk]
  refine ⟨d.val, e.injective ?_⟩
  rw [he, show step = finRotate (ℓ * W) from rfl,
    ← finCycle_eq_finRotate_iterate (k := d), finCycle_apply]
  simp [d]

theorem adjacent_scalarCycle (hℓ : 4 ≤ ℓ) (i : Site W ℓ) :
    Adjacent i.1 (scalarCycle W ℓ i).1 := by
  let e : Site W ℓ ≃ Fin (ℓ * W) := finProdFinEquiv
  let : NeZero (ℓ * W) := (e i).neZero
  have hW : 0 < W := i.2.pos
  have hN : 1 < ℓ * W := by nlinarith
  have hstep : (finRotate (ℓ * W) (e i)).val =
      (i.2.val + W * i.1.val + 1) % (ℓ * W) := by
    rw [finRotate_apply, Fin.add_def, Fin.val_one', Nat.mod_eq_of_lt hN]
    rfl
  have hb : (scalarCycle W ℓ i).1.val =
      ((i.2.val + W * i.1.val + 1) % (ℓ * W)) / W := by
    change (finRotate (ℓ * W) (e i)).val / W = _
    rw [hstep]
  by_cases ha : i.2.val + 1 < W
  · have hsum : i.2.val + W * i.1.val + 1 < ℓ * W := by
      calc
        _ = i.2.val + 1 + W * i.1.val := by ring
        _ < W + W * i.1.val := Nat.add_lt_add_right ha _
        _ = (i.1.val + 1) * W := by ring
        _ ≤ _ := Nat.mul_le_mul_right W (Nat.succ_le_of_lt i.1.isLt)
    left
    apply Fin.ext
    rw [hb, Nat.mod_eq_of_lt hsum, show i.2.val + W * i.1.val + 1 =
      i.2.val + 1 + W * i.1.val by ring, Nat.add_mul_div_left _ _ hW,
      Nat.div_eq_of_lt ha, zero_add]
  · have ha' : i.2.val + 1 = W := by omega
    right
    left
    have heq : i.2.val + W * i.1.val + 1 = W * (i.1.val + 1) := by
      calc
        _ = (i.2.val + 1) + W * i.1.val := by ring
        _ = W + W * i.1.val := by rw [ha']
        _ = _ := by ring
    rw [hb, heq]
    rw [mul_comm ℓ W, Nat.mul_mod_mul_left, Nat.mul_div_cancel_left _ hW]

/-- A directed cyclic shift on scalar sites, supported in the allowed band. -/
def cyclicShift (W ℓ : ℕ) : BandMatrix W ℓ :=
  fun i j ↦ if j = scalarCycle W ℓ i then 1 else 0

theorem cyclicShift_realizable (hℓ : 4 ≤ ℓ) :
    ∃ x : DirectedEntry W ℓ → ℂ, assemble x = cyclicShift W ℓ := by
  refine ⟨fun p ↦ cyclicShift W ℓ p.val.1 p.val.2, ?_⟩
  ext i j
  by_cases h : Adjacent i.1 j.1
  · simp [assemble, h]
  · have hn : j ≠ scalarCycle W ℓ i := fun he ↦ h (he.symm ▸ adjacent_scalarCycle hℓ i)
    simp [assemble, cyclicShift, h, hn]

theorem cyclicShift_mulVec (v : BandVector W ℓ) :
    cyclicShift W ℓ *ᵥ v = fun i ↦ v (scalarCycle W ℓ i) := by
  funext i
  simp [Matrix.mulVec, dotProduct, cyclicShift, ite_mul]

abbrev DeletedSite (i : Site W ℓ) := {j : Site W ℓ // j ≠ i}

def principalMinor (A : BandMatrix W ℓ) (i : Site W ℓ) :
    Matrix (DeletedSite i) (DeletedSite i) ℂ :=
  A.submatrix Subtype.val Subtype.val

def extendAtZero (i : Site W ℓ) (v : DeletedSite i → ℂ) : BandVector W ℓ :=
  fun j ↦ if h : j ≠ i then v ⟨j, h⟩ else 0

@[simp] theorem extendAtZero_at_removed (i : Site W ℓ) (v : DeletedSite i → ℂ) :
    extendAtZero i v i = 0 := by simp [extendAtZero]

@[simp] theorem extendAtZero_at_retained (i : Site W ℓ) (v : DeletedSite i → ℂ)
    (j : DeletedSite i) : extendAtZero i v j.val = v j := by
  simp [extendAtZero, j.property]

theorem extendAtZero_restrict {i : Site W ℓ} {v : BandVector W ℓ} (h : v i = 0) :
    extendAtZero i (fun j ↦ v j.val) = v := by
  funext j
  by_cases hj : j = i
  · subst j; simp [h]
  · simp [extendAtZero, hj]

theorem principalMinor_mulVec (A : BandMatrix W ℓ) (i : Site W ℓ)
    (v : DeletedSite i → ℂ) (j : DeletedSite i) :
    (principalMinor A i *ᵥ v) j = (A *ᵥ extendAtZero i v) j.val := by
  simp only [Matrix.mulVec, dotProduct, principalMinor, Matrix.submatrix_apply]
  calc
    _ = ∑ k : DeletedSite i, A j.val k.val * extendAtZero i v k.val := by
      simp only [extendAtZero_at_retained]
    _ = ∑ k ∈ Finset.univ.filter (· ≠ i), A j.val k * extendAtZero i v k :=
      by simpa using (Finset.sum_subtype_eq_sum_filter
        (s := Finset.univ) (p := fun k ↦ k ≠ i) (fun k ↦ A j.val k * extendAtZero i v k))
    _ = _ := by
      simp only [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : k = i
      · subst k; simp
      · simp [h]

private theorem cyclicShift_charpoly_eval_zero_ne :
    (cyclicShift W ℓ).charpoly.eval 0 ≠ 0 := by
  change ¬ (cyclicShift W ℓ).charpoly.IsRoot 0
  rw [← Matrix.charpoly_mulVecLin,
    ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  intro hz
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  have hv0 : (fun i ↦ v (scalarCycle W ℓ i)) = 0 := by
    obtain h := hv.apply_eq_smul
    change cyclicShift W ℓ *ᵥ v = 0 • v at h
    rwa [cyclicShift_mulVec, zero_smul] at h
  apply hv.2
  funext i
  have h := congrFun hv0 ((scalarCycle W ℓ).symm i)
  simpa only [Equiv.apply_symm_apply, Pi.zero_apply] using h

private theorem principalMinor_cyclicShift_isRoot_only_zero (i : Site W ℓ)
    {z : ℂ} (hz : (principalMinor (cyclicShift W ℓ) i).charpoly.IsRoot z) : z = 0 := by
  by_contra hnonzero
  have he := (Module.End.hasEigenvalue_iff_isRoot_charpoly
    (principalMinor (cyclicShift W ℓ) i).mulVecLin z).2 (by
    simpa only [Matrix.charpoly_mulVecLin] using hz)
  obtain ⟨v, hv⟩ := he.exists_hasEigenvector
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv.2
  change v j ≠ 0 at hj
  have hprop (k : Site W ℓ) (hk : extendAtZero i v k ≠ 0) :
      extendAtZero i v (scalarCycle W ℓ k) ≠ 0 := by
    have hk' : k ≠ i := by
      rintro rfl; exact hk (extendAtZero_at_removed _ _)
    let j' : DeletedSite i := ⟨k, hk'⟩
    have heq := congrFun hv.apply_eq_smul j'
    change (principalMinor (cyclicShift W ℓ) i *ᵥ v) j' = z * v j' at heq
    rw [principalMinor_mulVec, cyclicShift_mulVec] at heq
    change extendAtZero i v (scalarCycle W ℓ k) = z * v j' at heq
    rw [heq]
    exact mul_ne_zero hnonzero (by simpa only [← extendAtZero_at_retained i v j'] using hk)
  have hiter (n : ℕ) : extendAtZero i v ((scalarCycle W ℓ)^[n] j.val) ≠ 0 := by
    induction n with
    | zero => simpa only [Function.iterate_zero_apply, extendAtZero_at_retained] using hj
    | succ n hn => rw [Function.iterate_succ_apply']; exact hprop _ hn
  obtain ⟨n, hn⟩ := scalarCycle_reaches j.val i
  exact hiter n (by rw [hn, extendAtZero_at_removed])

theorem cyclicShift_charpoly_coprime_principalMinor (i : Site W ℓ) :
    IsCoprime (cyclicShift W ℓ).charpoly (principalMinor (cyclicShift W ℓ) i).charpoly := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).2
  intro z
  by_cases hz : z = 0
  · subst z
    exact Or.inl (by simpa only [Polynomial.coe_aeval_eq_eval] using
      (cyclicShift_charpoly_eval_zero_ne (W := W) (ℓ := ℓ)))
  · apply Or.inr
    rw [Polynomial.coe_aeval_eq_eval]
    exact fun he ↦ hz (principalMinor_cyclicShift_isRoot_only_zero i he)

end NHBandPoisson
