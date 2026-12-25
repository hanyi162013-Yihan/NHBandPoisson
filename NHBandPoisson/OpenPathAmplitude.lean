module

public import NHBandPoisson.OpenKernelAlignedEnergy

/-! Converting a retained amplitude row to the two incident path bonds. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

/-- Any row supported on the nearest neighbors and with zero total sum
has a cumulative sum supported on the two incident bonds. -/
theorem sum_openPathPrefix_eq_incident {n : ℕ} (r : Fin (n+1))
    (w : Fin (n+1) → ℂ) (hs : ∀ b, ¬OpenAdjacent r b → w b = 0)
    (hzero : (∑ b, w b) = 0) (e : Fin n) :
    (∑ b, if b.val ≤ e.val then w b else 0) =
      if r=e.succ then w e.castSucc else if r=e.castSucc then -w e.succ else 0 := by
  by_cases hR : r=e.succ
  · subst r
    rw [ite_eq_left rfl,Finset.sum_eq_single e.castSucc]
    · simp
    · intro b _ hb
      by_cases he : b.val ≤ e.val
      · rw [ite_eq_left he]
        apply hs
        intro ha
        apply hb
        apply Fin.ext
        simp only [Fin.val_castSucc]
        rcases ha with h | h | h
        · have hv := congrArg Fin.val h
          simp only [Fin.val_succ] at hv
          omega
        · simp only [Fin.val_succ] at h
          omega
        · simp only [Fin.val_succ] at h
          omega
      · rw [ite_eq_right he]
    · simp
  · by_cases hL : r=e.castSucc
    · subst r
      rw [ite_eq_right hR,ite_eq_left rfl]
      have hu : (∑ b : Fin (n+1), if e.val < b.val then w b else 0) = w e.succ := by
        rw [Finset.sum_eq_single e.succ]
        · simp
        · intro b _ hb
          by_cases he : e.val < b.val
          · rw [ite_eq_left he]
            apply hs
            intro ha
            apply hb
            apply Fin.ext
            simp only [Fin.val_succ]
            rcases ha with h | h | h
            · have hv := congrArg Fin.val h
              simp only [Fin.val_castSucc] at hv
              omega
            · simp only [Fin.val_castSucc] at h
              omega
            · simp only [Fin.val_castSucc] at h
              omega
          · rw [ite_eq_right he]
        · simp
      have hSum : (∑ b : Fin (n+1), if b.val ≤ e.val then w b else 0) +
          (∑ b : Fin (n+1), if e.val < b.val then w b else 0) = ∑ b, w b := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro b _
        by_cases hb : b.val ≤ e.val
        · simp only [ite_eq_left hb,ite_eq_right (not_lt.mpr hb),add_zero]
        · simp only [ite_eq_right hb,ite_eq_left (lt_of_not_ge hb),zero_add]
      rw [hu,hzero] at hSum
      exact eq_neg_of_add_eq_zero_left hSum
    · rw [ite_eq_right hR,ite_eq_right hL]
      have hRv : r.val ≠ e.val+1 := fun h ↦ hR (Fin.ext h)
      have hLv : r.val ≠ e.val := fun h ↦ hL (Fin.ext h)
      by_cases hr : r.val < e.val
      · calc
          _ = ∑ b, w b := by
            apply Finset.sum_congr rfl
            intro b _
            by_cases hb : b.val ≤ e.val
            · rw [ite_eq_left hb]
            · rw [ite_eq_right hb]
              symm
              apply hs
              intro h
              rcases h with h | h | h
              · have hv := congrArg Fin.val h
                omega
              · omega
              · omega
          _ = 0 := hzero
      · apply Finset.sum_eq_zero
        intro b _
        by_cases hb : b.val ≤ e.val
        · rw [ite_eq_left hb]
          apply hs
          intro h
          rcases h with h | h | h
          · have hv := congrArg Fin.val h
            omega
          · omega
          · omega
        · rw [ite_eq_right hb]

/-- At an aligned kernel vector the mass-weighted amplitude coordinates
sum to zero in each row. -/
theorem sum_alignedAmplitudeRow_eq_zero {W n : ℕ} (R : BandMatrix W (n+1))
    (a : Fin W) (μ : Fin (n+1) → ℝ) (hR : R *ᵥ alignedVector a μ = 0)
    (r : Site W (n+1)) :
    (∑ b, R r (b,a) * (Real.sqrt (μ b) : ℂ)) = 0 := by
  have h := congrFun hR r
  change (∑ j, R r j * alignedVector a μ j) = 0 at h
  rw [Fintype.sum_prod_type] at h
  have he (b : Fin (n+1)) : (∑ j : Fin W, R r (b,j) * alignedVector a μ (b,j)) =
      R r (b,a) * (Real.sqrt (μ b) : ℂ) := by
    rw [Finset.sum_eq_single a]
    · simp [alignedVector]
    · intro j _ hj
      simp [alignedVector,hj]
    · simp
  simp_rw [he] at h
  exact h

/-- A weighted prefix of the retained amplitude columns is one of the
two outward amplitudes, with the indicated orientation. -/
theorem alignedAmplitudePrefix_eq_incident {W n : ℕ} (R : BandMatrix W (n+1))
    (a : Fin W) (μ : Fin (n+1) → ℝ) (hR : R *ᵥ alignedVector a μ = 0)
    (hS : ∀ r j, ¬OpenAdjacent r.1 j.1 → R r j = 0)
    (r : Site W (n+1)) (e : Fin n) :
    (∑ b : Fin (n+1), if b.val ≤ e.val then R r (b,a) * (Real.sqrt (μ b) : ℂ) else 0) =
      if r.1=e.succ then R r (e.castSucc,a) * (Real.sqrt (μ e.castSucc) : ℂ)
      else if r.1=e.castSucc then -(R r (e.succ,a) * (Real.sqrt (μ e.succ) : ℂ)) else 0 := by
  apply sum_openPathPrefix_eq_incident r.1 (fun b ↦ R r (b,a) * (Real.sqrt (μ b) : ℂ)) _ _
  · intro b hb
    rw [hS r (b,a) hb,zero_mul]
  · exact sum_alignedAmplitudeRow_eq_zero R a μ hR r

end NHBandPoisson
