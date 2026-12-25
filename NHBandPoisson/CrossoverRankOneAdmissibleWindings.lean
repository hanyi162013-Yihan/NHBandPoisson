module

public import NHBandPoisson.CrossoverPinnedRankOneDefect

/-! The principal angular increments permit finitely many
windings, with cardinality bounded linearly by the ring length. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

def crossoverRankOneAdmissibleWindings (L : ℕ) : Finset ℤ :=
  Finset.Icc (-(L:ℤ)) (L:ℤ)

theorem mem_crossoverRankOneAdmissibleWindings {L : ℕ}
    (y : Fin L → ℝ) (m : ℤ) (hy : (∑ i, y i)=2*Real.pi*(m:ℝ))
    (hY : ∀ i, |y i| ≤ Real.pi) : m ∈ crossoverRankOneAdmissibleWindings L := by
  have h := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hY i))
  rw [hy,abs_mul,abs_of_nonneg (by positivity : 0≤2*Real.pi),Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h
  have hReal : |(m:ℝ)| ≤ (L:ℝ) := by
    by_contra! h'
    have h'' := mul_lt_mul_of_pos_left h' (show 0<2*Real.pi by positivity)
    nlinarith only [h,h'',mul_nonneg (Nat.cast_nonneg L) Real.pi_pos.le]
  obtain ⟨h₁,h₂⟩ := abs_le.mp hReal
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩

theorem card_crossoverRankOneAdmissibleWindings (L : ℕ) :
    (crossoverRankOneAdmissibleWindings L).card = 2*L+1 := by
  rw [crossoverRankOneAdmissibleWindings,Int.card_Icc]
  have h : (L:ℤ)+1-(-(L:ℤ))=(2*L+1:ℕ) := by push_cast; ring
  rw [h,Int.toNat_natCast]

theorem sum_crossoverPinnedScalarPair_snd {l : ℕ} (s : ℝ) (z : Fin l → ℝ × ℝ) :
    (∑ i, (crossoverPinnedScalarPair s z i).2)=s := by
  rw [Fin.sum_univ_castSucc]
  simp [crossoverPinnedScalarPair,crossoverPinnedLastPair]

theorem crossoverPinnedRankOneDefectSet_eq_empty_of_winding {l : ℕ} (ε : ℝ)
    (D : Finset (Fin (l+1))) (m : ℤ) (hm : m ∉ crossoverRankOneAdmissibleWindings (l+1)) :
    crossoverPinnedRankOneDefectSet (2*Real.pi*(m:ℝ)) ε D = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  exact hm (mem_crossoverRankOneAdmissibleWindings _ _ (sum_crossoverPinnedScalarPair_snd _ _) hz.2.2)

end NHBandPoisson
