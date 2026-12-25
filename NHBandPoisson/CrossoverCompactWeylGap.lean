module

public import NHBandPoisson.CrossoverCholeskyWeylDrift
public import NHBandPoisson.GinibreUnitaryHeatNormalization

/-! The nonconstant unitary modes have energy at least half the rank.
The determinant character reaches that energy. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

def crossoverWeylDisplacement {k : ℕ} (a : GinibreWeylMode k) (i : Fin k) : ℤ :=
  a.val i - (i.val : ℤ)

theorem monotone_crossoverWeylDisplacement {k : ℕ} (a : GinibreWeylMode k) :
    Monotone (crossoverWeylDisplacement a) := by
  cases k with
  | zero => intro i; exact Fin.elim0 i
  | succ k =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have h := a.property (Fin.castSucc_lt_succ (i := i))
    simp only [crossoverWeylDisplacement,Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one]
    omega

theorem ginibreWeylModeEnergy_displacement {k : ℕ} (a : GinibreWeylMode k) :
    let b (i : Fin k) : ℝ := crossoverWeylDisplacement a i
    4*ginibreWeylModeEnergy a = 2*(∑ i, (b i)^2) +
      ∑ i, ∑ j, if j < i then 2*(b i-b j) else 0 := by
  intro b
  rw [sum_crossoverCholeskyRootDifferences]
  let c := ginibreWeylFrequencyCenter k
  have h i : ((a.val i:ℝ)-c)^2 = ((i.val:ℝ)-c)^2+(b i)^2+2*((i.val:ℝ)-c)*b i := by
    dsimp only [b,crossoverWeylDisplacement]
    push_cast
    ring
  unfold ginibreWeylModeEnergy ginibreWeylZeroEnergy
  change 4*(((∑ i, ((a.val i:ℝ)-c)^2)-(∑ i : Fin k, ((i.val:ℝ)-c)^2))/2)=_
  simp_rw [h,Finset.sum_add_distrib]
  have hLin (i : Fin k) : 4*((i.val:ℝ)-c)*b i=2*(2*((i.val:ℝ)-c)*b i) := by ring
  change _=2*(∑ i,(b i)^2)+∑ i,4*((i.val:ℝ)-c)*b i
  simp_rw [hLin,← Finset.mul_sum]
  ring

theorem ginibreWeylModeEnergy_gap {k : ℕ} {a : GinibreWeylMode k}
    (ha : a ≠ ginibreWeylTrivialMode k) : (k:ℝ)/2 ≤ ginibreWeylModeEnergy a := by
  classical
  let b (i : Fin k) : ℝ := crossoverWeylDisplacement a i
  have hb : Monotone b := by
    intro i j hij
    dsimp only [b]
    exact_mod_cast monotone_crossoverWeylDisplacement a hij
  obtain ⟨z,hz⟩ : ∃ z, crossoverWeylDisplacement a z ≠ 0 := by
    by_contra! h
    apply ha
    apply Subtype.ext
    funext i
    exact sub_eq_zero.mp (h i)
  have hOne (i : Fin k) (hi : crossoverWeylDisplacement a i≠0) : 1≤|b i| := by
    have h : (1:ℤ)≤|crossoverWeylDisplacement a i| := by
      have := abs_pos.mpr hi
      omega
    dsimp only [b]
    exact_mod_cast h
  let F (i j : Fin k) : ℝ := if j < i then 2*(b i-b j) else 0
  have hF (i j) : 0≤F i j := by
    unfold F
    split
    next h => linarith [hb h.le]
    next => rfl
  have hdiag : F z z=0 := by simp [F]
  have hPair i : F i z+F z i=2*|b i-b z| := by
    rcases lt_trichotomy i z with h|rfl|h
    · simp only [F,ite_eq_right (not_lt.mpr h.le),ite_eq_left h,zero_add,abs_of_nonpos (sub_nonpos.mpr (hb h.le))]
      ring
    · simp [F]
    · simp [F,h,not_lt.mpr h.le,abs_of_nonneg (sub_nonneg.mpr (hb h.le))]
  have hAt i : 2≤2*(b i)^2+(F i z+F z i) := by
    rw [hPair]
    by_cases hi : crossoverWeylDisplacement a i=0
    · have hbi : b i=0 := by simp [b,hi]
      simp only [hbi,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_sub,abs_neg,zero_add]
      linarith [hOne z hz]
    · have hh := mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) (hOne i hi)
      rw [← sq_abs (b i)]
      nlinarith [abs_nonneg (b i-b z)]
  have hRow i : (if i=z then ∑ j,F z j else 0)+F i z≤∑ j,F i j := by
    by_cases hi : i=z
    · subst i; simp [hdiag]
    · simp only [ite_eq_right hi,zero_add]
      exact Finset.single_le_sum (fun j _ ↦ hF i j) (Finset.mem_univ z)
  have hCount := Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ hAt i)
  have hRows := Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ hRow i)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hRows
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Finset.sum_add_distrib,← Finset.mul_sum] at hCount
  have hEnergy := ginibreWeylModeEnergy_displacement a
  change 4*ginibreWeylModeEnergy a=2*(∑ i,(b i)^2)+∑ i,∑ j,F i j at hEnergy
  linarith

def crossoverDeterminantMode (k : ℕ) : GinibreWeylMode k :=
  ⟨fun i ↦ (i.val:ℤ)+1,fun i j hij ↦ by
    change (i.val:ℤ)+1 < (j.val:ℤ)+1
    exact add_lt_add_left (Int.ofNat_lt.mpr hij) 1⟩

theorem ginibreWeylModeEnergy_determinantMode (k : ℕ) :
    ginibreWeylModeEnergy (crossoverDeterminantMode k)=(k:ℝ)/2 := by
  have h := ginibreWeylModeEnergy_displacement (crossoverDeterminantMode k)
  simp [crossoverWeylDisplacement,crossoverDeterminantMode] at h
  change 4*ginibreWeylModeEnergy (crossoverDeterminantMode k)=2*(k:ℝ) at h
  linarith

theorem ginibreWeylModeDimension_determinantMode (k : ℕ) :
    ginibreWeylModeDimension (crossoverDeterminantMode k)=1 := by
  rw [← ginibreWeylTrivialMode_dimension k]
  simp [ginibreWeylModeDimension,crossoverDeterminantMode,ginibreWeylTrivialMode]

end NHBandPoisson
