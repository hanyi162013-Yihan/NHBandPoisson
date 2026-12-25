module

public import NHBandPoisson.RingDiscreteMassParseval

/-! Realize each finite Fourier power spectrum as a summable
sequence on the signed integers, with one representative per residue. -/

@[expose] public noncomputable section

open AddCircle Filter
open scoped Topology

namespace NHBandPoisson

def ringSignedFrequencies (L : ℕ) : Finset ℤ :=
  Finset.univ.image (fun b : Fin L ↦ (b.val:ℤ).bmod L)

theorem injective_ringSignedFrequency (L : ℕ) :
    Function.Injective (fun b : Fin L ↦ (b.val:ℤ).bmod L) := by
  intro a b hab
  have h := congrArg (fun j : ℤ ↦ j % (L:ℤ)) hab
  have ha : (a.val:ℤ) < L := by exact_mod_cast a.isLt
  have hb : (b.val:ℤ) < L := by exact_mod_cast b.isLt
  simp only [Int.bmod_emod,Int.emod_eq_of_lt (Int.natCast_nonneg _) ha,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) hb,Int.natCast_inj] at h
  exact Fin.ext h

theorem mem_ringSignedFrequencies_of_abs_lt_half {L : ℕ} (j : ℤ) (h : 2*j.natAbs < L) :
    j ∈ ringSignedFrequencies L := by
  have hL : 0 < (L:ℤ) := by omega
  let b : Fin L := ⟨(j % L).toNat, by have := Int.emod_lt_of_pos j hL; omega⟩
  have hb : (b.val:ℤ) = j % L := Int.toNat_of_nonneg (Int.emod_nonneg _ hL.ne')
  have hj : j.bmod L = j := Int.bmod_eq_of_le_mul_two (by omega) (by omega)
  exact Finset.mem_image.mpr ⟨b,Finset.mem_univ _,by rw [hb,Int.emod_bmod,hj]⟩

theorem eventually_mem_ringSignedFrequencies {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) (j : ℤ) :
    ∀ᶠ n in atTop, j ∈ ringSignedFrequencies (L n) :=
  (hL.eventually (eventually_ge_atTop (2*j.natAbs+1))).mono fun _ h ↦
    mem_ringSignedFrequencies_of_abs_lt_half j h

theorem blockMassVectorFourierCoordinate_bmod {L : ℕ} [NeZero L] (j : ℤ) (x : Fin L → ℝ) :
    blockMassVectorFourierCoordinate (j.bmod L) x = blockMassVectorFourierCoordinate j x := by
  unfold blockMassVectorFourierCoordinate
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  conv_rhs => rw [← Int.bmod_add_bdiv j L,neg_add,fourier_add]
  rw [fourier_blockCoordinate_dvd_eq_one (show (L:ℤ) ∣ -((L:ℤ)*j.bdiv L) from dvd_neg.mpr (dvd_mul_right _ _)),
    mul_one]

def ringSignedMassPower {L : ℕ} (x : Fin L → ℝ) (j : ℤ) : ℝ :=
  if j ∈ ringSignedFrequencies L then ‖blockMassVectorFourierCoordinate j x‖^2 else 0

theorem ringSignedMassPower_nonneg {L : ℕ} (x : Fin L → ℝ) (j : ℤ) :
    0 ≤ ringSignedMassPower x j := by
  unfold ringSignedMassPower
  split <;> positivity

theorem continuous_ringSignedMassPower {L : ℕ} (j : ℤ) :
    Continuous (fun x : Fin L → ℝ ↦ ringSignedMassPower x j) := by
  by_cases hj : j ∈ ringSignedFrequencies L
  · simp only [ringSignedMassPower,ite_eq_left hj]
    exact (continuous_blockMassVectorFourierCoordinate (L := L) j).norm.fun_pow 2
  · simpa only [ringSignedMassPower,ite_eq_right hj] using
      (continuous_const : Continuous (fun _ : Fin L → ℝ ↦ (0:ℝ)))

theorem tsum_ringSignedMassPower {L : ℕ} [NeZero L] (x : Fin L → ℝ) :
    (∑' j : ℤ, ringSignedMassPower x j) = ((L:ℝ)⁻¹)*(∑ b, (x b-1)^2) := by
  rw [tsum_eq_sum (f := ringSignedMassPower x) (s := ringSignedFrequencies L)
    (fun j hj ↦ ite_eq_right hj)]
  unfold ringSignedFrequencies
  rw [Finset.sum_image (injective_ringSignedFrequency L).injOn,← sum_sq_blockMassVectorFourierCoordinate]
  apply Finset.sum_congr rfl
  intro b _
  have hb : (b.val:ℤ).bmod L ∈ ringSignedFrequencies L :=
    Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩
  rw [ringSignedMassPower,ite_eq_left hb,blockMassVectorFourierCoordinate_bmod]

end NHBandPoisson
