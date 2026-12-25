module

public import NHBandPoisson.RevisedRingHermitian
public import NHBandPoisson.NormalizedCycleRows
public import NHBandPoisson.RingAmplitudeShares

/-! Match the normalized site parameters and the local bond covariances
of the original longitudinal expansion to (C.6). -/

@[expose] public noncomputable section

open Matrix Finset
open NHBandPoisson.RevisedOpen
open scoped ComplexConjugate Fin.NatCast Fin.CommRing

namespace NHBandPoisson.RevisedRing

variable {n W : ℕ}

def forcedCount (s : Finset (Site W n)) (k : Fin n) : ℕ := W - (survivingBlockRows s k).card

def alignedProfile (μ : Fin n → ℝ) (s : Finset (Site W n)) (z : ℂ) : Profile W n :=
  ⟨μ, forcedCount s, ‖z‖^2, fun _ ↦ 1, fun _ ↦ 0⟩

theorem aligned_a [NeZero n] (μ : Fin n → ℝ) (s : Finset (Site W n)) (z : ℂ) (k : Fin n) :
    (alignedProfile μ s z).a k = (survivingBlockRows s k).card :=
  Nat.sub_sub_self (survivingBlockRows_card_le s k)

variable {μ : Fin (n+1) → ℝ} (hn : 3 ≤ n+1) (a : Fin W) (hm : ∀ i, 0 < μ i)
  (s : Finset (Site W (n+1))) (z : ℂ)

include hn hm

theorem aligned_S (k : Fin (n+1)) :
    (alignedProfile μ s z).S k = alignedRowMass a μ (k,a) := by
  rw [alignedRowMass_eq_supportedMass a μ (fun i ↦ (hm i).le),
    sum_if_adjacent_eq_neighbors hn,Fin.sum_univ_three]
  simp [cycleNeighbor,Profile.S,alignedProfile,finRotate_symm_apply,add_assoc]

theorem aligned_left (k : Fin (n+1)) :
    (alignedProfile μ s z).p k = alignedRowShare a μ (k,a) (k-1) := by
  rw [Profile.p,aligned_S hn a hm]
  simp [alignedProfile,alignedRowShare,adjacent_iff_add_one]

theorem aligned_right (k : Fin (n+1)) :
    (alignedProfile μ s z).s k = alignedRowShare a μ (k,a) (k+1) := by
  rw [Profile.s,aligned_S hn a hm]
  simp [alignedProfile,alignedRowShare,adjacent_iff_add_one]

theorem aligned_beta (k : Fin (n+1)) :
    (alignedProfile μ s z).b k = alignedSpectralWeight a μ s k := by
  rw [Profile.b,Profile.t,beta_rows,aligned_a,Profile.x,aligned_S hn a hm,
    alignedSpectralWeight,alignedAmplitudeMultiplier,alignedRowShare_self]
  simp only [alignedProfile]
  ring

theorem aligned_outward (k i : Fin (n+1)) :
    let f := alignedProfile μ s z
    outwardBondShare k (alignedRowShare a μ (k,a)) i =
      f.p k * delta (k-1) i + f.s k * delta k i := by
  have hne : k-1 ≠ k := by
    intro h
    exact finRotate_ne_self hn k (by
      simpa [finRotate_apply] using ((sub_eq_self.mp h) ▸ (add_zero k) : k+1=k))
  dsimp only
  rw [aligned_left hn a hm,aligned_right hn a hm]
  simp only [outwardBondShare,finRotate_apply,finRotate_symm_apply,delta]
  split_ifs <;> first | (exfalso; grind) | ring

theorem aligned_signed (k i : Fin (n+1)) :
    let f := alignedProfile μ s z
    outwardBondSign k i * (outwardBondShare k (alignedRowShare a μ (k,a)) i : ℂ) =
      Complex.ofReal (-f.p k * delta (k-1) i + f.s k * delta k i) := by
  have hne : k-1 ≠ k := by
    intro h
    have he := sub_eq_self.mp h
    exact finRotate_ne_self hn k (by rw [finRotate_apply,he,add_zero])
  dsimp only
  rw [aligned_outward hn a hm s z]
  simp only [outwardBondSign,finRotate_symm_apply,delta]
  split_ifs <;> first | (exfalso; grind) | (push_cast; ring)

theorem aligned_bond (k : Fin (n+1)) :
    let f := alignedProfile μ s z
    f.complexEdge k = (f.S k : ℂ) • normalizedAlignedBondMoment a μ s z k := by
  intro f
  rw [normalizedAlignedBondMoment_eq_bondLocalMoment hn]
  ext i j
  have hdi : (if i=j then (outwardBondShare k (alignedRowShare a μ (k,a)) i : ℂ) else 0) =
      Complex.ofReal (f.p k * delta (k-1) i * delta (k-1) j + f.s k * delta k i * delta k j) := by
    rw [aligned_outward hn a hm s z]
    change (if i=j then Complex.ofReal (f.p k * delta (k-1) i + f.s k * delta k i) else 0) = _
    unfold delta
    split_ifs <;> first | (exfalso; grind) | (push_cast; ring)
  simp only [Profile.complexEdge,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,bondLocalMoment,
    Matrix.add_apply,Matrix.diagonal_apply,Matrix.vecMulVec_apply,Pi.star_apply,Complex.star_def,
    Complex.real_smul,hdi,aligned_signed hn a hm s z,Complex.conj_ofReal]
  rw [entry_delta (by omega : 1 < n+1),Profile.blocks,← aligned_beta hn a hm s z]
  simp only [f,edgeBlock]
  change _ = _
  have hq : (alignedProfile μ s z).q = ‖z‖^2 := rfl
  rw [hq]
  push_cast
  ring

end NHBandPoisson.RevisedRing
