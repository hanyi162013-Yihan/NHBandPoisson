module

public import NHBandPoisson.RevisedRingRestricted
public import NHBandPoisson.RevisedRingProfile

/-! Local row forms before imposing the cyclic sum constraint.
The marked and spectral forms have a common two-edge part. -/

@[expose] public noncomputable section

open Matrix Finset
open NHBandPoisson.RevisedOpen
open scoped Fin.NatCast Fin.CommRing

namespace NHBandPoisson.RevisedRing

variable {n : ℕ} [NeZero n]

def delta (k i : Fin n) : ℝ := if i=k then 1 else 0

theorem entry_delta (hn : 1 < n) (B : Block) (k i j : Fin n) :
    entry B k i j = B.a * delta (k-1) i * delta (k-1) j +
      B.b * (delta (k-1) i * delta k j + delta k i * delta (k-1) j) +
      B.c * delta k i * delta k j := by
  have hne : k-1 ≠ k := by
    intro he
    have hz := (sub_eq_self.mp he)
    have := congrArg Fin.val hz
    rw [Fin.val_one', Nat.mod_eq_of_lt hn, Fin.val_zero] at this
    omega
  unfold entry delta
  split_ifs <;> first | (exfalso; grind) | ring

def edgeAxis (k : Fin n) : Fin (n+1) → ℝ := Fin.cons 0 (delta k)
def spectralAxis (n : ℕ) : Fin (n+1) → ℝ := Fin.cons 1 (fun _ ↦ 0)

namespace Profile

variable {W : ℕ}

def localMixed (f : Profile W n) (k i : Fin n) : ℝ :=
  f.μ (k+1) * f.b k * delta k i - f.μ (k-1) * f.b k * delta (k-1) i

def ambient (f : Profile W n) (d z : ℝ) (k : Fin n) : Square ℝ (n+1) :=
  border (Matrix.of fun i j ↦ f.S k * entry (f.blocks k) k i j) (f.S k * d)
    (fun i ↦ -z * f.localMixed k i) (fun i ↦ -z * f.localMixed k i)

def spectralForms (f : Profile W n) (k : Fin n) : Square ℝ n :=
  restrictEdges (f.ambient (f.b k) (Real.sqrt f.q) k)

def markForms (f : Profile W n) (k : Fin n) : Square ℝ n :=
  restrictEdges (f.ambient 1 0 k)

variable {f : Profile W n} (hn : 1 < n) (hm : ∀ i, 0 < f.μ i) (hq : 0 ≤ f.q)
include hn hm hq

theorem ambient_eq (x : ℝ) (k : Fin n) :
    f.ambient (f.b k * x^2) (Real.sqrt f.q * x) k =
      f.S k • spectralBlock (f.p k) (f.s k) (f.b k) (Real.sqrt f.q) x
        (edgeAxis (k-1)) (edgeAxis k) (spectralAxis n) := by
  have hs : 0 < f.S k := add_pos (add_pos (hm _) (hm _)) (hm _)
  have h (i : Fin n) : f.localMixed k i =
      f.S k * f.b k * (- f.p k * delta (k-1) i + f.s k * delta k i) := by
    rw [localMixed,p,s]
    field_simp
    ring
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [ambient,border,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,spectralBlock,
      spectralAxis,edgeAxis,Fin.cons_zero,Fin.cons_succ,Real.sq_sqrt hq,entry_delta hn,
      blocks,h] <;> ring

theorem ambient_positive (x : ℝ) (k : Fin n) :
    (f.ambient (f.b k * x^2) (Real.sqrt f.q * x) k).PosSemidef := by
  have hS : 0 < f.S k := add_pos (add_pos (hm _) (hm _)) (hm _)
  rw [ambient_eq hn hm hq]
  refine Matrix.PosSemidef.smul
    (spectralBlock_positive _ _ _ _ _ (div_nonneg (hm _).le hS.le)
      (div_nonneg (hm _).le hS.le) ?_ ?_) hS.le
  · rw [← add_div,div_le_iff₀ hS,one_mul,S]
    linarith [hm k]
  · rw [b,beta,t]
    exact div_nonneg (mul_nonneg (by norm_num) (div_nonneg (hm k).le hS.le)) (by positivity)

theorem spectralForms_positive (k : Fin n) : (f.spectralForms k).PosSemidef := by
  apply restrictEdges_positive
  simpa using ambient_positive hn hm hq 1 k

theorem markForms_positive (k : Fin n) : (f.markForms k).PosSemidef := by
  have hS : 0 < f.S k := add_pos (add_pos (hm _) (hm _)) (hm _)
  have h₀ : (f.ambient 0 0 k).PosSemidef := by simpa using ambient_positive hn hm hq 0 k
  have he : f.ambient 1 0 k =
      f.ambient 0 0 k + f.S k • vecMulVec (spectralAxis n) (spectralAxis n) := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [spectralAxis,ambient,border,vecMulVec_apply]
  apply restrictEdges_positive
  rw [he]
  exact h₀.add ((show (vecMulVec (spectralAxis n) (spectralAxis n)).PosSemidef by
    simpa using posSemidef_vecMulVec_self_star (spectralAxis n)).smul hS.le)

end Profile
end NHBandPoisson.RevisedRing
