module

public import NHBandPoisson.RevisedRingRegular

/-! Apply the diagonal and cofactor comparisons at fixed masses and
forced counts. The same table functional is used in both insertions. -/

@[expose] public noncomputable section

open Matrix MvPolynomial Finset
open NHBandPoisson.ColumnPoly NHBandPoisson.RevisedOpen
open scoped Fin.NatCast Fin.CommRing

namespace NHBandPoisson.RevisedRing

structure Profile (W n : ℕ) where
  μ : Fin n → ℝ
  l : Fin n → ℕ
  q : ℝ
  χ : Table (Fin n) → ℝ
  u : Fin n → ℝ

def mixedCost (δ κ : ℝ) :=
  10*κ^2 * (2*diagonalCap δ*signPrice (1/16) (diagonalCap δ)) / (1/16)^2

def localCost (n : ℕ) (δ T κ η : ℝ) :=
  8*(T*η)/δ^2 + mixedCost δ κ * η^2 * (1+Real.exp (32*T/δ)*η*n)

namespace Profile

variable {W n : ℕ} [NeZero n]

def S (f : Profile W n) (i : Fin n) := f.μ (i-1) + f.μ i + f.μ (i+1)
def p (f : Profile W n) (i : Fin n) := f.μ (i-1) / f.S i
def s (f : Profile W n) (i : Fin n) := f.μ (i+1) / f.S i
def x (f : Profile W n) (i : Fin n) := f.μ i / f.S i
def a (f : Profile W n) (i : Fin n) := W - f.l i
def t (f : Profile W n) (i : Fin n) := (f.a i : ℝ) / W
def b (f : Profile W n) (i : Fin n) := beta (f.x i) (f.t i)
def m (f : Profile W n) := W * (1-f.q) / 3
def blocks (f : Profile W n) (i : Fin n) := edgeBlock (f.p i) (f.s i) (f.q * f.b i)
def matrix (f : Profile W n) := ringMatrix (weightedVar f.S) f.blocks
def smooth (f : Profile W n) := functional Adjacent f.a (fun i ↦ f.a i-1) f.χ
def enlarged (f : Profile W n) :=
  tableFunctional Adjacent f.a (fun i ↦ f.a i-1) f.m (fun i ↦ f.u i+1)
def mark (f : Profile W n) := f.smooth (constrainedDet f.matrix * ∑ i, weightedVar f.S i)
def markPlus (f : Profile W n) := f.enlarged (constrainedDet f.matrix * ∑ i, weightedVar f.S i)
def diagonal (f : Profile W n) := ∑ i, C (f.b i) * weightedVar f.S i
def intensity (f : Profile W n) :=
  f.smooth (spectral f.matrix f.diagonal (C f.q) (mixedEntry f.μ f.b))

structure Typical (f : Profile W n) (δ T η : ℝ) : Prop where
  masses : ∀ i, 0 < f.μ i
  radius : 0 ≤ f.q
  bulk : δ ≤ 1 - f.q
  width : ∀ i, f.u i ≤ T*η*W
  cutoff : ∀ B, 0 ≤ f.χ B ∧ f.χ B ≤ sharp Adjacent f.m (fun i ↦ f.u i+1) B
  flat : ∀ i, |f.p i - 1/3| ≤ T*η ∧ |f.s i - 1/3| ≤ T*η ∧
    |f.x i - 1/3| ≤ T*η ∧ |f.t i - (1-f.q)| ≤ T*η

def Switches (f : Profile W n) (κ η : ℝ) :=
  SwitchBounds Adjacent ends (signedWeight f.μ f.b) (markWeight f.S)
    f.χ (sharp Adjacent f.m f.u) κ (fun _ ↦ η)

variable {δ T η κ : ℝ} {f : Profile W n} (hf : f.Typical δ T η)
include hf

theorem Typical.S_pos (i : Fin n) : 0 < f.S i :=
  add_pos (add_pos (hf.masses _) (hf.masses _)) (hf.masses _)

theorem Typical.margins (hδ : 0 < δ) (hs : T*η ≤ δ/48) (i : Fin n) :
    Margins (f.blocks i) (1/16) (diagonalCap δ) :=
  regular_margins hδ hf.radius hf.bulk hs (hf.flat i).1 (hf.flat i).2.1
    (hf.flat i).2.2.1 (hf.flat i).2.2.2

theorem Typical.ratio (hW : 0 < W) (hδ : 0 < δ) (hη : 0 < η) (hT : 1 ≤ T)
    (hsize : 1 ≤ W*η) (hs : T*η ≤ δ/48) (i : Fin n) :
    f.u i < f.m ∧ f.S i*(f.m+f.u i+1) ≤ (1+(32*T/δ)*η)*f.S (i+1)*(f.m-f.u i) := by
  have he : f.x i * f.S i = f.p (i+1) * f.S (i+1) := by
    rw [x, p, add_sub_cancel_right, div_mul_cancel₀ _ (hf.S_pos i).ne',
      div_mul_cancel₀ _ (hf.S_pos _).ne']
  exact endpoint_ratio hδ hf.radius hf.bulk (by positivity) hη hT hsize hs (hf.width i)
    (hf.S_pos _).le (hf.S_pos _).le (mass_ratio (hf.S_pos _).le
      (by linarith [hf.radius,hf.bulk]) (hf.flat _).2.2.1 (hf.flat _).1 he)

theorem Typical.H_pos (hn : 1 < n) (hδ : 0 < δ) (hs : T*η ≤ δ/48) :
    Nonneg (constrainedDet f.matrix) :=
  ring_H_nonneg hn (by norm_num) (diagonalCap_pos hδ) (fun i ↦ (hf.S_pos i).le)
    (hf.margins hδ hs)

theorem Typical.diagonal_bound (hn : 1 < n) (hδ : 0 < δ) (hs : T*η ≤ δ/48) :
    |f.smooth (f.diagonal * constrainedDet f.matrix) - f.mark / (1-f.q)| ≤
      8*(T*η)/δ^2 * f.mark := by
  let σ := fun i ↦ f.smooth (weightedVar f.S i * constrainedDet f.matrix)
  have hσ (i : Fin n) : 0 ≤ σ i :=
    functional_nonneg (fun B ↦ (hf.cutoff B).1) ((weightedVar_pos
      (fun j ↦ (hf.S_pos j).le) i).mul (hf.H_pos hn hδ hs))
  have hb (i : Fin n) (_ : i ∈ (univ : Finset (Fin n))) :
      |f.b i - (1-f.q)⁻¹| ≤ 8*(T*η)/δ^2 :=
    (beta_estimates hδ hf.radius hf.bulk hs (hf.flat i).2.2.1 (hf.flat i).2.2.2).2.2
  have h : |(∑ i, f.b i * σ i) - (∑ i, σ i)/(1-f.q)| ≤ 8*(T*η)/δ^2 * ∑ i, σ i := by
    rw [div_eq_mul_inv, mul_comm _ (1-f.q)⁻¹, mul_sum, ← sum_sub_distrib, mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i hi
    rw [← sub_mul,abs_mul,abs_of_nonneg (hσ i)]
    exact mul_le_mul_of_nonneg_right (hb i hi) (hσ i)
  have he : f.mark = ∑ i, σ i := by rw [mark, mul_comm, sum_mul, map_sum]
  rw [he,diagonal,sum_mul,map_sum]
  simp only [mul_assoc,functional_C_mul]
  exact h

theorem Typical.mark_bounds (hn : 1 < n) (hδ : 0 < δ) (hs : T*η ≤ δ/48) :
    0 ≤ f.mark ∧ f.mark ≤ f.markPlus := by
  have hp := (hf.H_pos hn hδ hs).mul (ColumnPoly.Nonneg.sum (t := univ)
    fun i _ ↦ weightedVar_pos (fun j ↦ (hf.S_pos j).le) i)
  refine ⟨functional_nonneg (fun B ↦ (hf.cutoff B).1) hp,?_⟩
  unfold mark markPlus smooth enlarged
  rw [← functional_sharp]
  generalize hP : constrainedDet f.matrix * (∑ i, weightedVar f.S i) = P at *
  rw [P.as_sum,map_sum,map_sum]
  refine sum_le_sum fun d _ ↦ ?_
  rw [on_monomial,on_monomial]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun B _ ↦ mul_le_mul_of_nonneg_left (hf.cutoff B).2 (tableWeight_pos B).le) (hp d)

/-- The regular part of (C.6)–(C.10), before integrating over the profile. -/
theorem Typical.estimate (hn : 1 < n) (hW : 0 < W)
    (hδ : 0 < δ) (hη : 0 < η) (hT : 1 ≤ T) (hsize : 1 ≤ W*η) (hWn : W ≤ n)
    (hs : T*η ≤ δ/48) (h : f.Switches κ η) :
    |f.intensity - f.mark / (1-f.q)| ≤ localCost n δ T κ η * f.markPlus := by
  have hT' := zero_lt_one.trans_le hT
  have hsize' : η⁻¹ ≤ (n : ℝ) := by
    rw [← one_div, div_le_iff₀ hη]
    exact hsize.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hWn) hη.le)
  have hr := hf.ratio hW hδ hη hT hsize hs
  have hmix : |f.smooth (mixed f.matrix (mixedEntry f.μ f.b))| ≤
      mixedCost δ κ * η^2 * (1+Real.exp (32*T/δ)*η*n) * f.markPlus :=
    mixed_bound _ _ hn (by norm_num) (diagonalCap_pos hδ)
      (fun i ↦ (hf.S_pos i).le) (hf.margins hδ hs) hη (by positivity) hsize'
      (fun i ↦ (hr i).1) (fun i ↦ (hr i).2) h
  have hd := (hf.diagonal_bound hn hδ hs).trans
    (mul_le_mul_of_nonneg_left (hf.mark_bounds hn hδ hs).2 (by positivity))
  rw [intensity, spectral_eq, map_sub, functional_C_mul, sub_right_comm,localCost,add_mul]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg hf.radius]
  exact add_le_add hd ((mul_le_of_le_one_left (abs_nonneg _) (show f.q ≤ 1 by
    linarith [hf.bulk])).trans hmix)

end Profile

end NHBandPoisson.RevisedRing
