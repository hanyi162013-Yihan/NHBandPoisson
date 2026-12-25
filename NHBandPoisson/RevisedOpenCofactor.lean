module

public import NHBandPoisson.RevisedOpenSigns

/-! The cofactor estimate in C.5, before applying the positive functional
of (C.5). The order is coefficientwise even when different block weights
involve the same indeterminates. -/

@[expose] public noncomputable section

open Matrix MvPolynomial
open NHBandPoisson.ColumnPoly

namespace NHBandPoisson.ColumnPoly

variable {I : Type*}

def absCoeff (p : MvPolynomial I ℝ) : MvPolynomial I ℝ :=
  ∑ m ∈ p.support, MvPolynomial.monomial m |p.coeff m|

@[simp] theorem coeff_absCoeff (p : MvPolynomial I ℝ) (m : I →₀ ℕ) :
    (absCoeff p).coeff m = |p.coeff m| := by
  classical
  simp only [absCoeff, coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single m]
  · simp
  · intro b _ h
    simp [h]
  · intro hm
    simp [MvPolynomial.notMem_support_iff.mp hm]

theorem absCoeff_nonneg (p : MvPolynomial I ℝ) : Nonneg (absCoeff p) :=
  fun m ↦ by rw [coeff_absCoeff]; exact abs_nonneg _

theorem Le.real_mul {a b : ℝ} {p : MvPolynomial I ℝ} (hab : a ≤ b) (hp : Nonneg p) :
    Le (C a * p) (C b * p) := by
  intro m
  rw [coeff_C_mul, coeff_C_mul]
  exact mul_le_mul_of_nonneg_right hab (hp m)

end NHBandPoisson.ColumnPoly

namespace NHBandPoisson.RevisedOpen

variable {n : ℕ} {I : Type*} {w : Fin (n+1) → MvPolynomial I ℝ}
  {B : Fin (n+1) → Block} {A : Finset (Fin (n+1))} {ρ : ℝ}

theorem edgeWeight_support (A : Finset (Fin (n+1))) (w : Fin (n+1) → MvPolynomial I ℝ)
    {d : Fin (n+2) → ℝ} (hd : ∀ k ∈ A, d k.castSucc = 1 ∧ d k.succ = 1) (i : Fin n)
    (hi : edgeWeight A w i ≠ 0) : d (center i) = 1 := by
  by_cases h : i.succ ∈ A
  · exact (hd _ h).1
  by_cases h' : i.castSucc ∈ A
  · exact (hd _ h').2
  · exact (hi (by simp [edgeWeight,cut,h,h'])).elim

theorem abs_adj_row (hw : ∀ i, Nonneg (w i)) (hA : Interval A)
    (hp : ∀ i, (B i).positive) (hρ : 0 < ρ)
    (hdom : ∀ i ∈ A, (B i).dominant ρ) :
    let K := edgeMatrix w B
    let ζ := edgeWeight A w
    Nonneg K.det ∧ ∀ i, ζ i ≠ 0 →
      Le (C ρ * ∑ j, ζ j * absCoeff (K.adjugate i j)) K.det := by
  obtain ⟨d,hd,ha,hrow⟩ := fullMatrix_barrier hw hA hp hρ hdom
  obtain ⟨hdet,hadj⟩ := edge_sign w B
  have hm : HasBarrier (edgeMatrix w (Block.zForm ∘ B)) (d ∘ center) :=
    hd.principal center_inj
  refine ⟨hdet.symm ▸ hm.det_nonneg, ?_⟩
  intro i hi
  have he (j) : absCoeff ((edgeMatrix w B).adjugate i j) =
      (edgeMatrix w (Block.zForm ∘ B)).adjugate i j := by
    apply MvPolynomial.ext
    intro m
    rw [coeff_absCoeff, hadj, abs_of_nonneg (hm.adj_nonneg i j m)]
  have hr := hd.principal_adj_bound center_inj hrow i
  simp only [fullWeight_center, edgeWeight_support A w ha i hi, map_one, mul_one] at hr
  rw [hdet, Finset.mul_sum]
  refine Eq.mp (congrArg (fun p ↦ Le p (edgeMatrix w (Block.zForm ∘ B)).det) ?_) hr
  apply Finset.sum_congr rfl
  intro j _
  rw [he, edgeMatrix_eq]
  ring

/-- The positive polynomial on the right of (C.8). -/
def cofactorSum {E : Type*} [Fintype E] [DecidableEq E]
    (K : Matrix E E (MvPolynomial I ℝ)) (ζ : E → MvPolynomial I ℝ) (ε : E → ℝ) :=
  ∑ i, ∑ j, C (ε i * ε j) * (ζ i * ζ j * absCoeff (K.adjugate i j))

theorem weighted_adj {E : Type*} [Fintype E] [DecidableEq E]
    {K : Matrix E E (MvPolynomial I ℝ)} {ζ : E → MvPolynomial I ℝ}
    (hζ : ∀ i, Nonneg (ζ i)) (hρ : 0 < ρ)
    (hrow : ∀ i, ζ i ≠ 0 → Le (C ρ * ∑ j, ζ j * absCoeff (K.adjugate i j)) K.det)
    {ε : E → ℝ} (hε : ∀ i, 0 ≤ ε i ∧ ε i ≤ 2) :
    Le (cofactorSum K ζ ε) (∑ i, C (2 * ε i / ρ) * (ζ i * K.det)) := by
  apply Le.sum
  intro i _
  by_cases hi : ζ i = 0
  · simp only [hi, zero_mul, mul_zero, Finset.sum_const_zero]
    exact Le.refl _
  have hc : 0 ≤ 2 * ε i / ρ := div_nonneg (mul_nonneg zero_le_two (hε i).1) hρ.le
  refine Le.trans ?_ (((hrow i hi).mul_left (hζ i)).mul_left (Nonneg.const hc))
  simp only [Finset.mul_sum]
  apply Le.sum
  intro j _
  refine (Le.real_mul (show ε i * ε j ≤ 2 * ε i by
    rw [mul_comm (ε i)]
    exact mul_le_mul_of_nonneg_right (hε j).2 (hε i).1)
      (((hζ i).mul (hζ j)).mul (absCoeff_nonneg _))).trans ?_
  rw [show C (2 * ε i / ρ) * (ζ i * (C ρ * (ζ j * absCoeff (K.adjugate i j)))) =
      (C (2 * ε i / ρ) * C ρ) * (ζ i * ζ j * absCoeff (K.adjugate i j)) by ring,
    ← map_mul, div_mul_cancel₀ _ hρ.ne']
  exact Le.refl _

/-- The path bound from (C.8) to a single sum of marked terms. -/
theorem cofactor_bound (hw : ∀ i, Nonneg (w i)) (hA : Interval A)
    (hp : ∀ i, (B i).positive) (hρ : 0 < ρ)
    (hdom : ∀ i ∈ A, (B i).dominant ρ)
    {ε : Fin n → ℝ} (hε : ∀ i, 0 ≤ ε i ∧ ε i ≤ 2) :
    let K := edgeMatrix w B
    let ζ := edgeWeight A w
    Le (cofactorSum K ζ ε) (∑ i, C (2 * ε i / ρ) * (ζ i * K.det)) :=
  weighted_adj (edgeWeight_nonneg A hw) hρ (abs_adj_row hw hA hp hρ hdom).2 hε

end NHBandPoisson.RevisedOpen
