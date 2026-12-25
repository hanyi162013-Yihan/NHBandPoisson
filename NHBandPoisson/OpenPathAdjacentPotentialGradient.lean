module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt

/-! Local pair potentials on a path yield an operator-norm derivative
bound in terms of the squared coordinate derivative bounds. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

theorem sum_adjacentPair_sq_le {n : ℕ} (a : Fin (n + 1) → ℝ) :
    (∑ i : Fin n, (a i.castSucc + a i.succ) ^ 2) ≤ 4 * ∑ i, a i ^ 2 := by
  calc
    _ ≤ ∑ i : Fin n, 2 * (a i.castSucc ^ 2 + a i.succ ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ by nlinarith only [sq_nonneg (a i.castSucc - a i.succ)]
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have h₁ := Fin.sum_univ_succ (fun i ↦ a i ^ 2)
      have h₂ := Fin.sum_univ_castSucc (fun i ↦ a i ^ 2)
      exact (by
        linarith only [h₁, h₂, sq_nonneg (a 0), sq_nonneg (a (Fin.last n))])

private theorem adjacentProductSum_le {n : ℕ} (a b : Fin (n + 1) → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    a 0 * b 0 + (∑ i : Fin n, (a i.castSucc + a i.succ) * (b i.castSucc + b i.succ)) +
      a (Fin.last n) * b (Fin.last n) ≤
      6 * Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ i, b i ^ 2) := by
  let A := Real.sqrt (∑ i, a i ^ 2)
  let B := Real.sqrt (∑ i, b i ^ 2)
  have ha' (i : Fin (n + 1)) : a i ≤ A := by
    rw [← Real.sqrt_sq (ha i)]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (a j)) (Finset.mem_univ i))
  have hb' (i : Fin (n + 1)) : b i ≤ B := by
    rw [← Real.sqrt_sq (hb i)]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (b j)) (Finset.mem_univ i))
  have hEnds (i : Fin (n + 1)) : a i * b i ≤ A * B :=
    mul_le_mul (ha' i) (hb' i) (hb i) (Real.sqrt_nonneg _)
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun i : Fin n ↦ a i.castSucc + a i.succ) (fun i ↦ b i.castSucc + b i.succ)
  have hMid : (∑ i : Fin n, (a i.castSucc + a i.succ) * (b i.castSucc + b i.succ)) ≤ (2 * A) * (2 * B) := by
    refine h.trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (by unfold A; positivity))
    · exact (Real.sqrt_le_sqrt (sum_adjacentPair_sq_le a)).trans_eq (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)])
    · exact (Real.sqrt_le_sqrt (sum_adjacentPair_sq_le b)).trans_eq (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)])
  exact (add_le_add (add_le_add (hEnds 0) hMid) (hEnds (Fin.last n))).trans_eq (by
    change _ = 6 * A * B
    ring)

def openPathAdjacentPotential {n : ℕ} (L I R : ℝ × ℝ → ℝ) (S : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  L (S (x 0), 0) + (∑ i : Fin n, I (-S (x i.castSucc), S (x i.succ))) + R (-S (x (Fin.last n)), 0)

theorem contDiff_openPathAdjacentPotential {n : ℕ} {L I R : ℝ × ℝ → ℝ} {S : ℝ → ℝ}
    (hL : ContDiff ℝ 1 L) (hI : ContDiff ℝ 1 I) (hR : ContDiff ℝ 1 R) (hS : ContDiff ℝ 1 S) :
    ContDiff ℝ 1 (openPathAdjacentPotential (n := n) L I R S) := by
  have hP (i : Fin (n + 1)) : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ S (x i)) :=
    hS.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  unfold openPathAdjacentPotential
  exact ((hL.comp ((hP 0).prodMk contDiff_const)).add
    (ContDiff.sum fun i _ ↦ hI.comp ((hP i.castSucc).neg.prodMk (hP i.succ)))).add
    (hR.comp ((hP (Fin.last n)).neg.prodMk contDiff_const))

theorem norm_fderiv_openPathAdjacentPotential_le {n : ℕ}
    {L I R : ℝ × ℝ → ℝ} {S A : ℝ → ℝ} {c : ℝ}
    (hL : ContDiff ℝ 1 L) (hI : ContDiff ℝ 1 I) (hR : ContDiff ℝ 1 R) (hS : ContDiff ℝ 1 S)
    (hc : 0 ≤ c) (hSc : ∀ u, |deriv S u| ≤ c) (hA : ∀ u, 0 ≤ A u)
    (hLb : ∀ u, ‖fderiv ℝ L (S u, 0)‖ ≤ A u)
    (hIb : ∀ u v, ‖fderiv ℝ I (-S u, S v)‖ ≤ A u + A v)
    (hRb : ∀ u, ‖fderiv ℝ R (-S u, 0)‖ ≤ A u)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖fderiv ℝ (openPathAdjacentPotential L I R S) x‖ ≤
      6 * c * Real.sqrt (∑ i, A (x i) ^ 2) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let P (i : Fin (n + 1)) : E →L[ℝ] ℝ := EuclideanSpace.proj i
  let D (i : Fin (n + 1)) : E →L[ℝ] ℝ := (deriv S (x i)) • P i
  let F (i : Fin (n + 1)) (y : E) := S (y i)
  have hF (i : Fin (n + 1)) : HasFDerivAt (F i) (D i) x :=
    ((hS.differentiable (by norm_num) (x i)).hasDerivAt.comp_hasFDerivAt x (P i).hasFDerivAt)
  let B₀ := (fderiv ℝ L (S (x 0), 0)).comp ((D 0).prod (0 : E →L[ℝ] ℝ))
  let B₁ (i : Fin n) := (fderiv ℝ I (-S (x i.castSucc), S (x i.succ))).comp
    ((-D i.castSucc).prod (D i.succ))
  let B₂ := (fderiv ℝ R (-S (x (Fin.last n)), 0)).comp ((-D (Fin.last n)).prod (0 : E →L[ℝ] ℝ))
  have he : HasFDerivAt (openPathAdjacentPotential L I R S)
      (B₀ + (∑ i, B₁ i) + B₂) x := by
    have h₀ := (hL.differentiable (by norm_num) (S (x 0), 0)).hasFDerivAt.comp x
      ((hF 0).prodMk (hasFDerivAt_const (0 : ℝ) x))
    have h₁ (i : Fin n) := (hI.differentiable (by norm_num) (-S (x i.castSucc), S (x i.succ))).hasFDerivAt.comp x
      ((hF i.castSucc).neg.prodMk (hF i.succ))
    have h₂ := (hR.differentiable (by norm_num) (-S (x (Fin.last n)), 0)).hasFDerivAt.comp x
      ((hF (Fin.last n)).neg.prodMk (hasFDerivAt_const (0 : ℝ) x))
    convert (h₀.add (HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ h₁ i)).add h₂ using 1
    funext y
    simp only [openPathAdjacentPotential, F, Function.comp_apply, Pi.add_apply, Pi.neg_apply,
      Finset.sum_apply]
  rw [he.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  let a (i : Fin (n + 1)) := A (x i)
  let b (i : Fin (n + 1)) := |y i|
  have hD (i : Fin (n + 1)) : |D i y| ≤ c * b i := by
    change |(deriv S (x i)) * y i| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hSc _) (abs_nonneg _)
  have hB₀ : ‖B₀ y‖ ≤ c * (a 0 * b 0) := by
    have h := (fderiv ℝ L (S (x 0), 0)).le_opNorm (D 0 y, 0)
    have hd : ‖(D 0 y, (0 : ℝ))‖ ≤ c * b 0 := by simpa [Prod.norm_def, Real.norm_eq_abs] using hD 0
    exact h.trans ((mul_le_mul (hLb _) hd (norm_nonneg _) (hA _)).trans_eq (by ring))
  have hB₁ (i : Fin n) : ‖B₁ i y‖ ≤ c * ((a i.castSucc + a i.succ) * (b i.castSucc + b i.succ)) := by
    have h := (fderiv ℝ I (-S (x i.castSucc), S (x i.succ))).le_opNorm (-D i.castSucc y, D i.succ y)
    have hd : ‖(-D i.castSucc y, D i.succ y)‖ ≤ c * (b i.castSucc + b i.succ) := by
      simp only [Prod.norm_def, norm_neg, Real.norm_eq_abs, mul_add]
      exact max_le ((hD i.castSucc).trans (le_add_of_nonneg_right (mul_nonneg hc (abs_nonneg _))))
        ((hD i.succ).trans (le_add_of_nonneg_left (mul_nonneg hc (abs_nonneg _))))
    exact h.trans ((mul_le_mul (hIb _ _) hd (norm_nonneg _) (add_nonneg (hA _) (hA _))).trans_eq (by ring))
  have hB₂ : ‖B₂ y‖ ≤ c * (a (Fin.last n) * b (Fin.last n)) := by
    have h := (fderiv ℝ R (-S (x (Fin.last n)), 0)).le_opNorm (-D (Fin.last n) y, 0)
    have hd : ‖(-D (Fin.last n) y, (0 : ℝ))‖ ≤ c * b (Fin.last n) := by
      simpa [Prod.norm_def, Real.norm_eq_abs] using hD (Fin.last n)
    exact h.trans ((mul_le_mul (hRb _) hd (norm_nonneg _) (hA _)).trans_eq (by ring))
  have hC := adjacentProductSum_le a b (fun i ↦ hA _) (fun i ↦ abs_nonneg _)
  rw [show Real.sqrt (∑ i, b i ^ 2) = ‖y‖ by
    simp only [b, sq_abs, ← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg y)]] at hC
  simp only [add_apply, sum_apply]
  calc
    _ ≤ ‖B₀ y‖ + (∑ i, ‖B₁ i y‖) + ‖B₂ y‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))) le_rfl)
    _ ≤ c * (a 0 * b 0 + (∑ i : Fin n, (a i.castSucc + a i.succ) * (b i.castSucc + b i.succ)) +
        a (Fin.last n) * b (Fin.last n)) := by
      rw [mul_add, mul_add, Finset.mul_sum]
      exact add_le_add (add_le_add hB₀ (Finset.sum_le_sum fun i _ ↦ hB₁ i)) hB₂
    _ ≤ _ := (mul_le_mul_of_nonneg_left hC hc).trans_eq (by ring)

end NHBandPoisson
