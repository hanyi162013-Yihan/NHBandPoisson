module

public import NHBandPoisson.RingFlatScoreBounds

/-! Diagonal dominance controls the inverse flat score in the sum
of absolute values. Its coordinate test directions have uniformly
bounded one- and two-norms. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

theorem mul_sum_abs_le_sum_abs_flatScoreLinear {q δ : ℝ}
    (hq : 0 ≤ q) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ)
    {ℓ : ℕ} (v : Fin ℓ → ℝ) :
    (2*δ/9)*(∑ i, |v i|) ≤ ∑ i, |flatScoreLinear q ℓ v i| := by
  let e := finRotate ℓ
  let b := (2*q-1)/9
  let d := (4-2*q)/9
  have hd : 0 ≤ d := by unfold d; linarith
  have hPoint (i : Fin ℓ) : d*|v i| ≤ |flatScoreLinear q ℓ v i| +
      |b| * |v (e.symm i)|+|b| * |v (e i)| := by
    have hEq : d*v i = flatScoreLinear q ℓ v i+b*v (e.symm i)+b*v (e i) := by
      rw [flatScoreLinear_apply]
      unfold b d e
      ring
    rw [← abs_of_nonneg hd,← abs_mul,hEq]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul]
      have h := abs_add_le (flatScoreLinear q ℓ v i) (b*v (e.symm i))
      rw [abs_mul] at h
      exact add_le_add h le_rfl)
  have hSum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ hPoint i)
  simp_rw [Finset.sum_add_distrib,← Finset.mul_sum,
    Equiv.sum_comp e.symm (fun i ↦ |v i|),Equiv.sum_comp e (fun i ↦ |v i|)] at hSum
  have hDom : 2*δ/9 ≤ d-2*|b| := flatScoreLinear_diagonalDominance hq hδ hδ' hBulk
  have hS : 0 ≤ ∑ i, |v i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg (v i)
  have h := mul_le_mul_of_nonneg_right hDom hS
  linarith only [h,hSum]

theorem exists_flatScoreDirection_for_coordinate {q δ : ℝ}
    (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ)
    {ℓ : ℕ} (j : Fin ℓ) :
    ∃ v : RingIncrements ℓ,
      (∀ y : RingIncrements ℓ, (∑ i, v.val i*flatScoreLinear q ℓ y.val i) = y.val j) ∧
      (∑ i, |v.val i|) ≤ 9/δ ∧ (∑ i, v.val i^2) ≤ (9/δ)^2 := by
  obtain ⟨v,hv⟩ := flatScoreOnRing_surjective hq hδ hδ' hBulk ℓ (centeredCoordinateDirection j)
  have hCoord (i : Fin ℓ) : flatScoreLinear q ℓ v.val i = (centeredCoordinateDirection j).val i :=
    congrArg (fun w : RingIncrements ℓ ↦ w.val i) hv
  have h1 := mul_sum_abs_le_sum_abs_flatScoreLinear hq hδ.le hδ' hBulk v.val
  simp only [hCoord] at h1
  have hAbs : (∑ i, |v.val i|) ≤ 9/δ := by
    have hp := h1.trans (centeredCoordinateDirection_sum_abs_le j)
    apply (le_div_iff₀ hδ).mpr
    nlinarith only [hp]
  refine ⟨v,?_,hAbs,?_⟩
  · intro y
    rw [flatScoreLinear_symmetric]
    simp_rw [hCoord]
    change (∑ i, y.val i*((if i=j then 1 else 0)-(ℓ:ℝ)⁻¹)) = _
    simp only [mul_sub,mul_ite,mul_one,mul_zero,Finset.sum_sub_distrib,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,← Finset.sum_mul]
    change y.val j-(∑ i, y.val i)*(ℓ:ℝ)⁻¹ = _
    rw [y.property,zero_mul,sub_zero]
  · have hA : 0 ≤ 9/δ := by positivity
    have hPoint (i : Fin ℓ) : |v.val i| ≤ 9/δ :=
      (Finset.single_le_sum (fun k _ ↦ abs_nonneg (v.val k)) (Finset.mem_univ i)).trans hAbs
    calc
      _ = ∑ i, |v.val i|^2 := by simp only [sq_abs]
      _ ≤ ∑ i, (9/δ)*|v.val i| := Finset.sum_le_sum fun i _ ↦ by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hPoint i) (abs_nonneg _)
      _ = (9/δ)*(∑ i, |v.val i|) := by rw [Finset.mul_sum]
      _ ≤ (9/δ)^2 := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left hAbs hA

end NHBandPoisson
