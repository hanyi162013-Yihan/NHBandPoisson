module

public import NHBandPoisson.CrossoverSourcePositiveLocalAverage
public import NHBandPoisson.CrossoverScalarUnpinnedCovarianceLimit
public import NHBandPoisson.GinibreDeterminantTraceBound
public import NHBandPoisson.GinibrePositiveFrameLocalExpansion

/-! The diagonal quadratic average controls the total absolute energy
of the actual positive source inputs and their centered lag products. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology

namespace NHBandPoisson

local notation "X[" k "]" => HermitianMatrixCoordinates k
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

private theorem norm_smul_inv_natCast {k L : ℕ} (A : M[k]) :
    ‖(L : ℝ)⁻¹ • A‖ = ‖A‖ / (L : ℝ) := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), div_eq_mul_inv, mul_comm]

set_option maxHeartbeats 7900000 in
theorem exists_crossoverSourcePositive_tightEnergy
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀) (hq₀' : q₀ < 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (k : ℕ) (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤) (r s : Fin 2) :
    let μ (n : ℕ) := (crossoverNormalizedQuadraticReadoutLaw k (l n) (q n) (W n) (hFin n) :
      Measure (Fin (l n) → X[k+1]))
    let Y (n : ℕ) := (crossoverSourcePositiveStandardized (W n) : (Fin (l n) → X[k+1]) → _)
    ∃ C ≥ (0 : ℝ), Tendsto (fun n ↦ (μ n).real {x |
      C < (∑ i, ‖(l n + 1 : ℝ)⁻¹ • crossoverSourcePositiveLocalProduct (q n) r s (Y n x) i‖)})
      atTop (𝓝 0) := by
  intro μ Y
  let L (n : ℕ) := l n+1
  let w (n : ℕ) := crossoverScalarARWeight (q n) (L n)
  let v (n : ℕ) := crossoverScalarFilterVariance (L n) (w n)
  let v' (n : ℕ) := crossoverScalarFilterAdjacentCovariance (L n) (w n)
  let c (n : ℕ) (a b : Fin 2) := if a=b then v n else v' n
  let d := (k+1 : ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hq₀b : q₀ ≤ 1-δ := le_of_tendsto hQL (.of_forall hBulk)
  have hLim := tendsto_crossoverScalarAR_unpinned_covariance hδ hδ' hq₀ hq₀b q hQL
    (.of_forall fun n ↦ ⟨hq n,hBulk n⟩) l hL
  let B := max |crossoverScalarInfiniteVariance q₀|
    |crossoverScalarARParameter q₀*crossoverScalarInfiniteVariance q₀| + 1
  have hB : 0 ≤ B := by unfold B; exact add_nonneg ((abs_nonneg _).trans (le_max_left _ _)) zero_le_one
  have hBnd : ∀ᶠ n in atTop, |v n| ≤ B ∧ |v' n| ≤ B := by
    exact (hLim.1.abs.eventually_le_const (lt_of_le_of_lt (le_max_left _ _) (lt_add_of_pos_right _ zero_lt_one))).and
      (hLim.2.abs.eventually_le_const (lt_of_le_of_lt (le_max_right _ _) (lt_add_of_pos_right _ zero_lt_one)))
  let H (n : ℕ) (x : Fin (l n) → X[k+1]) :=
    ∑ i, crossoverSourcePositiveLocalProduct (q n) 0 0 (Y n x) i
  let C := d*(1+B*d)+B*d
  refine ⟨C,by unfold C; positivity,?_⟩
  have hLimH := tendsto_measureReal_crossoverSourcePositiveLocalAverage_gt q hq₀ hq₀' hδ hδ' hq hBulk
    hQL l hL W hW hτ hRatio k hFin (fun _ ↦ Finset.univ) 0 0 (show (0:ℝ)<1 by norm_num)
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hLimH
  filter_upwards [hBnd] with n hn
  let e := (finRotate (L n)).symm
  have hLn : 0 < (L n : ℝ) := by unfold L; positivity
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  by_contra hHx
  have hH : ‖H n x‖ / (L n : ℝ) ≤ 1 := by
    apply le_of_not_gt
    intro hh
    exact hHx (by simpa only [Set.mem_ofPred_eq,H,L,Nat.cast_add,Nat.cast_one] using hh)
  have hYH (i : Fin (L n)) : (Y n x i).IsHermitian := isHermitian_hermitianMatrixOfCoordinates _
  let m := (v n : ℂ) * (k+1 : ℕ)
  have hMat : (∑ i, Y n x i * Y n x i) = H n x + (L n : ℂ) • (m • (1 : M[k+1])) := by
    have hSite (i : Fin (L n)) : crossoverSourcePositiveLocalProduct (q n) 0 0 (Y n x) i =
        Y n x i * Y n x i - m • (1 : M[k+1]) := by
      simp only [crossoverSourcePositiveLocalProduct,crossoverAdjacentCovarianceMatrix,
        Fin.val_zero,pow_zero,Equiv.Perm.one_apply,ite_true,m,v,w,L]
    unfold H
    simp_rw [hSite]
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ,sub_add_cancel]
  have hT : (∑ i, ‖Y n x i‖^2) ≤ ((∑ i, Y n x i * Y n x i).trace).re := by
    simp only [Matrix.trace_sum,Complex.re_sum]
    exact Finset.sum_le_sum fun i _ ↦ (sq_norm_ginibreL2Operator_le_frobenius _).trans_eq
      (by rw [ginibreComplexFrobeniusSq_eq_trace_re,(hYH i).eq])
  have hNorm : ‖m‖ ≤ B*d := by
    rw [norm_mul,Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast,Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_right hn.1 hd.le
  have hEnergy : (∑ i, ‖Y n x i‖^2) / (L n : ℝ) ≤ d*(1+B*d) := by
    have hBase : ((∑ i, Y n x i * Y n x i).trace).re ≤
        d * (‖H n x‖ + (L n : ℝ)*(B*d)) := by
      refine (le_abs_self _).trans ((norm_trace_le_card_mul_l2_opNorm _).trans ?_)
      apply mul_le_mul_of_nonneg_left _ hd.le
      rw [hMat]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      simp only [norm_smul,Complex.norm_natCast,norm_one,mul_one]
      exact mul_le_mul_of_nonneg_left hNorm hLn.le
    refine (div_le_div_of_nonneg_right (hT.trans hBase) hLn.le).trans ?_
    rw [mul_div_assoc,add_div,mul_div_cancel_left₀ _ hLn.ne']
    exact mul_le_mul_of_nonneg_left (add_le_add hH le_rfl) hd.le
  let h (i : Fin (L n)) := crossoverSourcePositiveLocalProduct (q n) r s (Y n x) i
  have hP (i : Fin (L n)) : ‖h i‖ ≤ (‖Y n x ((e^r.val) i)‖^2 + ‖Y n x ((e^s.val) i)‖^2)/2+B*d := by
    unfold h crossoverSourcePositiveLocalProduct
    refine (norm_sub_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_) ?_)
    · nlinarith only [sq_nonneg (‖Y n x ((e^r.val) i)‖ - ‖Y n x ((e^s.val) i)‖)]
    · have hc : |c n r s| ≤ B := by by_cases h : r=s <;> simp only [c,h,ite_true,ite_false,hn.1,hn.2]
      simp only [norm_smul,norm_mul,Complex.norm_real,Complex.norm_natCast,Real.norm_eq_abs,norm_one,mul_one]
      simpa only [c,d,L,v,v',w,Nat.cast_add,Nat.cast_one,crossoverAdjacentCovarianceMatrix] using
        mul_le_mul_of_nonneg_right hc hd.le
  have hBound : (∑ i, ‖(l n + 1 : ℝ)⁻¹ • h i‖) ≤ C := by
    simp only [← Nat.cast_succ, norm_smul_inv_natCast, ← Finset.sum_div]
    change (∑ i, ‖h i‖)/(L n : ℝ) ≤ C
    calc
      _ ≤ (∑ i, ((‖Y n x ((e^r.val) i)‖^2 + ‖Y n x ((e^s.val) i)‖^2)/2+B*d))/(L n : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ hP i) hLn.le
      _ = (∑ i, ‖Y n x i‖^2)/(L n : ℝ) + B*d := by
        simp only [Finset.sum_add_distrib,← Finset.sum_div,Equiv.sum_comp (e^r.val) (fun i ↦ ‖Y n x i‖^2),
          Equiv.sum_comp (e^s.val) (fun i ↦ ‖Y n x i‖^2),Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        rw [add_div, mul_div_cancel_left₀ _ hLn.ne']
        ring
      _ ≤ C := add_le_add hEnergy le_rfl
  exact (not_lt_of_ge hBound) hx

end NHBandPoisson
