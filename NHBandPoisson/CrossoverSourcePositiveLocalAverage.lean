module

public import NHBandPoisson.CrossoverSourcePositiveCoupledAverages
public import NHBandPoisson.CrossoverSourcePositiveGaussianCoordinates
public import NHBandPoisson.CrossoverQuadraticReadoutProbabilityTransfer
public import NHBandPoisson.GinibreBorderPerturbationNorms

/-! Centered local products of the actual standardized positive
increments vanish in probability on every deterministic subset. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

local notation "X[" k "]" => HermitianMatrixCoordinates k
local notation "Y[" k "," n "]" => (Fin (n+1) → Matrix (Fin k) (Fin k) ℂ)
local notation "U[" k "," n "]" => ((Fin n → X[k]) × (Fin (n+1) → X[k]))
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

def crossoverSourcePositiveStandardized (W : ℝ) {k n : ℕ}
    (x : Fin n → X[k]) (i : Fin (n+1)) : M[k] :=
  hermitianMatrixOfCoordinates (Real.sqrt W • ginibreFrameCloseCoordinates x i)

theorem measurable_crossoverSourcePositiveStandardized (W : ℝ) (k n : ℕ) :
    Measurable (crossoverSourcePositiveStandardized W : (Fin n → X[k]) → Y[k,n]) :=
  measurable_pi_iff.mpr fun i ↦ (continuous_hermitianMatrixOfCoordinates _).measurable.comp
    ((continuous_const_smul _).measurable.comp ((measurable_pi_apply i).comp
      measurable_ginibreFrameCloseCoordinates))

def crossoverSourcePositiveLocalProduct {k n : ℕ} (q : ℝ) (r s : Fin 2)
    (y : Y[k,n]) (i : Fin (n+1)) : M[k] :=
  let e := (finRotate (n+1)).symm
  let w := crossoverScalarARWeight q (n+1)
  let v := crossoverAdjacentCovarianceMatrix (crossoverScalarFilterVariance (n+1) w)
    (crossoverScalarFilterAdjacentCovariance (n+1) w)
  y ((e ^ r.val) i) * y ((e ^ s.val) i) - ((v r s : ℂ) * (k : ℂ)) • (1 : M[k])

theorem continuous_crossoverSourcePositiveLocalProduct {k n : ℕ} (q : ℝ) (r s : Fin 2)
    (i : Fin (n+1)) : Continuous (fun y : Y[k,n] ↦ crossoverSourcePositiveLocalProduct q r s y i) := by
  unfold crossoverSourcePositiveLocalProduct
  exact (continuous_apply _).matrix_mul (continuous_apply _) |>.sub continuous_const

section Entrywise

open scoped Matrix.Norms.Elementwise

private def sourcePositiveEntryNorm {k : ℕ} (A : M[k]) : ℝ := ‖A‖

private theorem continuous_sourcePositiveEntryNorm (k : ℕ) :
    Continuous (sourcePositiveEntryNorm : M[k] → ℝ) := continuous_norm

private theorem sourcePositiveEntryNorm_nonneg {k : ℕ} (A : M[k]) :
    0 ≤ sourcePositiveEntryNorm A := norm_nonneg A

private theorem norm_entry_le_sourcePositiveEntryNorm {k : ℕ} (A : M[k]) (i j : Fin k) :
    ‖A i j‖ ≤ sourcePositiveEntryNorm A := Matrix.norm_entry_le_entrywise_sup_norm A

end Entrywise

open scoped Matrix.Norms.L2Operator

private theorem norm_le_rank_mul_sourcePositiveEntryNorm {k : ℕ} (A : M[k]) :
    ‖A‖ ≤ (k : ℝ) * sourcePositiveEntryNorm A := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (sourcePositiveEntryNorm_nonneg A))).mp
  refine (sq_norm_ginibreL2Operator_le_frobenius A).trans ?_
  unfold ginibreComplexFrobeniusSq
  calc
    _ ≤ ∑ _j : Fin k, ∑ _i : Fin k, (sourcePositiveEntryNorm A)^2 :=
      Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (norm_entry_le_sourcePositiveEntryNorm A i j) 2
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

set_option maxHeartbeats 9300000 in
theorem tendsto_measureReal_crossoverSourcePositiveLocalAverage_gt
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀) (hq₀' : q₀ < 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (k : ℕ) (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤)
    (S : ∀ n, Finset (Fin (l n + 1))) (r s : Fin 2) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (crossoverNormalizedQuadraticReadoutLaw k (l n) (q n) (W n) (hFin n) :
      Measure (Fin (l n) → X[k+1])).real {x |
        ε < ‖∑ i ∈ S n, crossoverSourcePositiveLocalProduct (q n) r s
          (crossoverSourcePositiveStandardized (W n) x) i‖ / (l n + 1 : ℝ)}) atTop (𝓝 0) := by
  let L (n : ℕ) := l n + 1
  let μ (n : ℕ) := crossoverHierarchicalFrameCoupling (l n) (q n) (W n) (k+1)
  let hK (n : ℕ) := (ginibreCyclicComplexRowCovariance_bounds (hq n) hδ (hBulk n) (hW n) (l n)).1
  let ν (n : ℕ) := ginibreFrameHierarchicalLaw (l n) (q n) (W n) (hK n) (k+1)
  let : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦
    isProbabilityMeasure_crossoverHierarchicalFrameCoupling _ _ _ (hK n) _
  let X (n : ℕ) (z : U[k+1,l n]) := crossoverSourcePositiveStandardized (W n) z.1
  let Y (n : ℕ) (z : U[k+1,l n]) (i : Fin (L n)) := hermitianMatrixOfCoordinates (Real.sqrt (W n) • z.2 i)
  let P (n : ℕ) (y : Y[k+1,l n]) := ∑ i ∈ S n, crossoverSourcePositiveLocalProduct (q n) r s y i
  let R (n : ℕ) (y : Y[k+1,l n]) := ‖P n y‖ / (L n : ℝ)
  let Rₑ (n : ℕ) (y : Y[k+1,l n]) := sourcePositiveEntryNorm (P n y) / (L n : ℝ)
  have hR (n : ℕ) : Measurable (R n) :=
    ((continuous_finsetSum _ fun i _ ↦ continuous_crossoverSourcePositiveLocalProduct (q n) r s i).norm.div_const _).measurable
  let E (n : ℕ) : Set (Fin (l n) → X[k+1]) := {x | ε < R n (crossoverSourcePositiveStandardized (W n) x)}
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_lt measurable_const
    ((hR n).comp (measurable_crossoverSourcePositiveStandardized _ _ _))
  have hY (n : ℕ) : Measurable (Y n) := measurable_pi_iff.mpr fun i ↦
    (continuous_hermitianMatrixOfCoordinates _).measurable.comp
      ((continuous_const_smul _).measurable.comp ((measurable_pi_apply i).comp measurable_snd))
  have hFree : Tendsto (fun n ↦ (μ n).real {z | ε/2 < R n (Y n z)}) atTop (𝓝 0) := by
    let m := (k+1 : ℝ)
    have hm : 0 < m := by unfold m; positivity
    have h := tendsto_measureReal_crossoverSource_gaussianQuadraticArc_norm_gt
      (k := k+1) hδ hδ' q hq hBulk l hL S r s (ε/2/m) (div_pos (half_pos hε) hm)
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ h
    filter_upwards [hL.eventually_ge_atTop 1] with n hn
    let A : Set Y[k+1,l n] := {y | ε/2/m < Rₑ n y}
    have hA : MeasurableSet A := by
      have hP : Continuous (P n) := continuous_finsetSum _ fun i _ ↦
        continuous_crossoverSourcePositiveLocalProduct (q n) r s i
      exact measurableSet_lt measurable_const (((continuous_sourcePositiveEntryNorm _).comp hP).div_const _).measurable
    let G := crossoverSourceFilteredHermitian (k := k+1) (L := L n) (Finset.range (L n))
      (crossoverScalarARWeight (q n) (L n))
    let ρ := Measure.pi (fun _ : Fin (L n) × (Fin (k+1) × Fin (k+1)) ↦ gaussianReal 0 1)
    have hG : Measurable G := measurable_pi_iff.mpr fun i ↦
      (continuous_crossoverSourceFilteredHermitian _ _ i).measurable
    have heq : (μ n).real (Y n ⁻¹' A) = ρ.real (G ⁻¹' A) := by
      rw [measureReal_def, measureReal_def, ← Measure.map_apply hG hA, ← Measure.map_apply (hY n) hA]
      have hm : (μ n).map (Y n) = ρ.map G := map_crossoverSource_standardizedUnrestrictedFrame_eq_FrobeniusFilter
        (k := k) (hq n) hδ hδ' (hBulk n) (hW n) (show 2 ≤ l n + 1 by omega)
      rw [hm]
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans heq.le
    intro z hz
    change ε/2/m < Rₑ n (Y n z)
    apply (div_lt_iff₀ hm).mpr
    have hComp : R n (Y n z) ≤ Rₑ n (Y n z)*m := by
      unfold R Rₑ
      rw [div_mul_eq_mul_div, mul_comm (sourcePositiveEntryNorm _)]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      simpa only [m,Nat.cast_add,Nat.cast_one] using norm_le_rank_mul_sourcePositiveEntryNorm (P n (Y n z))
    exact (show ε/2 < R n (Y n z) from hz).trans_le hComp
  let d (n : ℕ) (z : U[k+1,l n]) := ‖P n (X n z) - P n (Y n z)‖ / (L n : ℝ)
  have hd₀ (n : ℕ) (z : U[k+1,l n]) : 0 ≤ d n z := by unfold d; positivity
  obtain ⟨C,hC,hCouple⟩ := exists_integral_crossoverSourcePositiveCoupledAverages_le (k+1) hδ hδ'
  have hD : ∀ᶠ n in atTop, Integrable (d n) (μ n) ∧
      (∫ z, d n z ∂μ n) ≤ C * (Real.sqrt (L n : ℝ))⁻¹ := by
    filter_upwards [hL.eventually_ge_atTop 1] with n hn
    let e := (finRotate (L n)).symm
    have h := hCouple hn (hq n) (hBulk n) (hW n) (S n) (e ^ r.val) (e ^ s.val)
    have hDiff (z : U[k+1,l n]) : P n (X n z) - P n (Y n z) =
        ∑ i ∈ S n, (X n z ((e ^ r.val) i) * X n z ((e ^ s.val) i) -
          Y n z ((e ^ r.val) i) * Y n z ((e ^ s.val) i)) := by
      unfold P crossoverSourcePositiveLocalProduct
      rw [← Finset.sum_sub_distrib]
      simp only [sub_sub_sub_cancel_right, e, L]
    refine ⟨by simpa only [d,hDiff,X,Y,crossoverSourcePositiveStandardized,μ,L] using h.1.div_const (L n : ℝ), ?_⟩
    rw [show (∫ z, d n z ∂μ n) = (∫ z, ‖P n (X n z)-P n (Y n z)‖ ∂μ n)/(L n : ℝ)
      by simp only [d,integral_div], show (L n : ℝ) = (l n + 1 : ℝ) by simp only [L,Nat.cast_add,Nat.cast_one]]
    simp only [hDiff]
    have hUpper := div_le_div_of_nonneg_right h.2 (show (0:ℝ) ≤ l n+1 by positivity)
    simpa only [X,Y,crossoverSourcePositiveStandardized,μ, L,Nat.cast_add,Nat.cast_one,mul_div_assoc, Real.sqrt_div_self]
      using hUpper
  have hCoupling : Tendsto (fun n ↦ (μ n).real {z | ε/2 < d n z}) atTop (𝓝 0) := by
    have hLc : Tendsto (fun n ↦ (L n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n ↦ by unfold L; omega) hL)
    have hUpper : Tendsto (fun n ↦ C * (Real.sqrt (L n : ℝ))⁻¹ / (ε/2)) atTop (𝓝 0) := by
      have h := ((tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hLc)).const_mul C).div_const (ε/2)
      simpa only [Function.comp_apply,mul_zero,zero_div] using h
    refine squeeze_zero' (.of_forall fun n ↦ measureReal_nonneg) ?_ hUpper
    filter_upwards [hD] with n hn
    apply (le_div_iff₀ (half_pos hε)).mpr
    rw [mul_comm]
    have hSub : {z | ε/2 < d n z} ⊆ {z | ε/2 ≤ d n z} := fun z hz ↦ (show ε/2 < d n z from hz).le
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hSub (measure_ne_top _ _)) (half_pos hε).le).trans
      ((mul_meas_ge_le_integral_of_nonneg (.of_forall (hd₀ n)) hn.1 (ε/2)).trans hn.2)
  have hClosed : Tendsto (fun n ↦ (μ n).real {z | ε < R n (X n z)}) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ ?_) (by
      simpa only [zero_add] using hCoupling.add hFree)
    refine (measureReal_mono ?_).trans (measureReal_union_le
      (μ := μ n) {z | ε/2 < d n z} {z | ε/2 < R n (Y n z)})
    intro z hz
    by_contra hn
    have hn₁ : d n z ≤ ε/2 := le_of_not_gt fun h ↦ hn (Or.inl h)
    have hn₂ : R n (Y n z) ≤ ε/2 := le_of_not_gt fun h ↦ hn (Or.inr h)
    have hTriangle : R n (X n z) ≤ d n z + R n (Y n z) := by
      unfold R d
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have ht := norm_add_le (P n (X n z)-P n (Y n z)) (P n (Y n z))
      simpa only [sub_add_cancel] using ht
    change ε < R n (X n z) at hz
    linarith only [hTriangle,hz,hn₁,hn₂]
  have hHier : Tendsto (fun n ↦ (ν n).real (E n)) atTop (𝓝 0) := by
    refine hClosed.congr fun n ↦ ?_
    change (μ n (Prod.fst ⁻¹' E n)).toReal = _
    rw [← Measure.map_apply measurable_fst (hE n), map_fst_crossoverHierarchicalFrameCoupling _ _ _ (hK n) _]
    rfl
  have hHier' : Tendsto (fun n ↦ ν n (E n)) atTop (𝓝 0) := by
    have h : Tendsto (fun n ↦ ENNReal.ofReal ((ν n).real (E n))) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hHier
    exact h.congr fun _ ↦ ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hNorm := tendsto_crossoverNormalizedQuadraticReadoutLaw_event_zero q hq₀ hq₀' hδ hδ' hq hBulk
    hQL l hL W hW hτ hRatio k hFin E hE hHier'
  simpa only [ENNReal.toReal_zero, Function.comp_def, measureReal_def, E, R, P, L, Nat.cast_add, Nat.cast_one] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hNorm

end NHBandPoisson
