module

public import NHBandPoisson.CrossoverCriticalFilterLagEnvelope
public import NHBandPoisson.CrossoverCyclicLagMeanTransfer
public import NHBandPoisson.CrossoverCompactCyclicFrobeniusFilter
public import NHBandPoisson.GinibreRingInverseSummability

/-! The critical AR filter sends white-noise empirical lags to the
stationary colored covariance, uniformly in mean over cyclic lags. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology Fin.IntCast Fin.NatCast Fin.CommRing

namespace NHBandPoisson

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

def crossoverCompactCriticalLagReadout {L : ℕ} (d : Fin L) (X : Fin L → ℝ) : ℝ :=
  ∑ j, crossoverScalarFilterLagCovariance L (crossoverScalarARWeight 0 L) (d-j).val * X j

theorem sum_abs_crossoverScalarCriticalAR_lag_covariance {L : ℕ} [NeZero L] (d : Fin L) :
    (∑ j : Fin L, |crossoverScalarFilterLagCovariance L (crossoverScalarARWeight 0 L) (d-j).val|)≤1800 := by
  let f (j : Fin L) := |crossoverScalarFilterLagCovariance L (crossoverScalarARWeight 0 L) j.val|
  let e := (Equiv.neg (Fin L)).trans (Equiv.addLeft d)
  have he (j : Fin L) : e j=d-j := by
    change d+(-j)=d-j
    rw [sub_eq_add_neg]
  change (∑ j, f (d-j))≤_
  simp_rw [← he]
  rw [Equiv.sum_comp e f]
  calc
    _ ≤ ∑ j : Fin L, 180*(4/5:ℝ)^(cyclicBlockDistance j 0) :=
      Finset.sum_le_sum fun j _ ↦ abs_crossoverScalarCriticalAR_lag_geometric j
    _ ≤ _ := by
      simp only [cyclicBlockDistance_comm _ (0:Fin L), ← Finset.mul_sum]
      have h := sum_pow_cyclicBlockDistance_le (0:Fin L) (by norm_num : 0≤(4/5:ℝ)) (by norm_num : (4/5:ℝ)<1)
      exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤180)).trans_eq (by norm_num)

theorem eventually_integrable_crossoverCompactCriticalLagReadout
    (μ : ∀ n, Measure (Ω n)) (l : ℕ → ℕ)
    (X : ∀ n, Fin (l n+1) → Ω n → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hMom : ∀ᶠ n in atTop, ∀ i, Integrable (X n i) (μ n) ∧ (∫ x, ‖X n i x‖ ∂μ n)≤B) :
    ∀ᶠ n in atTop, ∀ d, Integrable (fun x ↦ crossoverCompactCriticalLagReadout d (fun j ↦ X n j x)) (μ n) ∧
      (∫ x, ‖crossoverCompactCriticalLagReadout d (fun j ↦ X n j x)‖ ∂μ n)≤1800*B := by
  filter_upwards [hMom] with n hn d
  let c (j : Fin (l n+1)) := crossoverScalarFilterLagCovariance (l n+1)
    (crossoverScalarARWeight 0 (l n+1)) (d-j).val
  let Q (x : Ω n) := ∑ j, c j*X n j x
  have hI : Integrable Q (μ n) := integrable_finsetSum _ fun j _ ↦ (hn j).1.const_mul (c j)
  change Integrable Q (μ n) ∧ (∫ x, ‖Q x‖ ∂μ n)≤1800*B
  refine ⟨hI,?_⟩
  have hSum : Integrable (fun x ↦ ∑ j, ‖c j‖*‖X n j x‖) (μ n) :=
    integrable_finsetSum _ fun j _ ↦ (hn j).1.norm.const_mul _
  refine (integral_mono hI.norm hSum (fun x ↦ ?_)).trans ?_
  · simpa only [Q,norm_mul] using norm_sum_le Finset.univ (fun j ↦ c j*X n j x)
  · rw [integral_finsetSum _ (fun j _ ↦ (hn j).1.norm.const_mul _)]
    simp only [integral_const_mul]
    calc
      _ ≤ ∑ j, ‖c j‖*B := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hn j).2 (norm_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        apply mul_le_mul_of_nonneg_right _ hB
        simpa only [c,Real.norm_eq_abs] using sum_abs_crossoverScalarCriticalAR_lag_covariance d

set_option maxHeartbeats 3800000 in
theorem tendsto_integral_abs_crossoverCompactCriticalLagReadout
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (X : ∀ n, Fin (l n+1) → Ω n → ℝ) {A B : ℝ} (hB : 0 ≤ B)
    (hMom : ∀ᶠ n in atTop, ∀ i, Integrable (X n i) (μ n) ∧ (∫ x, ‖X n i x‖ ∂μ n)≤B)
    (hX : ∀ j : ℤ, Tendsto (fun n ↦ ∫ x, |X n (Int.cast j) x-(if j=0 then A else 0)| ∂μ n) atTop (𝓝 0))
    (d : ℤ) :
    Tendsto (fun n ↦ ∫ x, |crossoverCompactCriticalLagReadout (Int.cast d) (fun j ↦ X n j x)-
      A*((Real.sqrt 3-2)^d.natAbs*(3*Real.sqrt 3/2))| ∂μ n) atTop (𝓝 0) := by
  let c (n : ℕ) (j : Fin (l n+1)) : ℂ := crossoverScalarFilterLagCovariance (l n+1)
    (crossoverScalarARWeight 0 (l n+1)) ((Int.cast d:Fin (l n+1))-j).val
  let c₀ (j : ℤ) : ℂ := (((Real.sqrt 3-2)^(d-j).natAbs*(3*Real.sqrt 3/2):ℝ):ℂ)
  let x₀ (j : ℤ) : ℂ := if j=0 then (A:ℂ) else 0
  let X' (n : ℕ) (j : Fin (l n+1)) (x : Ω n) : ℂ := X n j x
  have hI : ∀ᶠ n in atTop, ∀ j, Integrable (X' n j) (μ n) := by
    filter_upwards [hMom] with n hn j
    exact Complex.ofRealCLM.integrable_comp (hn j).1
  have hMom' : ∀ᶠ n in atTop, ∀ j, (∫ x, ‖X' n j x‖ ∂μ n)≤B+|A| := by
    filter_upwards [hMom] with n hn j
    exact (by simpa only [X',Complex.norm_real] using (hn j).2 : (∫ x, ‖X' n j x‖ ∂μ n)≤B).trans
      (le_add_of_nonneg_right (abs_nonneg _))
  have hAbs (j : ℤ) : ‖x₀ j‖≤B+|A| := by
    unfold x₀
    split_ifs
    · simp [Complex.norm_real, Real.norm_eq_abs, hB]
    · simp only [norm_zero]
      positivity
  have hc (j : ℤ) : Tendsto (fun n ↦ c n (Int.cast j)) atTop (𝓝 (c₀ j)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_crossoverScalarCriticalAR_lag_shift l hl d j)
  have hX' (j : ℤ) : Tendsto (fun n ↦ ∫ x, ‖X' n (Int.cast j) x-x₀ j‖ ∂μ n) atTop (𝓝 0) := by
    have hx₀ : x₀ j = ((if j=0 then A else 0:ℝ):ℂ) := by
      by_cases hj : j=0 <;> simp [x₀,hj]
    simpa only [X',hx₀,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hX j
  have h := tendsto_integral_norm_crossoverCyclicLagSum_sub μ l hl c c₀ X' x₀ hI
    (C:=180*(4/5:ℝ)⁻¹^d.natAbs) (r:=4/5) (by positivity) (by norm_num) (by norm_num)
    (B:=B+|A|) (by positivity) (.of_forall fun n j ↦ by
      simpa only [c,Complex.norm_real,Real.norm_eq_abs] using abs_crossoverScalarCriticalAR_lag_shift_geometric d j)
    hMom' hAbs hc hX'
  have h₀ : (∑' j : ℤ, c₀ j*x₀ j)=((A*((Real.sqrt 3-2)^d.natAbs*(3*Real.sqrt 3/2)):ℝ):ℂ) := by
    simp only [x₀, mul_ite, mul_zero, tsum_ite_eq, c₀, sub_zero]
    push_cast
    ring
  rw [h₀] at h
  simpa only [c, X', ← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,crossoverCompactCriticalLagReadout] using h

end NHBandPoisson
