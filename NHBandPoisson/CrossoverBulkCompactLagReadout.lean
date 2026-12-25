module

public import NHBandPoisson.CrossoverCriticalFilterLagEnvelope
public import NHBandPoisson.CrossoverCyclicLagMeanTransfer
public import NHBandPoisson.CrossoverCompactCyclicFrobeniusFilter
public import NHBandPoisson.GinibreRingInverseSummability

/-! The bulk AR filter sends white-noise empirical lags to the
colored covariance at a moving energy, with a uniform mean bound. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology Fin.IntCast Fin.NatCast Fin.CommRing

namespace NHBandPoisson

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

def crossoverBulkCompactLagReadout {L : ℕ} (q : ℝ) (d : Fin L) (X : Fin L → ℝ) : ℝ :=
  ∑ j, crossoverScalarFilterLagCovariance L (crossoverScalarARWeight q L) (d-j).val * X j

theorem sum_abs_crossoverScalarBulkAR_lag_covariance {L : ℕ} [NeZero L]
    {q δ : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ₁ : δ≤1) (hBulk : q≤1-δ) (d : Fin L) :
    let r := 1-δ/4
    (∑ j : Fin L, |crossoverScalarFilterLagCovariance L (crossoverScalarARWeight q L) (d-j).val|)≤
      2*(6/δ)^2*((1-r)⁻¹)^2 := by
  intro r
  have hr₀ : 0≤r := by unfold r; linarith
  have hr₁ : r<1 := by unfold r; linarith
  let C := (6/δ)^2*(1-r)⁻¹
  have hC : 0≤C := by unfold C; positivity
  let f (j : Fin L) := |crossoverScalarFilterLagCovariance L (crossoverScalarARWeight q L) j.val|
  let e := (Equiv.neg (Fin L)).trans (Equiv.addLeft d)
  have he (j : Fin L) : e j=d-j := by
    change d+(-j)=d-j
    rw [sub_eq_add_neg]
  change (∑ j, f (d-j))≤_
  simp_rw [← he]
  rw [Equiv.sum_comp e f]
  calc
    _ ≤ ∑ j : Fin L, C*r^(cyclicBlockDistance j 0) :=
      Finset.sum_le_sum fun j _ ↦ abs_crossoverScalarAR_lag_geometric hq hδ hδ₁ hBulk j
    _ ≤ _ := by
      simp only [cyclicBlockDistance_comm _ (0:Fin L), ← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (sum_pow_cyclicBlockDistance_le (0:Fin L) hr₀ hr₁) hC).trans_eq
        (by unfold C; ring)

theorem eventually_integrable_crossoverBulkCompactLagReadout
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (q : ℕ→ℝ)
    (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ)
    (μ : ∀ n, Measure (Ω n)) (l : ℕ → ℕ)
    (X : ∀ n, Fin (l n+1) → Ω n → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hMom : ∀ᶠ n in atTop, ∀ i, Integrable (X n i) (μ n) ∧ (∫ x, ‖X n i x‖ ∂μ n)≤B) :
    let C := 2*(6/δ)^2*((1-(1-δ/4))⁻¹)^2
    ∀ᶠ n in atTop, ∀ d, Integrable (fun x ↦ crossoverBulkCompactLagReadout (q n) d (fun j ↦ X n j x)) (μ n) ∧
      (∫ x, ‖crossoverBulkCompactLagReadout (q n) d (fun j ↦ X n j x)‖ ∂μ n)≤C*B := by
  intro C
  filter_upwards [hMom,hBulk] with n hn hq d
  let c (j : Fin (l n+1)) := crossoverScalarFilterLagCovariance (l n+1)
    (crossoverScalarARWeight (q n) (l n+1)) (d-j).val
  let Q (x : Ω n) := ∑ j, c j*X n j x
  have hI : Integrable Q (μ n) := integrable_finsetSum _ fun j _ ↦ (hn j).1.const_mul (c j)
  change Integrable Q (μ n) ∧ (∫ x, ‖Q x‖ ∂μ n)≤C*B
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
        simpa only [c,Real.norm_eq_abs] using sum_abs_crossoverScalarBulkAR_lag_covariance hq.1 hδ hδ₁ hq.2 d

set_option maxHeartbeats 3800000 in
theorem tendsto_integral_abs_crossoverBulkCompactLagReadout
    {δ q₀ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ)
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (X : ∀ n, Fin (l n+1) → Ω n → ℝ) {A B : ℝ} (hB : 0 ≤ B)
    (hMom : ∀ᶠ n in atTop, ∀ i, Integrable (X n i) (μ n) ∧ (∫ x, ‖X n i x‖ ∂μ n)≤B)
    (hX : ∀ j : ℤ, Tendsto (fun n ↦ ∫ x, |X n (Int.cast j) x-(if j=0 then A else 0)| ∂μ n) atTop (𝓝 0))
    (d : ℤ) :
    Tendsto (fun n ↦ ∫ x, |crossoverBulkCompactLagReadout (q n) (Int.cast d) (fun j ↦ X n j x)-
      A*((crossoverScalarARParameter q₀)^d.natAbs*(crossoverScalarInfiniteVariance q₀))| ∂μ n) atTop (𝓝 0) := by
  let c (n : ℕ) (j : Fin (l n+1)) : ℂ := crossoverScalarFilterLagCovariance (l n+1)
    (crossoverScalarARWeight (q n) (l n+1)) ((Int.cast d:Fin (l n+1))-j).val
  let c₀ (j : ℤ) : ℂ := (((crossoverScalarARParameter q₀)^(d-j).natAbs*(crossoverScalarInfiniteVariance q₀):ℝ):ℂ)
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
  have hc (j : ℤ) : Tendsto (fun n ↦ c n (Int.cast j)) atTop (𝓝 (c₀ j)) := by
    apply Complex.continuous_ofReal.continuousAt.tendsto.comp
    simpa only [c,← Int.cast_sub,crossoverScalarFilterLagCovariance_intCast] using
      tendsto_crossoverScalarAR_lag_covariance hδ hδ₁ h₀ h₀' q hq hBulk l hl (d-j).natAbs
  have hX' (j : ℤ) : Tendsto (fun n ↦ ∫ x, ‖X' n (Int.cast j) x-x₀ j‖ ∂μ n) atTop (𝓝 0) := by
    have hx₀ : x₀ j = ((if j=0 then A else 0:ℝ):ℂ) := by
      by_cases hj : j=0 <;> simp [x₀,hj]
    simpa only [X',hx₀,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hX j
  let r := 1-δ/4
  have hr : 0<r := by unfold r; linarith
  have hr₁ : r<1 := by unfold r; linarith
  let C := (6/δ)^2*(1-r)⁻¹
  have hC : 0≤C := by unfold C; positivity
  have hCoeff : ∀ᶠ n in atTop,∀ j,‖c n j‖≤(C*r⁻¹^d.natAbs)*r^(cyclicBlockDistance j 0) := by
    filter_upwards [hBulk] with n hn j
    simpa only [c,Complex.norm_real,Real.norm_eq_abs] using
      abs_crossoverScalarFilterLagCovariance_shift_geometric _ hC hr hr₁
        (abs_crossoverScalarAR_lag_geometric hn.1 hδ hδ₁ hn.2) d j
  have h := tendsto_integral_norm_crossoverCyclicLagSum_sub μ l hl c c₀ X' x₀ hI
    (C:=C*r⁻¹^d.natAbs) (r:=r) (by positivity) hr.le hr₁
    (B:=B+|A|) (by positivity) hCoeff hMom' hAbs hc hX'
  have h₀ : (∑' j : ℤ, c₀ j*x₀ j)=((A*((crossoverScalarARParameter q₀)^d.natAbs*(crossoverScalarInfiniteVariance q₀)):ℝ):ℂ) := by
    simp only [x₀, mul_ite, mul_zero, tsum_ite_eq, c₀, sub_zero]
    push_cast
    ring
  rw [h₀] at h
  simpa only [c, X', ← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,crossoverBulkCompactLagReadout] using h

end NHBandPoisson
