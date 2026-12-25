module

public import NHBandPoisson.CrossoverScalarPairLagLimits
public import NHBandPoisson.CrossoverCyclicLagTannery
public import NHBandPoisson.GinibreRingInverseSummability

/-! Each geometrically weighted cyclic sum of Gaussian pair averages
converges in mean absolute value to its integer-lag covariance sum. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology Fin.IntCast Fin.NatCast Fin.CommRing ProbabilityTheory

namespace NHBandPoisson

variable {L : ℕ} [NeZero L]
local notation "J" => Fin L
local notation "μ" => Measure.pi (fun _ : J ↦ gaussianReal 0 1)

theorem integrable_crossoverScalarPairLagAverage_sub (w : ℕ → ℝ) (W : ℝ)
    (d : J) (s t : Bool) :
    Integrable (fun x ↦ crossoverScalarPairLagAverage w W d s t x-
      crossoverScalarPairLagAverageMean w W d s t) (Measure.prod μ μ) := by
  let f x := crossoverScalarPairLagAverage w W d s t x-crossoverScalarPairLagAverageMean w W d s t
  have hf : Measurable f := by
    unfold f crossoverScalarPairLagAverage crossoverFilteredInnovation
    cases s <;> cases t <;> simp only [ite_true,ite_false,Bool.false_eq_true] <;> fun_prop
  have hI := (integral_sq_crossoverScalarPairLagAverage_sub_le w W d s t).1
  exact ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hI).integrable (by norm_num)

def crossoverWeightedPairLagSum {n : ℕ} [NeZero n] (w : ℕ → ℝ) (W : ℝ) (c : Fin n → ℂ)
    (k : ℤ) (s t : Bool) (x : (Fin n → ℝ)×(Fin n → ℝ)) : ℂ :=
  ∑ j, c j*(crossoverScalarPairLagAverage w W (j+Int.cast k) s t x:ℂ)

theorem integrable_crossoverWeightedPairLagSum (w : ℕ → ℝ) (W : ℝ) (c : J → ℂ)
    (k : ℤ) (s t : Bool) :
    Integrable (crossoverWeightedPairLagSum w W c k s t) (Measure.prod μ μ) := by
  refine integrable_finsetSum _ fun j _ ↦ ?_
  let d : J := j+Int.cast k
  have h := (integrable_crossoverScalarPairLagAverage_sub w W d s t).add
    (integrable_const (crossoverScalarPairLagAverageMean w W d s t))
  have hI : Integrable (crossoverScalarPairLagAverage w W d s t) (Measure.prod μ μ) :=
    h.congr (ae_of_all _ fun x ↦ sub_add_cancel _ _)
  exact (Complex.ofRealCLM.integrable_comp hI).const_mul (c j)

theorem integral_norm_crossoverWeightedPairLagSum_sub_le (w : ℕ → ℝ) (W : ℝ) (c : J → ℂ)
    (k : ℤ) (s t : Bool) :
    let M := ∑ j : J, c j*(crossoverScalarPairLagAverageMean w W (j+Int.cast k) s t:ℂ)
    (∫ x, ‖crossoverWeightedPairLagSum w W c k s t x-M‖ ∂(Measure.prod μ μ))≤
      (∑ j, ‖c j‖)*Real.sqrt (((L:ℝ)/W^2)*max 1 (crossoverCyclicMonomialVarianceBound 2)*
        (∑ j ∈ Finset.range L, |w j|)^4) := by
  intro M
  let f (j : J) x := crossoverScalarPairLagAverage w W (j+Int.cast k) s t x-
    crossoverScalarPairLagAverageMean w W (j+Int.cast k) s t
  have hI (j : J) : Integrable (f j) (Measure.prod μ μ) :=
    integrable_crossoverScalarPairLagAverage_sub w W _ s t
  have hDom (x) : ‖crossoverWeightedPairLagSum w W c k s t x-M‖≤∑ j, ‖c j‖ * |f j x| := by
    unfold crossoverWeightedPairLagSum M
    rw [← Finset.sum_sub_distrib]
    simp only [← mul_sub,← Complex.ofReal_sub]
    refine (norm_sum_le _ _).trans_eq ?_
    apply Finset.sum_congr rfl
    intro j _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hLeft := ((integrable_crossoverWeightedPairLagSum w W c k s t).sub (integrable_const M)).norm
  have hRight : Integrable (fun x ↦ ∑ j, ‖c j‖ * |f j x|) (Measure.prod μ μ) :=
    integrable_finsetSum _ fun j _ ↦ (hI j).abs.const_mul _
  refine (integral_mono hLeft hRight hDom).trans ?_
  rw [integral_finsetSum _ (fun j _ ↦ (hI j).abs.const_mul _),Finset.sum_mul]
  simp only [integral_const_mul]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
    (integral_abs_crossoverScalarPairLagAverage_sub_le w W _ s t) (norm_nonneg _)

theorem tendsto_integral_norm_crossoverWeightedPairLagSum_sub
    {δ q₀ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q W : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop, 0≤q n ∧ q n≤1-δ)
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ))
    (c : (n : ℕ) → Fin (l n+1) → ℂ) (c₀ : ℤ → ℂ)
    {C r : ℝ} (hC : 0≤C) (hr₀ : 0≤r) (hr₁ : r<1)
    (hBound : ∀ᶠ n in atTop, ∀ j, ‖c n j‖≤C*r^(cyclicBlockDistance j 0))
    (hLim : ∀ j : ℤ, Tendsto (fun n ↦ c n (Int.cast j)) atTop (𝓝 (c₀ j)))
    (k : ℤ) (s t : Bool) :
    let L (n : ℕ) := l n+1
    let w (n : ℕ) := crossoverPinnedScalarFilter (L n) (crossoverScalarARWeight (q n) (L n))
    let ν (n : ℕ) := Measure.pi (fun _ : Fin (L n) ↦ gaussianReal 0 1)
    let M₀ := ∑' j : ℤ, c₀ j*(crossoverScalarPairLagAverageLimit q₀ τ (j+k) s t:ℂ)
    Tendsto (fun n ↦ ∫ x, ‖crossoverWeightedPairLagSum (w n) (W n) (c n) k s t x-M₀‖
      ∂(Measure.prod (ν n) (ν n))) atTop (𝓝 0) := by
  intro L w ν M₀
  let M (n : ℕ) := ∑ j : Fin (L n), c n j*
    (crossoverScalarPairLagAverageMean (w n) (W n) (j+Int.cast k) s t:ℂ)
  let P := 24/δ^2
  let A := |τ|+1
  let K := max 1 (crossoverCyclicMonomialVarianceBound 2)
  let B := C*(2*(1-r)⁻¹)
  have hP : 0≤P := by unfold P; positivity
  have hA : 0≤A := by unfold A; positivity
  have hB : 0≤B := by unfold B; positivity
  have hw : ∀ᶠ n in atTop, (∑ j ∈ Finset.range (L n), |w n j|)≤P := by
    filter_upwards [hBulk] with n hB
    let w₀ := crossoverScalarARWeight (q n) (L n)
    have hW₀ : (∑ j ∈ Finset.range (L n), |w₀ j|)≤12/δ^2 := by
      simpa only [Nat.Ico_zero_eq_range,pow_zero,mul_one] using
        sum_abs_crossoverScalarARWeight_tail_le hB.1 hδ hδ₁ hB.2 (Nat.succ_pos _) (Nat.zero_le (L n))
    exact (sum_abs_crossoverPinnedScalarFilter_le (Nat.succ_pos _) w₀).trans
      ((mul_le_mul_of_nonneg_left hW₀ (by norm_num)).trans_eq (by unfold P; ring))
  have hAsp : ∀ᶠ n in atTop, |(L n:ℝ)/W n|≤A := by
    have h := hAspect.abs.eventually_lt_const (show |τ|<A by unfold A; linarith)
    exact h.mono fun _ hn ↦ hn.le
  have hM : Tendsto M atTop (𝓝 M₀) := by
    unfold M M₀
    apply tendsto_crossoverCyclicLagSum l hl _ _ (C:=C*(A*P^2)) (by positivity) hr₀ hr₁
    · filter_upwards [hBound,hAsp,hw] with n hn ha hp j
      have h := abs_crossoverScalarPairLagAverageMean_le (w n) (W n) (j+Int.cast k) s t
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      refine (mul_le_mul (hn j) (h.trans (mul_le_mul ha
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hp 2)
        (sq_nonneg _) hA)) (abs_nonneg _) (by positivity)).trans_eq ?_
      ring
    · intro j
      have h := tendsto_crossoverScalarPairLagAverageMean hδ hδ₁ h₀ h₀' q W hq hBulk l hl hAspect (j+k) s t
      have hc : Tendsto (fun n ↦ (crossoverScalarPairLagAverageMean (w n) (W n)
          (Int.cast (j+k):Fin (L n)) s t:ℂ)) atTop
          (𝓝 (crossoverScalarPairLagAverageLimit q₀ τ (j+k) s t:ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp h
      refine ((hLim j).mul hc).congr fun n ↦ ?_
      change c n (Int.cast j)*(crossoverScalarPairLagAverageMean (w n) (W n) (Int.cast (j+k)) s t:ℂ)=
        c n (Int.cast j)*(crossoverScalarPairLagAverageMean (w n) (W n) (Int.cast j+Int.cast k) s t:ℂ)
      rw [Int.cast_add]
  have hR := hAspect.mul (tendsto_inv_atTop_zero.comp hW)
  have hRate : Tendsto (fun n ↦ (L n:ℝ)/W n^2) atTop (𝓝 0) := by
    rw [mul_zero] at hR
    refine hR.congr fun n ↦ ?_
    change ((L n:ℝ)/W n)*(W n)⁻¹=(L n:ℝ)/W n^2
    ring
  have hUpper := ((((hRate.mul_const K).mul_const (P^4)).sqrt).const_mul B).add
    ((hM.sub_const M₀).norm)
  simp only [zero_mul,Real.sqrt_zero,mul_zero,sub_self,norm_zero,zero_add] at hUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper ?_ ?_
  · exact Eventually.of_forall fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _)
  · filter_upwards [hw,hBound] with n hn hCn
    have hCsum : (∑ j, ‖c n j‖)≤B := by
      unfold B
      calc
        _ ≤ ∑ j, C*r^(cyclicBlockDistance j 0) := Finset.sum_le_sum fun j _ ↦ hCn j
        _ ≤ _ := by
          simp only [cyclicBlockDistance_comm _ (0:Fin (L n)),← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_pow_cyclicBlockDistance_le (0:Fin (L n)) hr₀ hr₁) hC
    let Z := crossoverWeightedPairLagSum (w n) (W n) (c n) k s t
    let μn := Measure.prod (ν n) (ν n)
    have hZI : Integrable Z μn := integrable_crossoverWeightedPairLagSum (w n) (W n) (c n) k s t
    have hZ (x) : ‖Z x-M₀‖≤‖Z x-M n‖+‖M n-M₀‖ := by
      rw [← show (Z x-M n)+(M n-M₀)=Z x-M₀ by abel]
      exact norm_add_le _ _
    refine (integral_mono (hZI.sub (integrable_const M₀)).norm
      ((hZI.sub (integrable_const (M n))).norm.add (integrable_const _)) hZ).trans ?_
    change (∫ x, ‖Z x-M n‖+‖M n-M₀‖ ∂μn)≤_
    have hd : Integrable (fun x ↦ ‖Z x-M n‖) μn := (hZI.sub (integrable_const (M n))).norm
    have hc : Integrable (fun _ ↦ ‖M n-M₀‖) μn := integrable_const _
    rw [integral_add hd hc,integral_const,probReal_univ,one_smul]
    have h := integral_norm_crossoverWeightedPairLagSum_sub_le (w n) (W n) (c n) k s t
    refine add_le_add (h.trans ?_) le_rfl
    gcongr

end NHBandPoisson
