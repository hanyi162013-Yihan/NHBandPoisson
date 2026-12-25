module

public import NHBandPoisson.CrossoverWindowVariation
public import NHBandPoisson.ProbabilityVariationCauchy

/-! Uniform factorial tails turn fixed-order density convergence into
total variation convergence of configurations on the whole window. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

private theorem two_pow_mul_choose_le_five_pow (n m : ℕ) :
    (2:ℝ)^m*(n.choose m:ℝ)≤(2:ℝ)⁻¹^m*5^n := by
  by_cases h : m≤n
  · have hTerm : (4:ℝ)^m*(n.choose m:ℝ)≤5^n := by
      rw [show (5:ℝ)=4+1 by norm_num,add_pow]
      simpa only [one_pow,mul_one] using Finset.single_le_sum
        (f:=fun j ↦ (4:ℝ)^j*1^(n-j)*(n.choose j:ℝ))
        (fun j _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    calc
      _ = (2:ℝ)⁻¹^m*((4:ℝ)^m*(n.choose m:ℝ)) := by
        rw [← mul_assoc,← mul_pow]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hTerm (by positivity)
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge h),Nat.cast_zero,mul_zero]
    positivity

theorem factorialThinningTail_le_of_powCount
    {μ : Measure WindowConfigurationState} {σ : Measure ℂ}
    {m : ℕ} {r : (Fin m→ℂ)→ℝ} (h : HasWindowFactorialDensityAt μ σ m r)
    (hCount : Integrable (fun p : WindowConfigurationState ↦ (5:ℝ)^p.1) μ) :
    (2:ℝ)^m*(∫ x,r x ∂windowTupleMeasure σ m)/m.factorial ≤
      (2:ℝ)⁻¹^m*(∫ p : WindowConfigurationState,(5:ℝ)^p.1 ∂μ) := by
  obtain ⟨hInt,hEq⟩ := h.integral_choose
  rw [mul_div_assoc,← hEq,← integral_const_mul,← integral_const_mul]
  exact integral_mono (hInt.const_mul _) (hCount.const_mul _) fun p ↦
    two_pow_mul_choose_le_five_pow p.1 m

theorem exists_windowConfiguration_tvDist_tendsto_zero_of_factorialDensities
    (σ : Measure ℂ) (μ : ℕ→Measure WindowConfigurationState)
    [∀ n,IsProbabilityMeasure (μ n)]
    (r : ℕ→(j : ℕ)→(Fin j→ℂ)→ℝ) (s : (j : ℕ)→(Fin j→ℂ)→ℝ)
    (hR : ∀ j>0,∀ᶠ n in atTop,HasWindowFactorialDensityAt (μ n) σ j (r n j))
    (hS : ∀ j>0,Integrable (s j) (windowTupleMeasure σ j))
    (hL1 : ∀ j>0,Tendsto (fun n ↦ ∫ x,|r n j x-s j x| ∂windowTupleMeasure σ j) atTop (𝓝 0))
    (hCount : ∀ n,Integrable (fun p : WindowConfigurationState ↦ (5:ℝ)^p.1) (μ n))
    {C : ℝ} (hBound : ∀ n,(∫ p : WindowConfigurationState,(5:ℝ)^p.1 ∂μ n)≤C) :
    ∃ ν : ProbabilityMeasure PlanarVagueMeasure,
      Tendsto (fun n ↦ tvDist ((μ n).map FinitePlanarPoisson.configuration) (ν:Measure PlanarVagueMeasure))
        atTop (𝓝 0) := by
  let Q n := (μ n).map FinitePlanarPoisson.configuration
  let : ∀ n,IsProbabilityMeasure (Q n) := fun n ↦
    (Measure.isProbabilityMeasure_map_iff FinitePlanarPoisson.continuous_configuration.measurable.aemeasurable).mpr inferInstance
  apply exists_probabilityMeasure_tvDist_tendsto_zero_of_uniformCauchy Q
  intro ε hε
  have hDecay : Tendsto (fun m : ℕ ↦ (2:ℝ)⁻¹^m*C) atTop (𝓝 0) := by
    have hPow := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤(2:ℝ)⁻¹ by norm_num)
      (show (2:ℝ)⁻¹<1 by norm_num)
    simpa only [zero_mul] using hPow.mul_const C
  obtain ⟨m,hm,hTail⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (hDecay.eventually (gt_mem_nhds (half_pos hε)))).exists
  let η := (ε/4)/(m+1:ℝ)
  have hη : 0<η := by unfold η; positivity
  have hD : ∀ᶠ n in atTop,∀ j∈Finset.range (m+1),0<j→
      HasWindowFactorialDensityAt (μ n) σ j (r n j) := by
    apply (Finset.range (m+1)).eventually_all.mpr
    intro j _
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact .of_forall fun _ hj ↦ (Nat.lt_irrefl _ hj).elim
    · exact (hR j hj).mono fun _ hn _ ↦ hn
  have hEach : ∀ᶠ n in atTop,∀ j∈Finset.range (m+1),factorialThinningDefect σ (r n) s j≤η := by
    apply (Finset.range (m+1)).eventually_all.mpr
    intro j _
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact .of_forall fun _ ↦ by simpa [factorialThinningDefect] using hη.le
    let A : ℝ := 2^(j-1)/(j.factorial:ℝ)
    have hA : 0<A := by unfold A; positivity
    filter_upwards [(hL1 j hj).eventually (gt_mem_nhds (div_pos hη hA))] with n hn
    have h := mul_le_mul_of_nonneg_left hn.le hA.le
    rw [show A*(η/A)=η by field_simp [hA.ne']] at h
    rw [factorialThinningDefect,ite_eq_right hj.ne',← div_mul_eq_mul_div]
    exact h
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hD.and hEach)
  refine ⟨N,fun n hn q hq E hE ↦ ?_⟩
  have hPos (j : ℕ) (hj : j≤m) : j∈Finset.range (m+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  have hd (b : ℕ) (hb : N≤b) (j : ℕ) (hj : 0<j) (hjm : j≤m) :
      HasWindowFactorialDensityAt (μ b) σ j (r b j) := (hN b hb).1 j (hPos j hjm) hj
  have hPair (j : ℕ) (hj : j∈Finset.range (m+1)) : factorialThinningDefect σ (r n) (r q) j≤η+η := by
    rcases Nat.eq_zero_or_pos j with rfl | hJ
    · simp [factorialThinningDefect,hη.le]
    let ψ := windowTupleMeasure σ j
    have hrn := (hd n hn j hJ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).integrable_density
    have hrq := (hd q hq j hJ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).integrable_density
    have hs := hS j hJ
    have hInt : (∫ x,|r n j x-r q j x| ∂ψ)≤
        (∫ x,|r n j x-s j x| ∂ψ)+(∫ x,|r q j x-s j x| ∂ψ) := by
      have ha : Integrable (fun x ↦ |r n j x-s j x|) ψ := (hrn.sub hs).abs
      have hb : Integrable (fun x ↦ |r q j x-s j x|) ψ := (hrq.sub hs).abs
      have hc : Integrable (fun x ↦ |r n j x-r q j x|) ψ := (hrn.sub hrq).abs
      rw [← integral_add ha hb]
      apply integral_mono hc (ha.add hb)
      intro x
      change |r n j x-r q j x|≤|r n j x-s j x|+|r q j x-s j x|
      exact abs_sub_le (r n j x) (s j x) (r q j x) |>.trans_eq (by rw [abs_sub_comm (s j x)])
    have hTri : factorialThinningDefect σ (r n) (r q) j≤
        factorialThinningDefect σ (r n) s j+factorialThinningDefect σ (r q) s j := by
      simp only [factorialThinningDefect,ite_eq_right hJ.ne']
      rw [← add_div,← mul_add]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hInt (by positivity)) (by positivity)
    exact hTri.trans (add_le_add ((hN n hn).2 j hj) ((hN q hq).2 j hj))
  have hSum : (∑ j∈Finset.range (m+1),factorialThinningDefect σ (r n) (r q) j)≤ε/2 := by
    calc
      _ ≤ ∑ _ ∈ Finset.range (m+1),(η+η) := Finset.sum_le_sum hPair
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        unfold η
        push_cast
        field_simp
        norm_num
  have h := abs_windowConfigurationProbability_sub_le_factorialThinning (hd n hn) (hd q hq) hm hE
  have hLast := (factorialThinningTail_le_of_powCount (hd q hq m hm le_rfl) (hCount q)).trans
    (mul_le_mul_of_nonneg_left (hBound q) (by positivity))
  linarith only [h,hLast,hSum,hTail]

end NHBandPoisson
