module

public import NHBandPoisson.CrossoverDiskFactorialLimit

/-! The center disk estimates and the fixed-radius factorial comparisons
force every positive-time bulk multiplier to equal one. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace NHBandPoisson

private theorem integrable_countDescFactorial {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N : Ω→ℕ} (hN : Measurable N) (m : ℕ)
    (hI : Integrable (fun x ↦ (N x:ℝ)^m) μ) :
    Integrable (fun x ↦ ((N x).descFactorial m:ℝ)) μ := by
  have hm : Measurable (fun x ↦ ((N x).descFactorial m:ℝ)) :=
    (measurable_of_countable (fun n : ℕ ↦ (n.descFactorial m:ℝ))).comp hN
  refine hI.mono' hm.aestronglyMeasurable ?_
  apply ae_of_all
  intro x
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast Nat.descFactorial_le_pow (N x) m

private theorem integral_scaled_countPow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (N : Ω→ℕ) (hN : Measurable N) (hI : ∀ j,Integrable (fun x ↦ (N x:ℝ)^j) μ)
    (s : ℝ) (m : ℕ) :
    (∫ x,((N x:ℝ)/s)^m ∂μ)=∑ j ∈ Finset.range (m+1),
      (Nat.stirlingSecond m j:ℝ)*((∫ x,((N x).descFactorial j:ℝ)/s^j ∂μ)/s^(m-j)) := by
  simp only [div_pow,integral_div]
  rw [integral_crossover_countPow_eq_sum_descFactorial N m
    (fun j _ ↦ integrable_countDescFactorial hN j (hI j)),Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  rw [div_div,← pow_add,Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),mul_div_assoc]

private theorem integral_scaled_countVariance {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω→ℝ}
    (h₁ : Integrable Y μ) (h₂ : Integrable (fun x ↦ (Y x)^2) μ) :
    (∫ x,(Y x-1)^2 ∂μ)=(∫ x,(Y x)^2 ∂μ)-2*(∫ x,Y x ∂μ)+1 := by
  let f := (fun x ↦ (Y x)^2)-(fun x ↦ 2*Y x)
  have hf : Integrable f μ := h₂.sub (h₁.const_mul 2)
  have hEq (x : Ω) : (Y x-1)^2=f x+1 := by
    change (Y x-1)^2=(Y x)^2-2*Y x+1
    ring
  calc
    _ = (∫ x,f x+1 ∂μ) := integral_congr_ae (ae_of_all _ hEq)
    _ = (∫ x,f x ∂μ)+1 := by rw [integral_add hf (integrable_const (1:ℝ))]; simp
    _ = _ := by
      unfold f
      simp only [Pi.sub_apply]
      rw [integral_sub h₂ (h₁.const_mul 2),integral_const_mul]

private theorem tendsto_curry_of_pointwise {u : ℝ→ℕ→ℝ} {v : ℝ→ℝ} {z : ℝ}
    (hv : Tendsto v atTop (𝓝 z))
    (hu : ∀ᶠ s in atTop,Tendsto (u s) atTop (𝓝 (v s))) :
    Tendsto (fun p : ℝ×ℕ ↦ u p.1 p.2) ((atTop : Filter ℝ).curry (atTop : Filter ℕ))
      (𝓝 z) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  apply eventually_curry_iff.mpr
  filter_upwards [Metric.tendsto_nhds.mp hv (ε/2) (half_pos hε),hu] with s hs hlo
  filter_upwards [Metric.tendsto_nhds.mp hlo (ε/2) (half_pos hε)] with n hn
  exact (dist_triangle _ _ _).trans_lt (by linarith only [hn,hs])

set_option maxHeartbeats 3800000 in
theorem crossover_allRankMultipliers_eq_one_of_diskFactorialLimits
    {Ω₀ Ω : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    (μ₀ : ℝ→Measure Ω₀) (μ : ℝ→ℕ→Measure Ω)
    [∀ s,IsProbabilityMeasure (μ₀ s)] [∀ s n,IsProbabilityMeasure (μ s n)]
    (N₀ : ℝ→Ω₀→ℕ) (N : ℝ→ℕ→Ω→ℕ) (θ : ℕ→ℝ)
    (hN₀ : ∀ s,Measurable (N₀ s)) (hN : ∀ s n,Measurable (N s n))
    (hI₀ : ∀ s j,Integrable (fun x ↦ (N₀ s x:ℝ)^j) (μ₀ s))
    (hI : ∀ s n j,Integrable (fun x ↦ (N s n x:ℝ)^j) (μ s n))
    (hLow : ∀ j≤2,θ j=1)
    (hBound : ∀ j : ℕ,∃ C≥(0:ℝ),∀ᶠ s in atTop,(∫ x,((N₀ s x:ℝ)/s)^j ∂μ₀ s)≤C)
    (hVar : Tendsto (fun s ↦ ∫ x,((N₀ s x:ℝ)/s-1)^2 ∂μ₀ s) atTop (𝓝 0))
    (hCompare : ∀ j : ℕ,∀ᶠ s in atTop,
      Tendsto (fun n ↦ ∫ x,((N s n x).descFactorial j:ℝ)/s^j ∂μ s n) atTop
        (𝓝 (θ j*(∫ x,((N₀ s x).descFactorial j:ℝ)/s^j ∂μ₀ s)))) : ∀ m,θ m=1 := by
  classical
  let F₀ (s : ℝ) (j : ℕ) := ∫ x,((N₀ s x).descFactorial j:ℝ)/s^j ∂μ₀ s
  let M₀ (s : ℝ) (j : ℕ) := ∫ x,((N₀ s x:ℝ)/s)^j ∂μ₀ s
  let F (s : ℝ) (n j : ℕ) := ∫ x,((N s n x).descFactorial j:ℝ)/s^j ∂μ s n
  let M (s : ℝ) (n j : ℕ) := ∫ x,((N s n x:ℝ)/s)^j ∂μ s n
  let A (s : ℝ) (m : ℕ) := ∑ j ∈ Finset.range (m+1),
    (Nat.stirlingSecond m j:ℝ)*(θ j*F₀ s j/s^(m-j))
  have hM (m : ℕ) : ∀ᶠ s in atTop,Tendsto (fun n ↦ M s n m) atTop (𝓝 (A s m)) := by
    filter_upwards [(eventually_all_finset (Finset.range (m+1))).mpr (fun j _ ↦ hCompare j)]
      with s hL
    have h := tendsto_finsetSum (Finset.range (m+1)) fun j hj ↦
      (((hL j hj).div_const (s^(m-j))).const_mul (Nat.stirlingSecond m j:ℝ))
    exact h.congr (fun n ↦ (integral_scaled_countPow (N s n) (hN s n) (hI s n) s m).symm)
  have hA (m : ℕ) (hm : m≤2) (s : ℝ) : A s m=M₀ s m := by
    rw [show M₀ s m = _ from integral_scaled_countPow (N₀ s) (hN₀ s) (hI₀ s) s m]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hLow j ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hm),one_mul]
  have hV : ∀ᶠ s in atTop,Tendsto (fun n ↦ ∫ x,((N s n x:ℝ)/s-1)^2 ∂μ s n) atTop
      (𝓝 (∫ x,((N₀ s x:ℝ)/s-1)^2 ∂μ₀ s)) := by
    filter_upwards [hM 1,hM 2] with s hm₁ hm₂
    rw [hA 1 (by omega)] at hm₁
    rw [hA 2 (by omega)] at hm₂
    simp only [M,M₀,pow_one] at hm₁
    have h₀₁ := (hI₀ s 1).div_const s
    have h₀₂ := (hI₀ s 2).div_const (s^2)
    rw [integral_scaled_countVariance (by simpa only [pow_one] using h₀₁)
      (by simpa only [div_pow] using h₀₂)]
    refine ((hm₂.sub (hm₁.const_mul 2)).add tendsto_const_nhds).congr ?_
    intro n
    have h₁ := (hI s n 1).div_const s
    have h₂ := (hI s n 2).div_const (s^2)
    rw [integral_scaled_countVariance (by simpa only [pow_one] using h₁)
      (by simpa only [div_pow] using h₂)]
  choose C hC hCenter using hBound
  let bulkFilter := (atTop : Filter ℝ).curry (atTop : Filter ℕ)
  have hBulk : ∀ m : ℕ,∃ K≥(0:ℝ),∀ᶠ x : ℝ×ℕ in bulkFilter,M x.1 x.2 m≤K := by
    intro m
    let K := ∑ j ∈ Finset.range (m+1),(Nat.stirlingSecond m j:ℝ)*(|θ j| *C j)
    have hK : 0≤K := Finset.sum_nonneg fun j _ ↦
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (abs_nonneg _) (hC j))
    refine ⟨K+1,by positivity,?_⟩
    apply eventually_curry_iff.mpr
    filter_upwards [hM m,eventually_ge_atTop (1:ℝ),
      (eventually_all_finset (Finset.range (m+1))).mpr (fun j _ ↦ hCenter j)] with s hs hS hCₛ
    have hs₀ : 0<s := zero_lt_one.trans_le hS
    have hAK : A s m≤K := by
      refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hF₀ : 0≤F₀ s j := integral_nonneg fun x ↦ div_nonneg (Nat.cast_nonneg _) (pow_nonneg hs₀.le _)
      have hF : F₀ s j≤C j := by
        have hfI := (integrable_countDescFactorial (hN₀ s) j (hI₀ s j)).div_const (s^j)
        have hMI : Integrable (fun x ↦ ((N₀ s x:ℝ)/s)^j) (μ₀ s) := by
          simpa only [div_pow] using (hI₀ s j).div_const (s^j)
        refine (integral_mono hfI hMI (fun x ↦ ?_)).trans (hCₛ j hj)
        rw [div_pow]
        have hDesc : ((N₀ s x).descFactorial j:ℝ)≤(N₀ s x:ℝ)^j := by
          exact_mod_cast Nat.descFactorial_le_pow (N₀ s x) j
        exact div_le_div_of_nonneg_right hDesc (pow_nonneg hs₀.le _)
      calc
        _ ≤ |θ j| *F₀ s j/s^(m-j) := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self _) hF₀) (pow_nonneg hs₀.le _)
        _ ≤ |θ j| *F₀ s j := div_le_self (mul_nonneg (abs_nonneg _) hF₀) (one_le_pow₀ hS)
        _ ≤ _ := mul_le_mul_of_nonneg_left hF (abs_nonneg _)
    exact (hs.eventually (Iio_mem_nhds (hAK.trans_lt (lt_add_one K)))).mono (fun _ hn ↦ hn.le)
  have hScale : Tendsto (Prod.fst : ℝ×ℕ→ℝ) bulkFilter atTop := by
    intro S hS
    exact eventually_curry_iff.mpr ((show ∀ᶠ s in atTop,s∈S from hS).mono
      (fun _ hs ↦ Eventually.of_forall fun _ ↦ hs))
  letI (x : ℝ×ℕ) : IsProbabilityMeasure (μ x.1 x.2) := inferInstance
  intro m
  have hBulkLim := tendsto_crossover_diskFactorialRatio (L:=bulkFilter)
    (fun x : ℝ×ℕ ↦ μ x.1 x.2) (fun x ↦ N x.1 x.2) Prod.fst
      (fun x ↦ hN x.1 x.2) hScale (fun x ↦ hI x.1 x.2) hBulk (tendsto_curry_of_pointwise hVar hV) m
  have hCenterLim := tendsto_crossover_diskFactorialRatio μ₀ N₀ id hN₀ tendsto_id hI₀
    (fun j ↦ ⟨C j,hC j,hCenter j⟩) hVar m
  exact crossover_rankMultiplier_eq_one_of_factorialLimits (fun s n ↦ F s n m)
    (fun s ↦ F₀ s m) (θ m) hBulkLim hCenterLim (hCompare m)

end NHBandPoisson
