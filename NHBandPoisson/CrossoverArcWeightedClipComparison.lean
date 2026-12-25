module

public import NHBandPoisson.CrossoverArcDeterminantClipComparison
public import NHBandPoisson.SquareMomentComparison

/-! A likelihood with bounded second moment preserves the small-chart
comparison of the two clipped determinants. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 2200000 in
theorem integral_sq_norm_crossoverArcDeterminantClip_sub_le_of_good
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {R e : ℝ} (hR : 0<R) {S : Set X} (hS : MeasurableSet S)
    {F G : X→ℂ} (hF : AEStronglyMeasurable F μ) (hG : AEStronglyMeasurable G μ)
    (hClose : ∀ x∈S,‖F x-G x‖≤e) :
    (∫ x,‖crossoverArcDeterminantClip R (F x)-crossoverArcDeterminantClip R (G x)‖^2 ∂μ)≤
      (2*e)^2*μ.real univ+(2*R)^2*μ.real Sᶜ := by
  let D (x : X) := crossoverArcDeterminantClip R (F x)-crossoverArcDeterminantClip R (G x)
  let H := Sᶜ.indicator (fun _ : X ↦ (2*R)^2)
  have hD : AEStronglyMeasurable D μ :=
    ((continuous_crossoverArcDeterminantClip hR).comp_aestronglyMeasurable hF).sub
      ((continuous_crossoverArcDeterminantClip hR).comp_aestronglyMeasurable hG)
  have hH : Integrable H μ := (integrable_const ((2*R)^2)).indicator hS.compl
  have hDom (x : X) : ‖D x‖^2≤(2*e)^2+H x := by
    by_cases hx : x∈S
    · have h := (norm_crossoverArcDeterminantClip_sub_le hR (F x) (G x)).trans
        (mul_le_mul_of_nonneg_left (hClose x hx) (by norm_num : (0:ℝ)≤2))
      simpa [H,hx] using pow_le_pow_left₀ (norm_nonneg _) h 2
    · have h := (norm_sub_le _ _).trans (add_le_add
        (norm_crossoverArcDeterminantClip_le hR (F x)).1
        (norm_crossoverArcDeterminantClip_le hR (G x)).1)
      rw [← two_mul] at h
      simpa [H,hx] using (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
        (le_add_of_nonneg_left (sq_nonneg (2*e)))
  have hBound : Integrable (fun x ↦ (2*e)^2+H x) μ := (integrable_const _).add hH
  have hInt : Integrable (fun x ↦ ‖D x‖^2) μ := hBound.mono'
    (hD.norm.pow 2) (Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_of_nonneg (sq_nonneg ‖D x‖)] using hDom x)
  refine (integral_mono hInt hBound hDom).trans_eq ?_
  rw [integral_add (integrable_const _) hH,show H=Sᶜ.indicator (fun _ : X ↦ (2*R)^2) from rfl,
    integral_indicator hS.compl,integral_const,integral_const]
  simp only [Measure.real,Measure.restrict_apply_univ,smul_eq_mul]
  ring

theorem tendsto_integral_sq_norm_crossoverArcDeterminantClip_sub_of_good
    {X : ℕ→Type*} [∀ n, MeasurableSpace (X n)]
    (μ : ∀ n, Measure (X n)) (hFin : ∀ n, IsFiniteMeasure (μ n))
    {C R : ℝ} (hC : 0≤C) (hR : 0<R)
    (hMass : ∀ n,(μ n).real univ≤C)
    (F G : ∀ n,X n→ℂ)
    (hF : ∀ n,AEStronglyMeasurable (F n) (μ n))
    (hG : ∀ n,AEStronglyMeasurable (G n) (μ n))
    (hChart : ∀ η>0, ∀ e>0, ∀ᶠ n in atTop, ∃ S : Set (X n),
      MeasurableSet S ∧ (μ n).real Sᶜ≤η ∧ ∀ x∈S,‖F n x-G n x‖≤e) :
    Tendsto (fun n ↦ ∫ x,‖crossoverArcDeterminantClip R (F n x)-
      crossoverArcDeterminantClip R (G n x)‖^2 ∂μ n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let e := Real.sqrt (ε/(16*(C+1)))
  have he : 0<e := by dsimp only [e]; positivity
  let η := ε/(4*(2*R)^2)
  have hη : 0<η := by dsimp only [η]; positivity
  filter_upwards [hChart η hη e he] with n hn
  obtain ⟨S,hS,hSmall,hClose⟩ := hn
  have hFn : IsFiniteMeasure (μ n) := hFin n
  have h := integral_sq_norm_crossoverArcDeterminantClip_sub_le_of_good (μ n)
    hR hS (hF n) (hG n) hClose
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  have h₁ : (2*e)^2*(μ n).real univ≤ε/4 := by
    refine (mul_le_mul_of_nonneg_left ((hMass n).trans (le_add_of_nonneg_right zero_le_one))
      (sq_nonneg _)).trans_eq ?_
    rw [mul_pow,show e^2=ε/(16*(C+1)) by
      exact Real.sq_sqrt (by positivity)]
    field_simp
    norm_num
  have h₂ : (2*R)^2*(μ n).real Sᶜ≤ε/4 := by
    refine (mul_le_mul_of_nonneg_left hSmall (sq_nonneg _)).trans_eq ?_
    dsimp only [η]
    field_simp
  exact (h.trans (add_le_add h₁ h₂)).trans_lt (by linarith)

theorem tendsto_crossoverArcWeightedDeterminantClip_sub_of_good
    {X : ℕ→Type*} [∀ n, MeasurableSpace (X n)]
    (μ : ∀ n, Measure (X n)) (hFin : ∀ n, IsFiniteMeasure (μ n))
    {C R K : ℝ} (hC : 0≤C) (hR : 0<R)
    (hMass : ∀ n,(μ n).real univ≤C)
    (F G Q : ∀ n,X n→ℂ)
    (hF : ∀ n,AEStronglyMeasurable (F n) (μ n))
    (hG : ∀ n,AEStronglyMeasurable (G n) (μ n))
    (hChart : ∀ η>0, ∀ e>0, ∀ᶠ n in atTop, ∃ S : Set (X n),
      MeasurableSet S ∧ (μ n).real Sᶜ≤η ∧ ∀ x∈S,‖F n x-G n x‖≤e)
    (hQ : ∀ᶠ n in atTop, MemLp (Q n) 2 (μ n) ∧ (∫ x,‖Q n x‖^2 ∂μ n)≤K) :
    Tendsto (fun n ↦ ∫ x,Q n x*(crossoverArcDeterminantClip R (F n x)-
      crossoverArcDeterminantClip R (G n x)) ∂μ n) atTop (𝓝 0) := by
  let D (n : ℕ) (x : X n) :=
    crossoverArcDeterminantClip R (F n x)-crossoverArcDeterminantClip R (G n x)
  have hEnergy := tendsto_integral_sq_norm_crossoverArcDeterminantClip_sub_of_good
    μ hFin hC hR hMass F G hF hG hChart
  have hRoot : Tendsto (fun n ↦ Real.sqrt K*Real.sqrt (∫ x,‖D n x‖^2 ∂μ n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero,mul_zero] using
      ((Real.continuous_sqrt.tendsto 0).comp hEnergy).const_mul (Real.sqrt K)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hRoot
  filter_upwards [hQ] with n hqn
  have hFn : IsFiniteMeasure (μ n) := hFin n
  have hM : AEStronglyMeasurable (D n) (μ n) :=
    ((continuous_crossoverArcDeterminantClip hR).comp_aestronglyMeasurable (hF n)).sub
      ((continuous_crossoverArcDeterminantClip hR).comp_aestronglyMeasurable (hG n))
  have hD : MemLp (D n) 2 (μ n) := (memLp_const (2*R)).mono hM
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity : 0≤2*R),two_mul]
      exact (norm_sub_le _ _).trans (add_le_add
        (norm_crossoverArcDeterminantClip_le hR (F n x)).1
        (norm_crossoverArcDeterminantClip_le hR (G n x)).1))
  have hCS := integral_mul_norm_le_sqrt_integral_sq hqn.1.norm hD.norm
  simp_rw [Real.norm_of_nonneg (norm_nonneg _)] at hCS
  have hWeighted := hCS.trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hqn.2) (Real.sqrt_nonneg _))
  exact (norm_integral_le_integral_norm _).trans (by simpa only [norm_mul] using hWeighted)

theorem integrable_crossoverArcWeightedClip
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {R : ℝ} (hR : 0<R) {Q : X→ℂ} (hQ : MemLp Q 2 μ) (F : X→ℂ)
    (hF : AEStronglyMeasurable F μ) :
    Integrable (fun x ↦ Q x*crossoverArcDeterminantClip R (F x)) μ := by
  have hM := (continuous_crossoverArcDeterminantClip hR).comp_aestronglyMeasurable hF
  have hI : Integrable (fun x ↦ ‖Q x‖*R) μ := (hQ.integrable (by norm_num)).norm.mul_const _
  apply hI.mono' (hQ.aestronglyMeasurable.mul hM) (Eventually.of_forall fun x ↦ ?_)
  change ‖Q x*crossoverArcDeterminantClip R (F x)‖≤‖Q x‖*R
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_crossoverArcDeterminantClip_le hR (F x)).1 (norm_nonneg _)

theorem norm_integral_crossoverArcWeightedClip_le
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {R K : ℝ} (hR : 0<R) {Q : X→ℂ} (hQ : MemLp Q 2 μ)
    (hK : (∫ x,‖Q x‖^2 ∂μ)≤K) (F : X→ℂ) :
    ‖∫ x,Q x*crossoverArcDeterminantClip R (F x) ∂μ‖≤Real.sqrt K*R := by
  have hI : Integrable (fun x ↦ ‖Q x‖*R) μ := (hQ.integrable (by norm_num)).norm.mul_const _
  refine (norm_integral_le_of_norm_le hI (Eventually.of_forall fun x ↦ ?_)).trans ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_crossoverArcDeterminantClip_le hR (F x)).1 (norm_nonneg _)
  · rw [integral_mul_const]
    have h := integral_abs_le_sqrt_integral_sq hQ.norm
    simp_rw [abs_of_nonneg (norm_nonneg _)] at h
    exact mul_le_mul_of_nonneg_right (h.trans (Real.sqrt_le_sqrt hK)) hR.le

end NHBandPoisson
