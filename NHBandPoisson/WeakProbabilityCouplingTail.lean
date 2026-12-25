module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Small coupling errors preserve weak convergence even when
the probability spaces supporting the couplings vary with the index. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace NHBandPoisson

theorem dist_integral_map_le_of_lipschitz_coupling_tail
    {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [Nonempty E]
    (ν : ProbabilityMeasure Ω) {X Y : Ω → E} (hX : Measurable X) (hY : Measurable Y)
    (f : E → ℝ) {B : ℝ} (hB : ∀ x y, dist (f x) (f y)≤B)
    {L : ℝ≥0} (hL : LipschitzWith L f) {ε : ℝ} (hε : 0≤ε) :
    dist (∫ a, f a ∂(ν.map X : Measure E)) (∫ a, f a ∂(ν.map Y : Measure E)) ≤
      (L:ℝ)*ε+B*(ν : Measure Ω).real {x | ε<dist (X x) (Y x)} := by
  let x₀ : E := Classical.choice inferInstance
  let μ := (ν : Measure Ω)
  have hI {F : Ω → E} (hF : Measurable F) : Integrable (fun x ↦ f (F x)) μ := by
    refine Integrable.of_bound (hL.continuous.measurable.comp hF).aestronglyMeasurable (‖f x₀‖+B)
      (ae_of_all _ fun x ↦ ?_)
    rw [← sub_le_iff_le_add']
    exact (abs_sub_abs_le_abs_sub (f (F x)) (f x₀)).trans (hB _ _)
  let S : Set Ω := {x | ε<dist (X x) (Y x)}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (hX.dist hY)
  let U (x : Ω) := ‖f (X x)-f (Y x)‖
  have hU : Integrable U μ := ((hI hX).sub (hI hY)).norm
  have hInd : Integrable (S.indicator (fun _ ↦ B)) μ := (integrable_const B).indicator hS
  have hBound (x : Ω) : U x≤(L:ℝ)*ε+S.indicator (fun _ ↦ B) x := by
    by_cases hx : x∈S
    · rw [indicator_of_mem hx]
      exact (hB _ _).trans (le_add_of_nonneg_left (mul_nonneg L.coe_nonneg hε))
    · rw [indicator_of_notMem hx,add_zero]
      have h : dist (X x) (Y x)≤ε := le_of_not_gt hx
      exact (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left h L.coe_nonneg)
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    integral_map hX.aemeasurable hL.continuous.aestronglyMeasurable,
    integral_map hY.aemeasurable hL.continuous.aestronglyMeasurable,dist_eq_norm,← integral_sub (hI hX) (hI hY)]
  calc
    _ ≤ ∫ x, U x ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (L:ℝ)*ε+S.indicator (fun _ ↦ B) x ∂μ :=
      integral_mono hU ((integrable_const ((L:ℝ)*ε)).add hInd) hBound
    _ = _ := by
      rw [integral_add (integrable_const ((L:ℝ)*ε)) hInd,integral_const,probReal_univ,one_smul,
        integral_indicator hS,setIntegral_const,smul_eq_mul,mul_comm B]

theorem tendsto_probabilityMeasure_map_of_coupling_tail
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [Nonempty E]
    (ν : (n : ℕ) → ProbabilityMeasure (Ω n))
    {X Y : (n : ℕ) → Ω n → E} (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    {Q : ProbabilityMeasure E} (hLaw : Tendsto (fun n ↦ (ν n).map (X n)) atTop (𝓝 Q))
    (hTail : ∀ ε>0, Tendsto (fun n ↦ (ν n : Measure (Ω n)).real
      {x | ε<dist (Y n x) (X n x)}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (ν n).map (Y n)) atTop (𝓝 Q) := by
  rw [tendsto_iff_forall_lipschitz_integral_tendsto] at hLaw ⊢
  intro f hf hLip
  obtain ⟨B,hB⟩ := hf
  obtain ⟨L,hL⟩ := hLip
  let I (F : (n : ℕ) → Ω n → E) (n : ℕ) := ∫ x, f x ∂((ν n).map (F n) : Measure E)
  have hT : Tendsto (I X) atTop (𝓝 (∫ x, f x ∂(Q : Measure E))) := hLaw f ⟨B,hB⟩ ⟨L,hL⟩
  suffices hD : Tendsto (fun n ↦ dist (I X n) (I Y n)) atTop (𝓝 0) by
    exact tendsto_of_tendsto_of_dist hT hD
  refine tendsto_order.2 ⟨fun t ht ↦ Eventually.of_forall fun _ ↦ ht.trans_le dist_nonneg,?_⟩
  intro t ht
  let ε := t/(4*((L:ℝ)+1))
  have hε : 0<ε := by unfold ε; positivity
  have hLε : (L:ℝ)*ε≤t/4 := by
    calc
      _ ≤ ((L:ℝ)+1)*ε := by gcongr; linarith
      _ = t/4 := by unfold ε; field_simp
  have hTailB := (hTail ε hε).const_mul B
  rw [mul_zero] at hTailB
  filter_upwards [hTailB.eventually_lt_const (show (0:ℝ)<t/4 by positivity)] with n hn
  have hd := dist_integral_map_le_of_lipschitz_coupling_tail (ν n) (hY n) (hX n) f hB hL hε.le
  rw [dist_comm] at hd
  change dist (I X n) (I Y n)≤_ at hd
  linarith only [hd,hn,hLε,ht]

end NHBandPoisson
