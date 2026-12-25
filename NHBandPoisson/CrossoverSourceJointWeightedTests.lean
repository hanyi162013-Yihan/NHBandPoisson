module

public import NHBandPoisson.CrossoverArcVaryingWeakTests
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A tight complex-weighted marginal can be paired with a weakly
converging probability marginal in every bounded continuous joint test. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

namespace NHBandPoisson

theorem continuous_crossoverSource_weightedSlice
    {X Y A : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace A] (ν : Measure A) (p : A→Y) (hp : Measurable p)
    (w : A→ℂ) (hw : Measurable w) (hI : Integrable w ν) (f : (X×Y)→ᵇℂ) :
    Continuous (fun x : X ↦ ∫ y,w y*f (x,p y) ∂ν) := by
  rw [continuous_iff_seqContinuous]
  intro x x₀ hx
  apply tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖w y‖*‖f‖)
  · exact .of_forall fun n ↦ (hw.mul ((f.continuous.comp
      (continuous_const.prodMk continuous_id)).measurable.comp hp)).aestronglyMeasurable
  · exact .of_forall fun n ↦ .of_forall fun y ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)
  · exact hI.norm.mul_const _
  · exact .of_forall fun y ↦ (f.continuous.continuousAt.tendsto.comp
      (hx.prodMk_nhds (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ p y) atTop (𝓝 (p y))))).const_mul _

private theorem norm_integral_crossoverSource_weightedSlice_le
    {X Y A : Type*} [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace A]
    (ρ : Measure A) (q : A→Y) (v : A→ℂ) (hv : Integrable v ρ)
    (f : (X×Y)→ᵇℂ) (x : X) :
    ‖∫ y,v y*f (x,q y) ∂ρ‖≤(∫ y,‖v y‖ ∂ρ)*‖f‖ := by
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le (hv.norm.mul_const _)
  exact .of_forall fun y ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)

set_option maxHeartbeats 12500000 in
theorem tendsto_integral_crossoverSource_jointWeightedTests
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] [SecondCountableTopology X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    {μ : ℕ→ProbabilityMeasure X} {μ₀ : ProbabilityMeasure X} (hμ : Tendsto μ atTop (𝓝 μ₀))
    (ν : ∀ n,Measure (Ω n)) (ν₀ : Measure Y)
    (p : ∀ n,Ω n→Y) (hp : ∀ n,Measurable (p n))
    (w : ∀ n,Ω n→ℂ) (hw : ∀ n,Measurable (w n))
    (w₀ : Y→ℂ) (hw₀ : Measurable w₀) (hI₀ : Integrable w₀ ν₀)
    {C : ℝ} (hC : 0≤C)
    (hI : ∀ᶠ n in atTop,Integrable (w n) (ν n) ∧ (∫ y,‖w n y‖ ∂ν n)≤C)
    (hTight : ∀ ε>0,∃ K : Set Y,IsCompact K ∧
      ∀ᶠ n in atTop,(∫ y in (p n) ⁻¹' Kᶜ,‖w n y‖ ∂ν n)≤ε)
    (hWeak : ∀ g : Y→ᵇℂ,Tendsto (fun n ↦ ∫ y,w n y*g (p n y) ∂ν n) atTop
      (𝓝 (∫ y,w₀ y*g y ∂ν₀)))
    (f : (X×Y)→ᵇℂ) :
    Tendsto (fun n ↦ ∫ x,(∫ y,w n y*f (x,p n y) ∂ν n) ∂(μ n:Measure X)) atTop
      (𝓝 (∫ x,(∫ y,w₀ y*f (x,y) ∂ν₀) ∂(μ₀:Measure X))) := by
  classical
  let good (n : ℕ) := Integrable (w n) (ν n) ∧ (∫ y,‖w n y‖ ∂ν n)≤C
  let J (n : ℕ) (x : X) := ∫ y,w n y*f (x,p n y) ∂ν n
  let F (n : ℕ) (x : X) := if good n then J n x else 0
  let g (x : X) := ∫ y,w₀ y*f (x,y) ∂ν₀
  have hg : Continuous g := continuous_crossoverSource_weightedSlice ν₀ id measurable_id w₀ hw₀ hI₀ f
  let g' : X→ᵇℂ := BoundedContinuousFunction.ofNormedAddCommGroup g hg
    ((∫ y,‖w₀ y‖ ∂ν₀)*‖f‖) (fun x ↦ norm_integral_crossoverSource_weightedSlice_le ν₀ (id : Y→Y) w₀ hI₀ f x)
  have hF (n : ℕ) : Measurable (F n) := by
    by_cases hn : good n
    · simp only [F,ite_eq_left hn]
      exact (continuous_crossoverSource_weightedSlice (ν n) (p n) (hp n) (w n) (hw n) hn.1 f).measurable
    · simp only [F,ite_eq_right hn]
      exact measurable_const
  have hFB (n : ℕ) (x : X) : ‖F n x‖≤C*‖f‖ := by
    by_cases hn : good n
    · simp only [F,ite_eq_left hn]
      exact (norm_integral_crossoverSource_weightedSlice_le (ν n) (p n) (w n) hn.1 f x).trans (mul_le_mul_of_nonneg_right hn.2 (norm_nonneg _))
    · simp only [F,ite_eq_right hn,norm_zero,mul_nonneg hC (norm_nonneg _)]
  have hMove : ∀ (a : ℕ→ℕ) (x : ℕ→X) (x₀ : X),Tendsto a atTop atTop →
      Tendsto x atTop (𝓝 x₀) → Tendsto (fun n ↦ F (a n) (x n)) atTop (𝓝 (g x₀)) := by
    intro a x x₀ ha hx
    let f₀ : Y→ᵇℂ := f.compContinuous ⟨fun y ↦ (x₀,y),continuous_const.prodMk continuous_id⟩
    have hFixed : Tendsto (fun n ↦ J (a n) x₀) atTop (𝓝 (g x₀)) := (hWeak f₀).comp ha
    have hDiff : Tendsto (fun n ↦ J (a n) (x n)-J (a n) x₀) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      let δ := ε/(4*(C+1))
      let B := 2*(‖f‖+1)
      have hB : 0<B := by positivity
      have hδ : 0<δ := by positivity
      obtain ⟨K,hK,hTail⟩ := hTight (ε/(4*B)) (by positivity)
      let S := insert x₀ (range x)
      have hS : IsCompact S := hx.isCompact_insert_range
      obtain ⟨r,hr,hUniform⟩ := Metric.uniformContinuousOn_iff.mp
        ((hS.prod hK).uniformContinuousOn_of_continuous f.continuous.continuousOn) δ hδ
      have hNear := (Metric.tendsto_nhds.mp hx) r hr
      filter_upwards [ha.eventually hI,ha.eventually hTail,hNear] with n hn hnT hnNear
      let A := (p (a n)) ⁻¹' Kᶜ
      have hA : MeasurableSet A := (hp (a n)) hK.isClosed.measurableSet.compl
      have hJ (z : X) : Integrable (fun y ↦ w (a n) y*f (z,p (a n) y)) (ν (a n)) := by
        have hh : Measurable (fun y ↦ f (z,p (a n) y)) :=
          ((f.continuous.comp (continuous_const.prodMk continuous_id)).measurable.comp (hp (a n)))
        apply (hn.1.norm.mul_const ‖f‖).mono' ((hw (a n)).mul hh).aestronglyMeasurable
        exact .of_forall fun y ↦ by
          change ‖w (a n) y*f (z,p (a n) y)‖≤‖w (a n) y‖*‖f‖
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)
      have hSmall (y : Ω (a n)) (hy : p (a n) y∈K) :
          ‖f (x n,p (a n) y)-f (x₀,p (a n) y)‖≤δ := by
        have h₁ : (x n,p (a n) y)∈S×ˢK := ⟨mem_insert_of_mem _ (mem_range_self n),hy⟩
        have h₂ : (x₀,p (a n) y)∈S×ˢK := ⟨mem_insert _ _,hy⟩
        have hd : dist (x n,p (a n) y) (x₀,p (a n) y)<r := by
          simpa only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] using hnNear
        simpa only [dist_eq_norm] using (hUniform _ h₁ _ h₂ hd).le
      have hBig (y : Ω (a n)) : ‖f (x n,p (a n) y)-f (x₀,p (a n) y)‖≤B := by
        refine (norm_sub_le _ _).trans ((add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)).trans ?_)
        dsimp [B]
        linarith
      have hI' := (hn.1.norm.const_mul δ).add ((hn.1.norm.indicator hA).const_mul B)
      change dist (J (a n) (x n)-J (a n) x₀) 0 < ε
      rw [dist_zero_right,show J (a n) (x n)-J (a n) x₀ = _ from
        (integral_sub (hJ (x n)) (hJ x₀)).symm]
      calc
        _ ≤ ∫ y,δ*‖w (a n) y‖+B*A.indicator (fun z ↦ ‖w (a n) z‖) y ∂ν (a n) := by
          apply norm_integral_le_of_norm_le hI'
          exact .of_forall fun y ↦ by
            change ‖w (a n) y*f (x n,p (a n) y)-w (a n) y*f (x₀,p (a n) y)‖ ≤
              δ*‖w (a n) y‖+B*A.indicator (fun z ↦ ‖w (a n) z‖) y
            rw [← mul_sub,norm_mul]
            by_cases hy : p (a n) y∈K
            · have h : y∉A := fun hn ↦ hn hy
              rw [Set.indicator_of_notMem h,mul_zero,add_zero,mul_comm δ]
              exact mul_le_mul_of_nonneg_left (hSmall y hy) (norm_nonneg _)
            · have h : y∈A := hy
              rw [Set.indicator_of_mem h,mul_comm B]
              exact (mul_le_mul_of_nonneg_left (hBig y) (norm_nonneg _)).trans
                (le_add_of_nonneg_left (mul_nonneg hδ.le (norm_nonneg _)))
        _ = δ*(∫ y,‖w (a n) y‖ ∂ν (a n))+B*(∫ y in A,‖w (a n) y‖ ∂ν (a n)) := by
          rw [integral_add (hn.1.norm.const_mul δ) ((hn.1.norm.indicator hA).const_mul B),
            integral_const_mul,integral_const_mul,integral_indicator hA]
        _ ≤ δ*C+B*(ε/(4*B)) :=
          add_le_add (mul_le_mul_of_nonneg_left hn.2 hδ.le) (mul_le_mul_of_nonneg_left hnT hB.le)
        _ < ε := by
          have hd : δ*C≤ε/4 := by
            have h := (div_mul_cancel₀ ε (show (4*(C+1):ℝ)≠0 by positivity))
            change δ*(4*(C+1))=ε at h
            nlinarith only [h,mul_nonneg hδ.le (show (0:ℝ)≤4 by norm_num)]
          rw [show B*(ε/(4*B))=ε/4 by field_simp [hB.ne']]
          linarith
    have hJlim := hDiff.add hFixed
    rw [zero_add] at hJlim
    refine (hJlim.congr (fun n ↦ sub_add_cancel _ _)).congr' ?_
    filter_upwards [ha.eventually hI] with n hn
    rw [show F (a n) (x n)=J (a n) (x n) from ite_eq_left hn]
  have hOn := fun K hK ε hε ↦
    eventually_crossoverArc_uniformOn_compact_of_moving_paths hg hMove (K:=K) hK (ε:=ε) hε
  apply (tendsto_integral_crossoverArc_varyingWeakTests hμ g' F hF (mul_nonneg hC (norm_nonneg _)) hFB hOn).congr'
  filter_upwards [hI] with n hn
  apply integral_congr_ae
  exact .of_forall fun x ↦ ite_eq_left hn

end NHBandPoisson
