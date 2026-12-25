module

public import NHBandPoisson.CompactPhaseCharacteristicComparison
public import NHBandPoisson.CrossoverProbabilityMeanConvergence
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! A uniformly integrable real amplitude with deterministic limit
can be inserted in a joint compact phase and path limit. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

theorem tendsto_integral_norm_compactPhaseCharacter_sub_zero_of_probability
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (μ : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (μ n)]
    (θ φ : ∀ n,Ω n→ℝ) (hθ : ∀ n,Measurable (θ n)) (hφ : ∀ n,Measurable (φ n))
    (hProb : ∀ a>0,Tendsto (fun n ↦ (μ n).real {x | a < |φ n x-θ n x| }) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x,‖compactPhaseCharacter 1 (φ n x)-compactPhaseCharacter 1 (θ n x)‖ ∂μ n)
      atTop (𝓝 0) := by
  let V n (x : Ω n) := compactPhaseCharacter 1 (φ n x)-compactPhaseCharacter 1 (θ n x)
  have hV (n : ℕ) : Measurable (V n) :=
    ((measurable_compactPhaseCharacter 1).comp (hφ n)).sub ((measurable_compactPhaseCharacter 1).comp (hθ n))
  have hSmall (n : ℕ) (x : Ω n) : ‖V n x‖≤2 :=
    (norm_sub_le _ _).trans_eq (by norm_num [norm_compactPhaseCharacter])
  have hVProb (b : ℝ) (hb : 0<b) :
      Tendsto (fun n ↦ (μ n).real {x | b < ‖V n x-(0:ℂ)‖}) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (hProb (b/2) (half_pos hb))
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro x hx
    have h := norm_compactPhaseCharacter_sub_le 1 (φ n x) (θ n x)
    have hx' : b < ‖V n x‖ := by simpa only [Set.mem_ofPred_eq,sub_zero] using hx
    norm_num only [abs_one,mul_one] at h
    change b/2 < |φ n x-θ n x|
    linarith
  have hSq : ∀ᶠ n in atTop,Integrable (fun x ↦ ‖V n x-(0:ℂ)‖^2) (μ n) ∧
      (∫ x,‖V n x-(0:ℂ)‖^2 ∂μ n)≤4 := Eventually.of_forall fun n ↦ by
    simp only [sub_zero]
    have hF : Measurable (fun x ↦ ‖V n x‖^2) := (hV n).norm.pow_const 2
    have hB (x : Ω n) : ‖V n x‖^2≤4 :=
      (pow_le_pow_left₀ (norm_nonneg _) (hSmall n x) 2).trans_eq (by norm_num)
    have hI : Integrable (fun x ↦ ‖V n x‖^2) (μ n) :=
      (integrable_const (4:ℝ)).mono' hF.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hB x)
    exact ⟨hI,(integral_mono hI (integrable_const _) hB).trans_eq (by simp)⟩
  simpa only [sub_zero,V] using tendsto_integral_norm_sub_const_of_probability_of_sq
    μ V (0:ℂ) hV hVProb (by norm_num : (0:ℝ)≤4) hSq

theorem tendsto_integral_abs_crossoverClippedExp_sub
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (μ : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (μ n)]
    (u : ∀ n,Ω n→ℝ) (hu : ∀ n,Measurable (u n))
    (A : ∀ n,Set (Ω n)) (hA : ∀ n,MeasurableSet (A n))
    (hExit : Tendsto (fun n ↦ (μ n).real (A n)ᶜ) atTop (𝓝 0))
    {c : ℝ}
    (hProb : ∀ b>0,Tendsto (fun n ↦ (μ n).real {x | b < |u n x-c| }) atTop (𝓝 0))
    {K : ℝ} (hK : 0≤K)
    (hSq : ∀ᶠ n in atTop,Integrable (fun x ↦ ((A n).indicator (Real.exp ∘ u n) x)^2) (μ n) ∧
      (∫ x,((A n).indicator (Real.exp ∘ u n) x)^2 ∂μ n)≤K) :
    Tendsto (fun n ↦ ∫ x,|(A n).indicator (Real.exp ∘ u n) x-Real.exp c| ∂μ n) atTop (𝓝 0) := by
  let w n := (A n).indicator (Real.exp ∘ u n)
  let a := Real.exp c
  have hw (n : ℕ) : Measurable (w n) := ((hu n).exp).indicator (hA n)
  have hUE : ∀ b>0,Tendsto (fun n ↦ (μ n).real {x | b < ‖Real.exp (u n x)-a‖}) atTop (𝓝 0) :=
    tendsto_measureReal_norm_map_sub_of_continuousAt μ u c Real.exp Real.continuous_exp.continuousAt
      (by simpa only [Real.norm_eq_abs] using hProb)
  have hW (b : ℝ) (hb : 0<b) :
      Tendsto (fun n ↦ (μ n).real {x | b < ‖w n x-a‖}) atTop (𝓝 0) := by
    have h := (hUE b hb).add hExit
    rw [add_zero] at h
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) h
    let S : Set (Ω n) := {x | b < ‖Real.exp (u n x)-a‖}
    have hSub : {x | b < ‖w n x-a‖}⊆S∪(A n)ᶜ := by
      intro x hx
      by_cases hx' : x∈A n
      · apply Or.inl
        change b < ‖Real.exp (u n x)-a‖
        change b < ‖(A n).indicator (Real.exp ∘ u n) x-a‖ at hx
        rwa [Set.indicator_of_mem hx',Function.comp_apply] at hx
      · exact Or.inr hx'
    exact (measureReal_mono hSub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have hSq' : ∀ᶠ n in atTop,Integrable (fun x ↦ ‖w n x-a‖^2) (μ n) ∧
      (∫ x,‖w n x-a‖^2 ∂μ n)≤2*K+2*a^2 := by
    filter_upwards [hSq] with n hn
    have hN : Measurable (fun x ↦ ‖w n x-a‖^2) := ((hw n).sub_const a).norm.pow_const 2
    have hMaj : Integrable (fun x ↦ 2*(w n x)^2+2*a^2) (μ n) :=
      (hn.1.const_mul 2).add (integrable_const _)
    have hPoint (x : Ω n) : ‖w n x-a‖^2≤2*(w n x)^2+2*a^2 := by
      rw [Real.norm_eq_abs,sq_abs]
      nlinarith only [sq_nonneg (w n x+a)]
    have hInt : Integrable (fun x ↦ ‖w n x-a‖^2) (μ n) := hMaj.mono' hN.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hPoint x)
    refine ⟨hInt,(integral_mono hInt hMaj hPoint).trans ?_⟩
    rw [integral_add (hn.1.const_mul _) (integrable_const _),integral_const_mul,integral_const,probReal_univ,one_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left hn.2 (by norm_num)) le_rfl
  simpa only [Real.norm_eq_abs,w,a] using
    tendsto_integral_norm_sub_const_of_probability_of_sq μ w a hw hW (by positivity) hSq'

set_option maxHeartbeats 7600000 in
theorem tendsto_crossoverCompactWeightedTest_of_mean_errors
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (P : ∀ n,ProbabilityMeasure (Ω n)) (Y : ∀ n,Ω n→X) (θ φ w : ∀ n,Ω n→ℝ)
    (hY : ∀ n,Measurable (Y n)) (hθ : ∀ n,Measurable (θ n)) (hφ : ∀ n,Measurable (φ n))
    (hw : ∀ n,Measurable (w n)) {a : ℝ}
    (hW : ∀ᶠ n in atTop,Integrable (w n) (P n:Measure (Ω n)))
    (hAmp : Tendsto (fun n ↦ ∫ x,|w n x-a| ∂(P n:Measure (Ω n))) atTop (𝓝 0))
    (hPhase : Tendsto (fun n ↦ ∫ x,‖compactPhaseCharacter 1 (φ n x)-compactPhaseCharacter 1 (θ n x)‖
      ∂(P n:Measure (Ω n))) atTop (𝓝 0))
    (G : ProbabilityMeasure ℝ) (Q : ProbabilityMeasure X)
    (hJoint : Tendsto (fun n ↦ (P n).map (fun x ↦ (θ n x,Y n x))) atTop (𝓝 (G.prod Q)))
    (f : BoundedContinuousFunction X ℂ) :
    Tendsto (fun n ↦ ∫ x,(w n x:ℂ)*compactPhaseCharacter 1 (φ n x)*f (Y n x) ∂(P n:Measure (Ω n)))
      atTop (𝓝 ((a:ℂ)*(∫ s,compactPhaseCharacter 1 s ∂(G:Measure ℝ))*(∫ x,f x ∂(Q:Measure X)))) := by
  let χ := compactPhaseCharacter 1
  have hχ : Continuous χ := by unfold χ compactPhaseCharacter; fun_prop
  let c : BoundedContinuousFunction ℝ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup χ hχ 1
    (fun x ↦ (norm_compactPhaseCharacter _ _).le)
  let g : BoundedContinuousFunction (ℝ×X) ℂ :=
    c.compContinuous ⟨Prod.fst,continuous_fst⟩*f.compContinuous ⟨Prod.snd,continuous_snd⟩
  let μ n := (P n:Measure (Ω n))
  let I n (x : Ω n) := (w n x:ℂ)*χ (φ n x)*f (Y n x)
  let J n (x : Ω n) := (a:ℂ)*χ (θ n x)*f (Y n x)
  have hRead (n : ℕ) :
      (∫ x,J n x ∂μ n)=(a:ℂ)*(∫ x,g x ∂((P n).map (fun x ↦ (θ n x,Y n x)):Measure (ℝ×X))) := by
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [integral_map ((hθ n).prodMk (hY n)).aemeasurable g.continuous.aestronglyMeasurable,← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ show (a:ℂ)*χ (θ n x)*f (Y n x)=
      (a:ℂ)*(χ (θ n x)*f (Y n x)) from mul_assoc _ _ _
  have hJ : Tendsto (fun n ↦ ∫ x,J n x ∂μ n) atTop
      (𝓝 ((a:ℂ)*(∫ s,χ s ∂(G:Measure ℝ))*(∫ x,f x ∂(Q:Measure X)))) := by
    simp_rw [hRead]
    have h := ((ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hJoint g).const_mul (a:ℂ)
    have hE : (∫ p,g p ∂(G.prod Q:Measure (ℝ×X)))=
        (∫ s,χ s ∂(G:Measure ℝ))*(∫ x,f x ∂(Q:Measure X)) :=
      integral_prod_mul χ f
    simpa only [hE,mul_assoc] using h
  let A n (x : Ω n) := |w n x-a|
  let E n (x : Ω n) := ‖χ (φ n x)-χ (θ n x)‖
  have hI (n : ℕ) : Measurable (I n) :=
    ((Complex.continuous_ofReal.measurable.comp (hw n)).mul (hχ.measurable.comp (hφ n))).mul
      (f.continuous.measurable.comp (hY n))
  have hJM (n : ℕ) : Measurable (J n) :=
    ((hχ.measurable.comp (hθ n)).const_mul _).mul (f.continuous.measurable.comp (hY n))
  have hD (n : ℕ) (x : Ω n) : ‖I n x-J n x‖≤‖f‖*(A n x+|a| * E n x) := by
    have hEq : I n x-J n x=
        (((w n x-a:ℝ):ℂ)*χ (φ n x)+(a:ℂ)*(χ (φ n x)-χ (θ n x)))*f (Y n x) := by
      dsimp only [I,J]
      push_cast
      ring
    rw [hEq,norm_mul]
    have h := norm_add_le (((w n x-a:ℝ):ℂ)*χ (φ n x)) ((a:ℂ)*(χ (φ n x)-χ (θ n x)))
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,χ,norm_compactPhaseCharacter,mul_one] at h
    exact (mul_le_mul h (f.norm_coe_le_norm _) (norm_nonneg _) (by positivity)).trans_eq
      (by dsimp only [A,E,χ]; ring)
  have hLimit : Tendsto (fun n ↦ ‖(∫ x,I n x ∂μ n)-(∫ x,J n x ∂μ n)‖) atTop (𝓝 0) := by
    have h := (hAmp.add (hPhase.const_mul |a|)).const_mul ‖f‖
    simp only [mul_zero,add_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h
    filter_upwards [hW] with n hn
    have hIA : Integrable (A n) (μ n) := (hn.sub (integrable_const a)).abs
    have hIE : Integrable (E n) (μ n) := integrable_norm_compactPhaseCharacter_sub _ _ (hφ n) (hθ n)
    have hL : Integrable (I n) (μ n) := by
      refine (hn.norm.const_mul ‖f‖).mono' (hI n).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      simp only [I,norm_mul,Complex.norm_real,χ,norm_compactPhaseCharacter,mul_one]
      exact (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)).trans_eq (mul_comm _ _)
    have hR : Integrable (J n) (μ n) := by
      refine (integrable_const (|a| * ‖f‖)).mono' (hJM n).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      simp only [J,norm_mul,Complex.norm_real,Real.norm_eq_abs,χ,norm_compactPhaseCharacter,mul_one]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (abs_nonneg _)
    have hMaj : Integrable (fun x ↦ ‖f‖*(A n x+|a| * E n x)) (μ n) :=
      (hIA.add (hIE.const_mul _)).const_mul _
    calc
      _ = ‖∫ x,I n x-J n x ∂μ n‖ := by rw [integral_sub hL hR]
      _ ≤ ∫ x,‖I n x-J n x‖ ∂μ n := norm_integral_le_integral_norm _
      _ ≤ ∫ x,‖f‖*(A n x+|a| * E n x) ∂μ n := integral_mono (hL.sub hR).norm hMaj (hD n)
      _ = _ := by rw [integral_const_mul,integral_add hIA (hIE.const_mul _),integral_const_mul]
  change Tendsto (fun n ↦ ∫ x,I n x ∂μ n) atTop _
  refine tendsto_of_tendsto_of_dist hJ (hLimit.congr fun n ↦ ?_)
  rw [dist_eq_norm]
  exact norm_sub_rev _ _

end NHBandPoisson
