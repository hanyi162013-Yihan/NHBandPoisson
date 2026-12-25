module

public import NHBandPoisson.CrossoverBlockEulerMovingMesh
public import NHBandPoisson.CrossoverArcVaryingWeakTests

/-! The full matrix path response is a continuous test on the two
coefficient fields. Testing it with a bounded function allows joint weak
convergence of random frame and unitary paths. -/

@[expose] public noncomputable section

open Matrix Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology BoundedContinuousFunction

namespace NHBandPoisson

variable {r : ℕ} [NeZero r]
local notation "M" => Matrix (Fin r) (Fin r) ℂ
local notation "PC" => C(unitInterval,M)
local notation "proj" => Set.projIcc (0:ℝ) 1 zero_le_one

omit [NeZero r] in
theorem exists_crossoverBlockEulerResponse (C : PC) :
    ∃ Φ : ℝ→M, Continuous Φ ∧
      ∀ t∈unitInterval,Φ t=1+(∫ s in (0:ℝ)..t,C (proj s)*Φ s) := by
  let A := C ∘ proj
  have hA : Continuous A := C.continuous.comp continuous_projIcc
  obtain ⟨Φ,h₀,hD⟩ := exists_crossoverLinearODE A hA.continuousOn (1:M)
  let Ψ := Φ ∘ Subtype.val ∘ proj
  have hC : ContinuousOn Φ unitInterval := fun x hx ↦ (hD x hx).continuousWithinAt
  refine ⟨Ψ, (continuousOn_iff_continuous_domRestrict.mp hC).comp continuous_projIcc, ?_⟩
  intro t ht
  have hP (s : ℝ) (hs : s∈unitInterval) : Ψ s=Φ s := by
    change Φ (proj s).val=Φ s
    rw [projIcc_of_mem zero_le_one hs]
  have hSub : Icc (0:ℝ) t ⊆ unitInterval := Icc_subset_Icc_right ht.2
  have hF := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 (hC.mono hSub)
    (fun x hx ↦ ((hD x (hSub (mem_Icc_of_Ioo hx))).hasDerivAt
      (Icc_mem_nhds hx.1 (hx.2.trans_le ht.2))).hasDerivWithinAt)
    (((hA.continuousOn.mul hC).mono hSub).intervalIntegrable_of_Icc ht.1)
  have hI : (∫ s in (0:ℝ)..t,A s*Φ s)=(∫ s in (0:ℝ)..t,A s*Ψ s) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    exact fun s hs ↦ congrArg (A s * ·) (hP s (hSub hs)).symm
  rw [hI,h₀] at hF
  change Ψ t=1+(∫ s in (0:ℝ)..t,A s*Ψ s)
  rw [hP _ ht,hF]
  abel

def crossoverBlockEulerResponseDeterminant (C E : PC) : ℂ :=
  (∫ s in (0:ℝ)..1,E (proj s)*(exists_crossoverBlockEulerResponse C).choose s).det

theorem tendsto_crossoverBlockEulerSampledDeterminant_response
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop) (x : ℕ→PC×PC) (p : PC×PC)
    (hx : Tendsto x atTop (𝓝 p)) :
    Tendsto (fun n ↦ crossoverBlockEulerSampledDeterminant (L n) (x n).1 (x n).2) atTop
      (𝓝 (crossoverBlockEulerResponseDeterminant p.1 p.2)) :=
  tendsto_crossoverBlockEulerSampledDeterminant_varyingPath L hL x p hx _
    (exists_crossoverBlockEulerResponse p.1).choose_spec.1
    (exists_crossoverBlockEulerResponse p.1).choose_spec.2

theorem crossoverBlockEulerResponseDeterminant_eq_integral (C E : PC) (Φ : ℝ→M)
    (hΦc : Continuous Φ)
    (hΦ : ∀ t∈unitInterval,Φ t=1+(∫ s in (0:ℝ)..t,C (proj s)*Φ s)) :
    crossoverBlockEulerResponseDeterminant C E=(∫ s in (0:ℝ)..1,E (proj s)*Φ s).det := by
  exact tendsto_nhds_unique
    (tendsto_crossoverBlockEulerSampledDeterminant_response id tendsto_id
      (fun _ ↦ (C,E)) (C,E) tendsto_const_nhds)
    (tendsto_crossoverBlockEulerSampledDeterminant_varyingPath id tendsto_id
      (fun _ ↦ (C,E)) (C,E) tendsto_const_nhds Φ hΦc hΦ)

theorem continuous_crossoverBlockEulerResponseDeterminant :
    Continuous (fun p : PC×PC ↦ crossoverBlockEulerResponseDeterminant p.1 p.2) := by
  apply continuous_iff_seqContinuous.mpr
  intro x p hx
  let f (n : ℕ) (p : PC×PC) := crossoverBlockEulerSampledDeterminant n p.1 p.2
  let g (p : PC×PC) := crossoverBlockEulerResponseDeterminant p.1 p.2
  have hNear (n : ℕ) : ∃ m≥n, dist (f m (x n)) (g (x n))<1/(n+1:ℝ) := by
    have hF := tendsto_crossoverBlockEulerSampledDeterminant_response id tendsto_id
      (fun _ ↦ x n) (x n) tendsto_const_nhds
    obtain ⟨m,hm⟩ := ((Metric.tendsto_atTop.mp hF) _ (by positivity : 0<1/(n+1:ℝ)))
    exact ⟨max n m,le_max_left _ _,hm _ (le_max_right _ _)⟩
  choose a ha haErr using hNear
  have haTop : Tendsto a atTop atTop := tendsto_atTop_mono ha tendsto_id
  have hF := tendsto_crossoverBlockEulerSampledDeterminant_response a haTop x p hx
  have hNear₀ : Tendsto (fun n ↦ dist (f (a n) (x n)) (g (x n))) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (haErr n).le)
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_dist hF (by simpa only [Function.comp_def,f,g] using hNear₀)

theorem tendsto_integral_crossoverBlockEulerSampledDeterminant_test {X : Type*}
    [MetricSpace X] [SecondCountableTopology X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    {μ : ℕ→ProbabilityMeasure X} {μ₀ : ProbabilityMeasure X} (hμ : Tendsto μ atTop (𝓝 μ₀))
    (lift : X→PC×PC) (hLift : Continuous lift) (ψ : ℂ→ᵇℂ) :
    Tendsto (fun n ↦ ∫ x,ψ (crossoverBlockEulerSampledDeterminant (L n) (lift x).1 (lift x).2)
      ∂(μ n:Measure X)) atTop
      (𝓝 (∫ x,ψ (crossoverBlockEulerResponseDeterminant (lift x).1 (lift x).2) ∂(μ₀:Measure X))) := by
  let g := ψ.compContinuous ⟨_,continuous_crossoverBlockEulerResponseDeterminant.comp hLift⟩
  let F (n : ℕ) (x : X) := ψ (crossoverBlockEulerSampledDeterminant (L n) (lift x).1 (lift x).2)
  have hF (n : ℕ) : Continuous (F n) :=
    ψ.continuous.comp ((continuous_crossoverBlockEulerSampledDeterminant (L n)).comp hLift)
  refine tendsto_integral_crossoverArc_varyingWeakTests hμ g F (fun n ↦ (hF n).measurable)
    (norm_nonneg ψ) (fun _ _ ↦ ψ.norm_coe_le_norm _) ?_
  intro K hK ε hε
  apply eventually_crossoverArc_uniformOn_compact_of_moving_paths g.continuous _ hK hε
  intro a x x₀ ha hx
  exact (ψ.continuous.tendsto _).comp <|
    tendsto_crossoverBlockEulerSampledDeterminant_response (L ∘ a) (hL.comp ha) (lift ∘ x)
      (lift x₀) ((hLift.tendsto x₀).comp hx)

end NHBandPoisson
