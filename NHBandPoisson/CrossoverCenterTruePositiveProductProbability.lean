module

public import NHBandPoisson.CrossoverPositiveFrameContiguity
public import NHBandPoisson.CrossoverProductNullEventTransfer

/-! The exact positive tangent measure preserves null limits of joint
events with an independent probability mark at the center. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

local notation "U[" k "," l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)

set_option maxHeartbeats 8000000 in
theorem tendsto_crossoverCenterNormalizedTrueTangent_prod_event_zero
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (ν : ∀ n,Measure (Ω n))
    [∀ n,IsProbabilityMeasure (ν n)]
    (k : ℕ) (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hW : ∀ n,0<W n)
    (hWidth : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    (hFin : ∀ n,ginibreFrameQuadraticTangentMeasure k (l n) 0 (W n) univ<⊤)
    (E : ∀ n,Set (Ω n×U[k,l n])) (hE : ∀ n,MeasurableSet (E n)) :
    let P n : Measure U[k,l n] := (crossoverQuadraticFrameArrayMeasure k (l n) 0 (W n) (hFin n)).normalize
    let Q n := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0
    Tendsto (fun n ↦ ((ν n).prod (P n)) (E n)) atTop (𝓝 0) →
    Tendsto (fun n ↦ ((ν n).prod (Q n)) (E n)) atTop (𝓝 0) := by
  intro P Q hSmall
  let T n := ginibreFrameTrueTangentMeasure k (l n) (W n) 0
  obtain ⟨m,hm,hMass⟩ := exists_tendsto_ginibreFrameTrueTangentMeasure_univ k (fun _ ↦ 0)
    (q₀:=0) (δ:=1) le_rfl zero_lt_one le_rfl (fun _ ↦ le_rfl) (fun _ ↦ by norm_num)
    tendsto_const_nhds l W hl hW hWidth hτ hRatio
  let p n : Prop := 0<T n univ ∧ T n univ<⊤
  have hp : ∀ᶠ n in atTop,p n := by
    filter_upwards [hMass.eventually_const_lt (ENNReal.ofReal_pos.mpr hm),
      hMass.eventually_lt_const ENNReal.ofReal_lt_top] with n h₀ h₁
    exact ⟨h₀,h₁⟩
  classical
  let Q' n := if p n then Q n else P n
  let : ∀ n,IsProbabilityMeasure (P n) := fun n ↦ inferInstanceAs
    (IsProbabilityMeasure ((crossoverQuadraticFrameArrayMeasure k (l n) 0 (W n) (hFin n)).normalize : Measure U[k,l n]))
  let : ∀ n,IsProbabilityMeasure (Q' n) := by
    intro n
    by_cases h : p n
    · simp only [Q',h,ite_true]
      exact isProbabilityMeasure_ginibreFrameNormalizedTrueTangentMeasure h.1.ne' h.2.ne
    · simp only [Q',h,ite_false]
      infer_instance
  let : ∀ n,SFinite (P n) := fun n ↦ inferInstance
  let : ∀ n,SFinite (Q' n) := fun n ↦ inferInstance
  have hTransfer (A : ∀ n,Set U[k,l n]) (hA : Tendsto (fun n ↦ P n (A n)) atTop (𝓝 0)) :
      Tendsto (fun n ↦ Q' n (A n)) atTop (𝓝 0) := by
    have hA' : Tendsto (fun n ↦ (P n).real (A n)) atTop (𝓝 0) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hA
    have h := tendsto_ginibreFrameNormalizedTrueTangentMeasure_of_quadratic_null k (fun _ ↦ 0)
      (q₀:=0) (δ:=1) le_rfl zero_lt_one le_rfl (fun _ ↦ le_rfl) (fun _ ↦ by norm_num)
      tendsto_const_nhds l W hl hW hWidth hτ hRatio hFin A hA'
    refine h.congr' (hp.mono fun n hn ↦ ?_)
    simp only [Q',hn,ite_true,Q]
  have h := tendsto_prod_apply_zero_of_marginal_event_transfer ν P Q'
    (.of_forall fun n ↦ le_of_eq (measure_univ (μ:=Q' n))) hTransfer E hE hSmall
  refine h.congr' (hp.mono fun n hn ↦ ?_)
  simp only [Q',hn,ite_true]

end NHBandPoisson
