module

public import NHBandPoisson.WeakProbabilityCouplingTail
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! Approximate product limits imply a product limit for the
full pair when one coordinate is retained exactly and the
other has vanishing coupling error. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 2300000 in
theorem tendsto_probabilityMeasure_map_prod_of_approximate_product
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E F : Type*} [MetricSpace E] [MetricSpace F] [MeasurableSpace E] [MeasurableSpace F]
    [BorelSpace E] [BorelSpace F] [SecondCountableTopology E] [SecondCountableTopology F]
    [Nonempty E] [Nonempty F]
    (ν : (n : ℕ) → ProbabilityMeasure (Ω n))
    (X : (n : ℕ) → Ω n → E) (Y : ℕ → (n : ℕ) → Ω n → E) (Z : (n : ℕ) → Ω n → F)
    (hX : ∀ n, Measurable (X n)) (hY : ∀ k n, Measurable (Y k n)) (hZ : ∀ n, Measurable (Z n))
    (P : ProbabilityMeasure E) (Pk : ℕ → ProbabilityMeasure E) (Q : ProbabilityMeasure F)
    (hMain : Tendsto (fun n ↦ (ν n).map (X n)) atTop (𝓝 P))
    (hModel : ∀ k, Tendsto (fun n ↦ (ν n).map (fun x ↦ (Y k n x,Z n x))) atTop (𝓝 ((Pk k).prod Q)))
    (D : ℕ → ℝ) (hD : Tendsto D atTop (𝓝 0))
    (hTail : ∀ k {ε : ℝ}, 0<ε → ∀ᶠ n in atTop,
      (ν n : Measure (Ω n)).real {x | ε<dist (Y k n x) (X n x)}≤D k/ε^2) :
    Tendsto (fun n ↦ (ν n).map (fun x ↦ (X n x,Z n x))) atTop (𝓝 (P.prod Q)) := by
  let A n := (ν n).map (fun x ↦ (X n x,Z n x))
  let B k n := (ν n).map (fun x ↦ (Y k n x,Z n x))
  let C k n := ((ν n).map (Y k n)).prod Q
  let G n := ((ν n).map (X n)).prod Q
  have hYLaw (k : ℕ) : Tendsto (fun n ↦ (ν n).map (Y k n)) atTop (𝓝 (Pk k)) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hModel k) continuous_fst
    rw [ProbabilityMeasure.map_fst_prod] at h
    refine h.congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_map measurable_fst ((hY k n).prodMk (hZ n))
  have hC (k : ℕ) : Tendsto (C k) atTop (𝓝 ((Pk k).prod Q)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp ((hYLaw k).prodMk_nhds tendsto_const_nhds)
  have hG : Tendsto G atTop (𝓝 (P.prod Q)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hMain.prodMk_nhds tendsto_const_nhds)
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨M,hM⟩ ⟨L,hLip⟩
  let p₀ : E × F := Classical.choice inferInstance
  have hM₀ : 0≤M := dist_nonneg.trans (hM p₀ p₀)
  let I (R : ProbabilityMeasure (E×F)) := ∫ y, f y ∂(R : Measure (E×F))
  have hTest {R : ℕ → ProbabilityMeasure (E×F)} {S : ProbabilityMeasure (E×F)}
      (h : Tendsto R atTop (𝓝 S)) : Tendsto (I ∘ R) atTop (𝓝 (I S)) :=
    tendsto_iff_forall_lipschitz_integral_tendsto.mp h f ⟨M,hM⟩ ⟨L,hLip⟩
  change Tendsto (I ∘ A) atTop (𝓝 (I (P.prod Q)))
  apply Metric.tendsto_nhds.mpr
  intro t ht
  let ε := t/(8*((L:ℝ)+1))
  have hε : 0<ε := by unfold ε; positivity
  have hLε : (L:ℝ)*ε≤t/8 := by
    calc
      _ ≤ ((L:ℝ)+1)*ε := by gcongr; linarith
      _ = t/8 := by unfold ε; field_simp
  have hMd := (hD.div_const (ε^2)).const_mul M
  simp only [zero_div,mul_zero] at hMd
  obtain ⟨k,hk⟩ := (hMd.eventually_lt_const (show (0:ℝ)<t/8 by positivity)).exists
  have hBC := (hTest (hModel k)).dist (hTest (hC k))
  simp only [dist_self] at hBC
  filter_upwards [hTail k hε,hBC.eventually_lt_const (show (0:ℝ)<t/4 by positivity),
    Metric.tendsto_nhds.mp (hTest hG) (t/4) (by positivity)] with n hn hMid hEnd
  let S := {x : Ω n | ε<dist (Y k n x) (X n x)}
  have hS₁ : {x : Ω n | ε<dist (Y k n x,Z n x) (X n x,Z n x)}=S := by
    ext x
    simp only [mem_ofPred_eq,S,Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
  have hAB : dist (I (A n)) (I (B k n))<t/4 := by
    rw [dist_comm]
    have h := dist_integral_map_le_of_lipschitz_coupling_tail (ν n) ((hY k n).prodMk (hZ n))
      ((hX n).prodMk (hZ n)) f hM hLip hε.le
    rw [hS₁] at h
    change dist (I (B k n)) (I (A n))≤_ at h
    have he : M*(ν n : Measure (Ω n)).real S≤M*(D k/ε^2) := mul_le_mul_of_nonneg_left hn hM₀
    linarith only [h,he,hLε,hk]
  let U := Prod.map (Y k n) (id : F → F)
  let W := Prod.map (X n) (id : F → F)
  have hU : Measurable U := (hY k n).prodMap measurable_id
  have hW : Measurable W := (hX n).prodMap measurable_id
  have hId : Q.map id=Q := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_id]
  have hCeq : ((ν n).prod Q).map U=C k n := by
    rw [← ProbabilityMeasure.map_prod_map _ _ (hY k n) measurable_id,hId]
  have hGeq : ((ν n).prod Q).map W=G n := by
    rw [← ProbabilityMeasure.map_prod_map _ _ (hX n) measurable_id,hId]
  have hT : {x : Ω n × F | ε<dist (U x) (W x)}=S×ˢ univ := by
    ext x
    simp only [mem_ofPred_eq,mem_prod,mem_univ,and_true,S]
    change ε<dist (Y k n x.1,x.2) (X n x.1,x.2) ↔ ε<dist (Y k n x.1) (X n x.1)
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
  have hCG : dist (I (C k n)) (I (G n))<t/4 := by
    have h := dist_integral_map_le_of_lipschitz_coupling_tail ((ν n).prod Q) hU hW f hM hLip hε.le
    rw [hCeq,hGeq,hT] at h
    change dist (I (C k n)) (I (G n))≤(L:ℝ)*ε+
      M*((ν n : Measure (Ω n)).prod (Q : Measure F)).real (S×ˢ univ) at h
    rw [measureReal_prod_prod,probReal_univ,mul_one] at h
    have he : M*(ν n : Measure (Ω n)).real S≤M*(D k/ε^2) := mul_le_mul_of_nonneg_left hn hM₀
    linarith only [h,he,hLε,hk]
  have h₁ := dist_triangle (I (A n)) (I (B k n)) (I (P.prod Q))
  have h₂ := dist_triangle (I (B k n)) (I (C k n)) (I (P.prod Q))
  have h₃ := dist_triangle (I (C k n)) (I (G n)) (I (P.prod Q))
  change dist (I (A n)) (I (P.prod Q))<t
  change dist (I (B k n)) (I (C k n))<t/4 at hMid
  change dist (I (G n)) (I (P.prod Q))<t/4 at hEnd
  linarith only [h₁,h₂,h₃,hAB,hMid,hCG,hEnd]

end NHBandPoisson
