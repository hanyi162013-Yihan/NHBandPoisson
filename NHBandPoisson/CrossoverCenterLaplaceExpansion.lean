module

public import NHBandPoisson.CrossoverCenterPointProcess
public import NHBandPoisson.FactorialWindowLimitExpansion
public import NHBandPoisson.PlanarVagueTranslation

/-! The planar law at the spectral center has the factorial Laplace
expansion of its continuous hierarchy. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped CompactlySupported Topology

namespace NHBandPoisson

private theorem configurationDifference_listProduct {X : Type*}
    (g : X→ℝ) (c : ℝ) (s t : List X) :
    configurationDifference (fun l ↦ c*(l.map g).prod) s t =
      c*((s.map (fun x ↦ g x-1)).prod)*((t.map g).prod) := by
  induction s generalizing c with
  | nil => simp [configurationDifference]
  | cons x xs ih =>
    have he : (fun l : List X ↦ c*((x::l).map g).prod-c*(l.map g).prod) =
        fun l ↦ (c*(g x-1))*(l.map g).prod := by
      funext l
      simp only [List.map_cons,List.prod_cons]
      ring
    unfold configurationDifference
    rw [he,ih,List.map_cons,List.prod_cons]
    ring

private theorem laplace_listConfiguration (f : PlanarLaplaceTest) (l : List ℂ) :
    (PlanarVagueMeasure.laplace (listConfiguration l) f:ℝ) =
      (l.map (fun z ↦ Real.exp (-f.val z))).prod := by
  change Real.exp (-PlanarVagueMeasure.testIntegral f.val (PlanarVagueMeasure.ofFinite l.get))=_
  rw [PlanarVagueMeasure.testIntegral_ofFinite,← Finset.sum_neg_distrib,Real.exp_sum]
  rw [← List.prod_ofFn]
  rw [show (List.ofFn (fun i ↦ Real.exp (-f.val (l.get i)))) =
      (List.ofFn l.get).map (fun z ↦ Real.exp (-f.val z)) by rw [List.map_ofFn]; rfl,
    List.ofFn_get]

private theorem configurationDifference_laplace (f : PlanarLaplaceTest) {j : ℕ} (x : Fin j→ℂ) :
    configurationDifference ((fun p ↦ (PlanarVagueMeasure.laplace p f:ℝ)) ∘ listConfiguration)
      (List.ofFn x) [] = ∏ i, (Real.exp (-f.val (x i))-1) := by
  simp_rw [comp_def,laplace_listConfiguration]
  have h := configurationDifference_listProduct (fun z ↦ Real.exp (-f.val z)) 1 (List.ofFn x) []
  simpa only [one_mul,List.map_nil,List.prod_nil,mul_one,List.map_ofFn,List.prod_ofFn,comp_apply] using h

def crossoverCenterLaplaceCoefficient {τ : ℝ} (hτ : 0<τ) (f : PlanarLaplaceTest) (j : ℕ) : ℝ :=
  if j=0 then 1 else
    (∫ x : Fin j→ℂ,(∏ i, (Real.exp (-f.val (x i))-1))*
      crossoverCenterWindowCanonicalDensityFamily hτ j x)/j.factorial

private theorem windowFactorialCoefficient_crossoverCenterLaplace_eq
    {τ : ℝ} (hτ : 0<τ) (f : PlanarLaplaceTest)
    {B : Set ℂ} (hSupport : Function.support f.val⊆B) (j : ℕ) :
    windowFactorialCoefficient (volume.restrict B) (crossoverCenterWindowCanonicalDensityFamily hτ)
      (fun p ↦ (PlanarVagueMeasure.laplace p f:ℝ)) j = crossoverCenterLaplaceCoefficient hτ f j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [windowFactorialCoefficient,crossoverCenterLaplaceCoefficient,laplace_listConfiguration]
  simp only [windowFactorialCoefficient,crossoverCenterLaplaceCoefficient,ite_eq_right hj.ne']
  simp_rw [configurationDifference_laplace f]
  rw [windowTupleMeasure_restrict_volume]
  congr 1
  change (∫ x in windowTupleSet B j,(∏ i, (Real.exp (-f.val (x i))-1))*
    crossoverCenterWindowCanonicalDensityFamily hτ j x) = _
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  obtain ⟨i,hi⟩ : ∃ i, x i∉B := by
    by_contra! h
    exact hx (fun i _ ↦ h i)
  have hZero : f.val (x i)=0 := notMem_support.mp (fun h ↦ hi (hSupport h))
  have hProd : (∏ t, (Real.exp (-f.val (x t))-1))=0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [hZero,neg_zero,Real.exp_zero,sub_self]
  rw [hProd,zero_mul]

theorem IsCrossoverCenterPointProcess.tendsto_windowFactorialExpansion {τ : ℝ} (hτ : 0<τ)
    {ν : ProbabilityMeasure PlanarVagueMeasure} (hν : IsCrossoverCenterPointProcess τ ν)
    {B : Set ℂ} (hB : MeasurableSet B) (hBound : Bornology.IsBounded B)
    {f : PlanarVagueMeasure→ℝ} (hf : Measurable f) (hf₀ : ∀ p,0≤f p ∧ f p≤1) :
    Tendsto (fun m : ℕ ↦ ∑ j∈Finset.range m,windowFactorialCoefficient (volume.restrict B)
      (crossoverCenterWindowCanonicalDensityFamily hτ) f j)
      atTop (𝓝 (∫ p,f p ∂(ν:Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B))) := by
  obtain ⟨L,hL,hRatio⟩ := crossoverCenterCanonicalLimit_aspectSchedule 0 hτ
  let l n := 1+L n
  let μ n := bandWindowStateLaw (matrixLaw (1+n) (l n+1)) (Real.sqrt ((l n+1:ℝ)*(1+n:ℕ))) 0 B
  let : ∀ n,IsProbabilityMeasure (μ n) := fun n ↦
    bandWindowStateLaw_isProbabilityMeasure _ _ _ hB
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun _ ↦ Nat.le_add_left _ _) hL
  have hA : Tendsto (fun n ↦ (l n+1:ℝ)/(((1+id n:ℕ):ℝ))) atTop (𝓝 τ) := by
    simpa only [l,Nat.cast_add,Nat.cast_one,Nat.zero_add,id_eq] using hRatio
  let U (p : PlanarVagueMeasure) := p.restrict B
  have hTv : Tendsto (fun n ↦ tvDist ((μ n).map FinitePlanarPoisson.configuration)
      ((ν:Measure PlanarVagueMeasure).map U)) atTop (𝓝 0) := by
    simpa only [crossoverCenterSpectralLaw_map_restrict _ _ hB,id_eq] using
      (hν l id hl tendsto_id hA).2 hB hBound
  obtain ⟨hR,hS,hL1,C,hC⟩ := crossoverCenterWindowFactorialData l id hl tendsto_id hτ hA hB hBound
  have hObs := tendsto_integral_of_tvDist_tendsto_zero (fun n ↦ (μ n).map FinitePlanarPoisson.configuration)
    ((ν:Measure PlanarVagueMeasure).map U) hTv hf
    (fun p ↦ (abs_of_nonneg (hf₀ p).1).trans_le (hf₀ p).2)
  simp_rw [integral_map FinitePlanarPoisson.continuous_configuration.measurable.aemeasurable
    hf.aestronglyMeasurable] at hObs
  exact NHBandPoisson.tendsto_windowFactorialExpansion (volume.restrict B) μ
    (fun n ↦ crossoverCenterWindowFiniteDensityFamily (l n) (1+n))
    (crossoverCenterWindowCanonicalDensityFamily hτ) hR hS hL1 (fun n ↦ (hC n).1) (fun n ↦ (hC n).2)
    hf hf₀ hObs

theorem IsCrossoverCenterPointProcess.tendsto_laplaceExpansion {τ : ℝ} (hτ : 0<τ)
    {ν : ProbabilityMeasure PlanarVagueMeasure} (hν : IsCrossoverCenterPointProcess τ ν) (f : PlanarLaplaceTest) :
    Tendsto (fun m : ℕ ↦ ∑ j∈Finset.range m,crossoverCenterLaplaceCoefficient hτ f j)
      atTop (𝓝 (∫ p,(PlanarVagueMeasure.laplace p f:ℝ) ∂ν)) := by
  let B := tsupport f.val
  let G (p : PlanarVagueMeasure) := (PlanarVagueMeasure.laplace p f:ℝ)
  have hG : Measurable G := continuous_subtype_val.comp ((continuous_apply f).comp
    PlanarVagueMeasure.continuous_laplace) |>.measurable
  have hB : MeasurableSet B := isClosed_closure.measurableSet
  have hBbd : Bornology.IsBounded B := f.val.hasCompactSupport.isBounded
  have hSupport : Function.support f.val⊆B := subset_tsupport _
  have h := hν.tendsto_windowFactorialExpansion hτ hB hBbd hG fun p ↦ (PlanarVagueMeasure.laplace p f).property
  have hIe (p : PlanarVagueMeasure) : G (p.restrict B)=G p := by
    have ht : PlanarVagueMeasure.testIntegral f.val (p.restrict B)=PlanarVagueMeasure.testIntegral f.val p := by
      change (∫ z,f.val z ∂p.measure.restrict B)=∫ z,f.val z ∂p.measure
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      exact fun z hz ↦ notMem_support.mp (fun hs ↦ hz (hSupport hs))
    exact congrArg (fun x : ℝ ↦ Real.exp (-x)) ht
  rw [integral_map (PlanarVagueMeasure.measurable_restrict hB).aemeasurable hG.aestronglyMeasurable] at h
  change Tendsto _ atTop (𝓝 (∫ p : PlanarVagueMeasure,G (p.restrict B) ∂(ν:Measure PlanarVagueMeasure))) at h
  rw [integral_congr_ae (.of_forall hIe)] at h
  exact h.congr fun m ↦ Finset.sum_congr rfl fun j _ ↦
    windowFactorialCoefficient_crossoverCenterLaplace_eq hτ f hSupport j

end NHBandPoisson
