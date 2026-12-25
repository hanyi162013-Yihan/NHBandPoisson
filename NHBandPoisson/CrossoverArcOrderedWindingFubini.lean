module

public import NHBandPoisson.CrossoverArcOrderedBridgeWinding
public import NHBandPoisson.CrossoverGaussianWindingSum

/-! Absolute integrability allows the chronological integration,
Gaussian expectation and signed winding sum to be exchanged. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "V[" n "]" => (Fin (2*n)→ℝ)

def crossoverArcOrderedMarkedWindingWord {n : ℕ} (T : ℝ) (m : ℤ) (reverse : Bool)
    (mark : V[n]→ℂ) (u : V[n]×(P×P)) : ℂ :=
  mark u.1*((-1:ℂ)^m*crossoverArcOrderedBridgeWindingWord T m reverse u.1 u.2)

theorem integrable_and_integral_norm_crossoverArcOrderedMarkedWindingWord {n : ℕ} {T : ℝ}
    (hT : 0≤T) (m : ℤ) (reverse : Bool) (mark : V[n]→ℂ) (hm : Measurable mark)
    (hBound : ∀ t∈crossoverArcOrderedTimeSimplex (2*n) 0 1, ‖mark t‖≤1) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverBrownianBridgePathLaw T)
    let ν := (volume : Measure V[n]).restrict (crossoverArcOrderedTimeSimplex (2*n) 0 1)
    let G := crossoverArcOrderedMarkedWindingWord T m reverse mark
    Integrable G (ν.prod μ) ∧
      (∫ u, ‖G u‖ ∂ν.prod μ)≤ν.real univ*(Real.exp (T/8)*crossoverGaussianWindingWeight T m) := by
  intro μ ν G
  let S := crossoverArcOrderedTimeSimplex (2*n) 0 1
  have hS : MeasurableSet S := measurableSet_crossoverArcOrderedTimeSimplex _ _ _
  have hFinite : (volume : Measure V[n]) S < ∞ :=
    (measure_mono (crossoverArcOrderedTimeSimplex_subset_cube _ _ _)).trans_lt
      (isCompact_Icc.measure_lt_top)
  let : IsFiniteMeasure ν := ⟨by
    change (volume.restrict S) univ < ∞
    rwa [Measure.restrict_apply_univ]⟩
  let K := Real.exp (T/8)*crossoverGaussianWindingWeight T m
  have hG : StronglyMeasurable G :=
    ((hm.comp measurable_fst).mul
      ((continuous_crossoverArcOrderedBridgeWindingWord (n:=n) T m reverse).measurable.const_mul _)
      ).stronglyMeasurable
  have hSlice (t : V[n]) (ht : t∈S) :
      Integrable (fun f ↦ G (t,f)) μ ∧ (∫ f, ‖G (t,f)‖ ∂μ)≤K := by
    obtain ⟨hI,hN⟩ := integrable_and_integral_norm_crossoverArcOrderedBridgeWindingWord hT m reverse t ht
    have hEq (f : P×P) : G (t,f) =
        (mark t*(-1:ℂ)^m)*crossoverArcOrderedBridgeWindingWord T m reverse t f := by
      simp only [G,crossoverArcOrderedMarkedWindingWord,mul_assoc]
    simp_rw [hEq,norm_mul,norm_zpow,norm_neg,norm_one,one_zpow,mul_one]
    rw [integral_const_mul]
    have hK : Real.exp (T/8-2*Real.pi^2*(m:ℝ)^2/T)=K := by
      change _ = Real.exp (T/8)*Real.exp (-(2*Real.pi^2/T)*(m:ℝ)^2)
      rw [← Real.exp_add]
      congr 1
      ring
    exact ⟨hI.const_mul _, (mul_le_of_le_one_left
      (integral_nonneg fun _ ↦ norm_nonneg _) (hBound t ht)).trans (hN.trans_eq hK)⟩
  have hAE := (ae_restrict_mem (μ:=(volume:Measure V[n])) hS).mono (fun t ht ↦ hSlice t ht)
  have hNorm (t : V[n]) : 0≤∫ f, ‖G (t,f)‖ ∂μ := integral_nonneg (fun _ ↦ norm_nonneg _)
  have hKI : Integrable (fun _ : V[n] ↦ K) ν := integrable_const _
  have hNI : Integrable (fun t ↦ ∫ f, ‖G (t,f)‖ ∂μ) ν := by
    apply hKI.mono' (hG.norm.integral_prod_right' (ν:=μ)).aestronglyMeasurable
    filter_upwards [hAE] with t ht
    rw [Real.norm_of_nonneg (hNorm t)]
    exact ht.2
  have hGI : Integrable G (ν.prod μ) :=
    (integrable_prod_iff hG.aestronglyMeasurable).mpr ⟨hAE.mono fun _ h ↦ h.1,hNI⟩
  refine ⟨hGI,?_⟩
  rw [integral_prod _ hGI.norm]
  exact (integral_mono_ae hNI hKI (hAE.mono fun _ h ↦ h.2)).trans_eq
    (by rw [integral_const,smul_eq_mul])

theorem crossoverArcOrderedMarkedWindingWord_sum_integral_eq_heat {n : ℕ} {T : ℝ≥0}
    (hT : 0<T) (reverse : Bool) (mark : V[n]→ℂ) (hm : Measurable mark)
    (hBound : ∀ t∈crossoverArcOrderedTimeSimplex (2*n) 0 1, ‖mark t‖≤1) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverBrownianBridgePathLaw T)
    let ν := (volume : Measure V[n]).restrict (crossoverArcOrderedTimeSimplex (2*n) 0 1)
    (∑' m : ℤ, ∫ f, ∫ t,crossoverArcOrderedMarkedWindingWord T m reverse mark (t,f) ∂ν ∂μ) =
      ∫ t,mark t*(crossoverArcCircleHeatValue T⁻¹ (1/2+crossoverArcOrderedBridgeSpan reverse t):ℂ) ∂ν := by
  intro μ ν
  let G (m : ℤ) := crossoverArcOrderedMarkedWindingWord T m reverse mark
  let A (m : ℤ) (t : V[n]) := ∫ f,G m (t,f) ∂μ
  have hT' : 0<(T:ℝ) := by exact_mod_cast hT
  have hJ (m : ℤ) := integrable_and_integral_norm_crossoverArcOrderedMarkedWindingWord
    hT'.le m reverse mark hm hBound
  have hI (m : ℤ) : Integrable (A m) ν := (hJ m).1.integral_prod_left
  have hMaj (m : ℤ) :
      (∫ t, ‖A m t‖ ∂ν)≤ν.real univ*(Real.exp ((T:ℝ)/8)*crossoverGaussianWindingWeight T m) := by
    have hNormI := (hJ m).1.integral_norm_prod_left
    have hLe := integral_mono_ae (hI m).norm hNormI (.of_forall fun t ↦
      norm_integral_le_integral_norm (fun f ↦ G m (t,f)))
    rw [← integral_prod _ (hJ m).1.norm] at hLe
    exact hLe.trans (hJ m).2
  have hSummable : Summable (fun m : ℤ ↦ ∫ t, ‖A m t‖ ∂ν) :=
    (((summable_crossoverGaussianWindingWeight hT').mul_left
      (Real.exp ((T:ℝ)/8))).mul_left (ν.real univ)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hMaj
  have hSwap (m : ℤ) : (∫ f,∫ t,G m (t,f) ∂ν ∂μ)=∫ t,A m t ∂ν :=
    (integral_integral_swap (f:=fun t f ↦ G m (t,f)) (hJ m).1).symm
  change (∑' m : ℤ,∫ f,∫ t,G m (t,f) ∂ν ∂μ)=_
  simp_rw [hSwap]
  rw [integral_tsum_of_summable_integral_norm hI hSummable]
  apply integral_congr_ae
  exact .of_forall fun t ↦ by
    have hTerm (m : ℤ) : A m t=mark t*((-1:ℂ)^m*
        (∫ f,crossoverArcOrderedBridgeWindingWord T m reverse t f ∂μ)) := by
      simp only [A,G,crossoverArcOrderedMarkedWindingWord,integral_const_mul]
    simp_rw [hTerm,tsum_mul_left]
    rw [crossoverArcOrderedBridgeWindingWord_sum_eq_heat hT reverse t]

end NHBandPoisson
