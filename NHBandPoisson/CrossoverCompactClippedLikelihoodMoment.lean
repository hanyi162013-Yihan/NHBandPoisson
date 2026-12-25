module

public import NHBandPoisson.CrossoverCompactChartLikelihoodEnvelope
public import NHBandPoisson.CrossoverCompactLikelihoodMoments
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The compact likelihood envelope yields a uniform second moment
for the real exponential weight on the fixed chart cutoff. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Matrix.Norms.Operator Topology

namespace NHBandPoisson

theorem integrable_and_integral_sq_crossoverCompactClippedExp_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Z : Ω→ℝ) (hZ : Measurable Z)
    (A : Set Ω) (hA : MeasurableSet A) {C : ℝ} (hC : 0≤C)
    (hExp : (∫⁻ x,ENNReal.ofReal (Real.exp (2*|A.indicator Z x|)) ∂μ)≤ENNReal.ofReal C) :
    let w := A.indicator (Real.exp ∘ Z)
    Integrable (fun x ↦ (w x)^2) μ ∧ (∫ x,(w x)^2 ∂μ)≤C := by
  intro w
  have hw : Measurable w := hZ.exp.indicator hA
  have hPoint (x : Ω) : (w x)^2≤Real.exp (2*|A.indicator Z x|) := by
    by_cases hx : x∈A
    · simp only [w,Set.indicator_of_mem hx,Function.comp_apply,← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
    · simp only [w,Set.indicator_of_notMem hx,zero_pow (by decide : (2:ℕ)≠0),
        abs_zero,mul_zero,Real.exp_zero,zero_le_one]
  have hBound : (∫⁻ x,ENNReal.ofReal ((w x)^2) ∂μ)≤ENNReal.ofReal C :=
    (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hPoint x)).trans hExp
  have hFinite : HasFiniteIntegral (fun x ↦ (w x)^2) μ := by
    unfold HasFiniteIntegral
    simp only [Real.enorm_eq_ofReal (sq_nonneg _)]
    exact hBound.trans_lt ENNReal.ofReal_lt_top
  have hI : Integrable (fun x ↦ (w x)^2) μ := ⟨(hw.pow_const 2).aestronglyMeasurable,hFinite⟩
  refine ⟨hI,(ENNReal.ofReal_le_ofReal_iff hC).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact hBound

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "," l "]" => (Fin (l+1)×(Fin k×Fin k)→ℝ)

set_option maxHeartbeats 10500000 in
theorem exists_eventually_integral_sq_crossoverCompactChartLikelihood_le
    (k : ℕ) (hk : 0<k) {T S qMax m A ε : ℝ} (hT : 0<T) (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1)
    (hm₀ : 0≤m) (hm : m<1) (hA : 0<A) (hε : 0<ε)
    (l : ℕ→ℕ) (t W q : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0)) (hW : ∀ n,0<W n)
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) (hl : Tendsto l atTop atTop)
    (hWidth : Tendsto (fun n ↦ W n*t n) atTop (𝓝 S))
    (hHeatScale : ∀ n,W n*(1-q n)/3=(2*t n)⁻¹) (hRange : ∀ n,q n∈Icc (0:ℝ) qMax)
    (ζ : G[k]→M[k]) (hζ : Measurable ζ) (hHerm : ∀ u,(ζ u).IsHermitian)
    (hLog : ∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
      ginibreMatrixExponential (Complex.I • ζ u)=u.val)
    (X : ∀ n,(Fin (l n+1)→G[k])→V[k,l n]) (hX : ∀ n,Measurable (X n))
    (hTr : ∀ n (u : Fin (l n+1)→G[k]),
      let p := (finRotate (l n+1)).symm
      let a := ginibreAngularIncrementWeight (q n)
      ginibreCyclicCoordinateTransfer p a (1-a) (X n u)=ginibreCyclicCoordinateEncode (ζ ∘ u))
    (hMem : ∀ n (u : Fin (l n+1)→G[k]) i,
      ‖ginibreCyclicCoordinateMatrix (X n u) i‖≤
        A*ginibreGeometricMemory (finRotate (l n+1)).symm m (fun j ↦ ‖ζ (u j)‖) i) :
    ∃ ε₀ C : ℝ,0<ε₀ ∧ ε₀≤ε ∧ 0<C ∧
      ∀ ε' : ℝ,0<ε' → ε'≤ε₀ →
      let ν n := ginibreSpectralHeatBridge k (t n) (l n)
      let D n : Set (Fin (l n+1)→G[k]) := {u | ∀ i,ginibreAngularStepEnergy (u i)<ε'}
      let Z n (u : Fin (l n+1)→G[k]) := crossoverCompactChartLogAmplitude (t n) (W n) (q n) (X n u) (ζ ∘ u) u
      (∀ n,MeasurableSet (D n)) ∧
      (∀ᶠ n in atTop,Integrable (fun u ↦ ((D n).indicator (Real.exp ∘ Z n) u)^2) (ν n) ∧
        (∫ u,((D n).indicator (Real.exp ∘ Z n) u)^2 ∂ν n)≤C) := by
  obtain ⟨t₀,δ,K,ht₀',hδ,hδε,hK,hEnvelope⟩ :=
    exists_crossoverCompactChartLogAmplitude_envelope hk hqMax₀ hqMax₁ hm₀ hm hA hε ζ hHerm hLog
  obtain ⟨s,δ',C,hs,hδ',hC,hMoment⟩ := exists_crossoverCompactBridge_absoluteLikelihood_le
    k hk (TMin:=T/2) (TMax:=T+1) (half_pos hT) (by linarith) (A:=S+1) hK (show 0<(2:ℝ) by norm_num)
  refine ⟨min δ δ',C,lt_min hδ hδ',(min_le_left _ _).trans hδε,hC,?_⟩
  intro ε' hε' hε₀ ν D Z
  have hD (n : ℕ) : MeasurableSet (D n) := by
    rw [show D n=⋂ i : Fin (l n+1), {u : Fin (l n+1)→G[k] | ginibreAngularStepEnergy (u i)<ε'} by
      ext u
      simp only [D,Set.mem_ofPred_eq,Set.mem_iInter]]
    refine MeasurableSet.iInter fun i ↦ ?_
    exact measurableSet_lt (measurable_ginibreAngularStepEnergy.comp (measurable_pi_apply i)) measurable_const
  refine ⟨hD,?_⟩
  filter_upwards [ht₀.eventually_le_const ht₀',ht₀.eventually_le_const hs,hl.eventually_ge_atTop 1,
    hTime.eventually_const_le (show T/2<T by linarith),hTime.eventually_le_const (show T<T+1 by linarith),
    hWidth.eventually_le_const (show S<S+1 by linarith)] with n htn hsn hn hLo hHi hWt
  have hZ : Measurable (Z n) := measurable_crossoverCompactChartLogAmplitude_comp (t n) (W n) (q n)
    (X n) (fun u ↦ ζ ∘ u) id (hX n)
    (measurable_pi_iff.mpr fun i ↦ hζ.comp (measurable_pi_apply i)) measurable_id (hTr n)
  apply integrable_and_integral_sq_crossoverCompactClippedExp_le (ν n) (Z n) hZ (D n) (hD n) hC.le
  refine hMoment (t n) (W n) (ht n) hsn (hW n) hWt (l n) hn hLo hHi ε'
    (hε₀.trans (min_le_right _ _)) ((D n).indicator (Z n)) ?_ ?_
  · intro u hu
    rw [Set.indicator_of_mem (show u∈D n from hu)]
    exact (hEnvelope (l n) (ht n) htn (hW n).le (hRange n) (hHeatScale n) (X n u) u
      (fun i ↦ (hu i).trans_le (hε₀.trans (min_le_left _ _))) (hTr n u) (hMem n u)).2.2
  · intro u hu
    exact Set.indicator_of_notMem (fun h ↦
      let ⟨i,hi⟩ := hu
      (not_lt_of_ge hi) (h i)) _

end NHBandPoisson
