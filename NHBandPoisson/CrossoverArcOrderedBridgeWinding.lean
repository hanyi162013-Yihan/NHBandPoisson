module

public import NHBandPoisson.CrossoverArcOrderedAlternatingPairs
public import NHBandPoisson.CrossoverArcBridgeWordIntegrability
public import Mathlib.Topology.Order.ProjIcc

/-! The chronological bridge product has a jointly measurable
extension and a uniform absolute moment for either ordering. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "V[" n "]" => (Fin (2*n)→ℝ)

def crossoverArcOrderedBridgeStart {n : ℕ} (reverse : Bool) (t : V[n]) (i : Fin n) : unitInterval :=
  projIcc 0 1 zero_le_one (t (if reverse then crossoverArcOrderedPairRight n i else
    crossoverArcOrderedPairLeft n i))

def crossoverArcOrderedBridgeEnd {n : ℕ} (reverse : Bool) (t : V[n]) (i : Fin n) : unitInterval :=
  crossoverArcOrderedBridgeStart (!reverse) t i

def crossoverArcOrderedBridgeSpan {n : ℕ} (reverse : Bool) (t : V[n]) : ℝ :=
  ∑ i, ((crossoverArcOrderedBridgeEnd reverse t i:ℝ)-crossoverArcOrderedBridgeStart reverse t i)

def crossoverArcOrderedWindingExponent (T : ℝ) (m : ℤ) (s : ℝ) : ℂ :=
  -2*(Real.pi:ℂ)^2*(m:ℂ)^2/(T:ℂ)+2*(Real.pi:ℂ)*Complex.I*(m:ℂ)*(s:ℂ)

def crossoverArcOrderedBridgeWindingWord {n : ℕ} (T : ℝ) (m : ℤ) (reverse : Bool)
    (t : V[n]) (f : P×P) : ℂ :=
  let S := crossoverArcBridgeIncrementSum (crossoverArcOrderedBridgeStart reverse t)
    (crossoverArcOrderedBridgeEnd reverse t)
  Complex.exp (-(S f.1:ℂ)+Complex.I*(S f.2:ℂ)+
    crossoverArcOrderedWindingExponent T m (crossoverArcOrderedBridgeSpan reverse t))

theorem continuous_crossoverArcOrderedBridgeStart {n : ℕ} (reverse : Bool) (i : Fin n) :
    Continuous (fun t : V[n] ↦ crossoverArcOrderedBridgeStart reverse t i) :=
  continuous_projIcc.comp (continuous_apply _)

theorem continuous_crossoverArcOrderedBridgeSpan {n : ℕ} (reverse : Bool) :
    Continuous (crossoverArcOrderedBridgeSpan (n:=n) reverse) := by
  unfold crossoverArcOrderedBridgeSpan
  exact continuous_finsetSum _ fun i _ ↦
    (continuous_subtype_val.comp (continuous_crossoverArcOrderedBridgeStart (!reverse) i)).sub
      (continuous_subtype_val.comp (continuous_crossoverArcOrderedBridgeStart reverse i))

theorem continuous_crossoverArcOrderedBridgeWindingWord {n : ℕ} (T : ℝ) (m : ℤ) (reverse : Bool) :
    Continuous (fun p : V[n]×(P×P) ↦ crossoverArcOrderedBridgeWindingWord T m reverse p.1 p.2) := by
  have hStart (i : Fin n) : Continuous (fun t : V[n] ↦ crossoverArcOrderedBridgeStart reverse t i) :=
    continuous_crossoverArcOrderedBridgeStart reverse i
  have hEnd (i : Fin n) : Continuous (fun t : V[n] ↦ crossoverArcOrderedBridgeEnd reverse t i) :=
    continuous_crossoverArcOrderedBridgeStart (!reverse) i
  have hSpan := continuous_crossoverArcOrderedBridgeSpan (n:=n) reverse
  have hSum (g : V[n]×(P×P)→P) (hg : Continuous g) :
      Continuous (fun p ↦ crossoverArcBridgeIncrementSum
        (crossoverArcOrderedBridgeStart reverse p.1) (crossoverArcOrderedBridgeEnd reverse p.1) (g p)) := by
    unfold crossoverArcBridgeIncrementSum
    exact continuous_finsetSum _ fun i _ ↦
      (continuous_eval.comp (hg.prodMk ((hEnd i).comp continuous_fst))).sub
        (continuous_eval.comp (hg.prodMk ((hStart i).comp continuous_fst)))
  have hf := hSum (fun p ↦ p.2.1) continuous_snd.fst
  have hg := hSum (fun p ↦ p.2.2) continuous_snd.snd
  unfold crossoverArcOrderedBridgeWindingWord crossoverArcOrderedWindingExponent
  exact Complex.continuous_exp.comp
    (((Complex.continuous_ofReal.comp hf).neg.add
      (continuous_const.mul (Complex.continuous_ofReal.comp hg))).add
      (continuous_const.add
        (continuous_const.mul (Complex.continuous_ofReal.comp (hSpan.comp continuous_fst)))))

theorem crossoverArcOrderedWindingExponent_re (T : ℝ) (m : ℤ) (s : ℝ) :
    (crossoverArcOrderedWindingExponent T m s).re=-2*Real.pi^2*(m:ℝ)^2/T := by
  unfold crossoverArcOrderedWindingExponent
  have h : -2*(Real.pi:ℂ)^2*(m:ℂ)^2/(T:ℂ)=((-2*Real.pi^2*(m:ℝ)^2/T:ℝ):ℂ) := by
    push_cast
    rfl
  rw [h,Complex.add_re,Complex.ofReal_re]
  have hOsc : (2*(Real.pi:ℂ)*Complex.I*(m:ℂ)*(s:ℂ)).re=0 := by
    simp [Complex.mul_re,Complex.mul_im]
  rw [hOsc,add_zero]

theorem integrable_and_integral_norm_crossoverArcOrderedBridgeWindingWord {n : ℕ}
    {T : ℝ} (hT : 0≤T) (m : ℤ) (reverse : Bool) (t : V[n])
    (ht : t∈crossoverArcOrderedTimeSimplex (2*n) 0 1) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P)
    let F := crossoverArcOrderedBridgeWindingWord T m reverse t
    Integrable F (μ.prod μ) ∧
      (∫ f, ‖F f‖ ∂μ.prod μ)≤Real.exp (T/8-2*Real.pi^2*(m:ℝ)^2/T) := by
  intro μ F
  let a := crossoverArcOrderedPairStart t ht
  let b := crossoverArcOrderedPairEnd t ht
  let A := crossoverArcOrderedBridgeStart reverse t
  let B := crossoverArcOrderedBridgeEnd reverse t
  have hForwardA : crossoverArcOrderedBridgeStart false t=a := by
    funext i
    exact projIcc_of_mem zero_le_one (ht.2 (crossoverArcOrderedPairLeft n i))
  have hForwardB : crossoverArcOrderedBridgeStart true t=b := by
    funext i
    exact projIcc_of_mem zero_le_one (ht.2 (crossoverArcOrderedPairRight n i))
  have hVar : variance (crossoverArcBridgeIncrementSum a b) μ≤T/4 :=
    variance_crossoverBrownianBridge_disjoint_increment_sum_le hT a b
      (crossoverArcOrderedPairStart_le_end t ht) (crossoverArcOrderedPair_separated t ht)
  have hVar' : variance (crossoverArcBridgeIncrementSum A B) μ≤T/4 := by
    cases reverse
    · change variance (crossoverArcBridgeIncrementSum
        (crossoverArcOrderedBridgeStart false t) (crossoverArcOrderedBridgeStart true t)) μ≤_
      rwa [hForwardA,hForwardB]
    · change variance (crossoverArcBridgeIncrementSum
        (crossoverArcOrderedBridgeStart true t) (crossoverArcOrderedBridgeStart false t)) μ≤_
      rwa [hForwardA,hForwardB,variance_crossoverArcBridgeIncrementSum_reverse]
  let z := crossoverArcOrderedWindingExponent T m (crossoverArcOrderedBridgeSpan reverse t)
  obtain ⟨hI,hEq⟩ := integrable_and_integral_norm_crossoverArcBridgeWord hT A B z
  refine ⟨hI,hEq.le.trans (Real.exp_le_exp.mpr ?_)⟩
  change variance (crossoverArcBridgeIncrementSum A B) μ/2+z.re≤_
  rw [show z.re=-2*Real.pi^2*(m:ℝ)^2/T from crossoverArcOrderedWindingExponent_re _ _ _]
  have hHalf := div_le_div_of_nonneg_right hVar' (by norm_num : 0≤(2:ℝ))
  have hHalf' : variance (crossoverArcBridgeIncrementSum A B) μ/2≤T/8 :=
    hHalf.trans_eq (by ring)
  have hFinal : T/8+(-2*Real.pi^2*(m:ℝ)^2/T)=T/8-2*Real.pi^2*(m:ℝ)^2/T := by ring
  exact (add_le_add hHalf' le_rfl).trans_eq hFinal

theorem crossoverArcOrderedBridgeWindingWord_sum_eq_heat {n : ℕ}
    {T : ℝ≥0} (hT : 0<T) (reverse : Bool) (t : V[n]) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P)
    (∑' m : ℤ,(-1:ℂ)^m*(∫ f,crossoverArcOrderedBridgeWindingWord T m reverse t f ∂μ.prod μ)) =
      (crossoverArcCircleHeatValue T⁻¹ (1/2+crossoverArcOrderedBridgeSpan reverse t):ℂ) :=
  crossoverArcAlternatingBridgeWinding_eq_heat hT (crossoverArcOrderedBridgeStart reverse t)
    (crossoverArcOrderedBridgeEnd reverse t)

end NHBandPoisson
