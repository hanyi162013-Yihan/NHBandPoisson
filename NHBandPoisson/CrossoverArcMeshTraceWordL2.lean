module

public import NHBandPoisson.CrossoverArcMeshBridgeTraceWord
public import NHBandPoisson.CrossoverArcPairedBridgeL2

/-! The finite bridge trace words have a degree-weighted L² bound
uniform in the winding and in the number of mesh sites. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

theorem memLp_and_lpNorm_crossoverArcEulerBridgeTraceWord_nat_le {T : ℝ} (hT : 0≤T)
    (r s δ : ℂ) (d : ℝ) (n : ℕ) (m : ℤ) (w : List ℕ)
    (hw : w∈crossoverArcEulerIndexWords (n+1)) (k : ℕ) (hk : 1≤k) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverBrownianBridgePathLaw T)
    let F (f : P×P) := crossoverArcEulerBridgeTraceWord r s δ d n m f w
    MemLp F (k:ℝ≥0∞) μ ∧ lpNorm F (k:ℝ≥0∞) μ≤2*Real.exp (T/8*k)*(‖δ‖*(1+‖r*s‖))^w.length := by
  intro μ F
  have hk' : (1:ℝ≥0∞)≤k := by exact_mod_cast hk
  rcases crossoverArcEulerWord_pairs_or_single w with ⟨p,rfl⟩ | ⟨x,p,rfl⟩
  · let a := crossoverArcMeshBridgePairStart n p
    let b := crossoverArcMeshBridgePairEnd n p
    let h (u : unitInterval) := crossoverArcIntervalMark d u
    let A := crossoverArcPairedBridgeProduct a b h m
    let B := crossoverArcPairedBridgeProduct b a h m
    let K := δ^(2*p.length)*(r*s)^p.length
    have hh (u : unitInterval) : ‖h u‖≤1 := norm_crossoverArcIntervalMark_le_one d u
    have hSep := crossoverArcMeshBridgePairTimes_separated hw
    have hVar : variance (crossoverArcBridgeIncrementSum a b)
        (crossoverBrownianBridgePathLaw T)≤T/4 :=
      variance_crossoverBrownianBridge_disjoint_increment_sum_le hT a b hSep.1 hSep.2
    have hVar' : variance (crossoverArcBridgeIncrementSum b a)
        (crossoverBrownianBridgePathLaw T)≤T/4 := by
      rwa [variance_crossoverArcBridgeIncrementSum_reverse]
    have hA : MemLp A (k:ℝ≥0∞) μ ∧ lpNorm A (k:ℝ≥0∞) μ≤Real.exp (T/8*k) :=
      memLp_and_lpNorm_crossoverArcPairedBridgeProduct_nat_le hT a b h hh m k hk hVar
    have hB : MemLp B (k:ℝ≥0∞) μ ∧ lpNorm B (k:ℝ≥0∞) μ≤Real.exp (T/8*k) :=
      memLp_and_lpNorm_crossoverArcPairedBridgeProduct_nat_le hT b a h hh m k hk hVar'
    have hEq : F=K • (A+B) := funext fun f ↦
      crossoverArcEulerBridgeTraceWord_pairs r s δ d n m f p hw
    have hK : ‖K‖≤(‖δ‖*(1+‖r*s‖))^(2*p.length) := by
      have hRS : ‖r*s‖≤(1+‖r*s‖)^2 := by nlinarith [norm_nonneg (r*s),sq_nonneg ‖r*s‖]
      unfold K
      rw [norm_mul,norm_pow,norm_pow]
      calc
        _ ≤ ‖δ‖^(2*p.length)*((1+‖r*s‖)^2)^p.length :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hRS _) (pow_nonneg (norm_nonneg _) _)
        _ = _ := by rw [← pow_mul,← mul_pow]
    rw [hEq]
    refine ⟨(hA.1.add hB.1).const_smul K,?_⟩
    rw [lpNorm_const_smul,length_crossoverArcEuler_paired]
    change ‖K‖*lpNorm (A+B) (k:ℝ≥0∞) μ≤_
    have hNorm : lpNorm (A+B) (k:ℝ≥0∞) μ≤2*Real.exp (T/8*k) := by
      refine (lpNorm_add_le hA.1 (g:=B) hk').trans ?_
      simpa only [two_mul] using add_le_add hA.2 hB.2
    exact (mul_le_mul hK hNorm lpNorm_nonneg (by positivity)).trans_eq (mul_comm _ _)
  · have hEq : F=(fun _ ↦ 0) := funext fun f ↦
      crossoverArcEulerBridgeTraceWord_single_pairs r s δ d n m f x p
    rw [hEq,lpNorm_fun_zero]
    exact ⟨(MemLp.zero : MemLp (0 : (P×P)→ℂ) (k:ℝ≥0∞) μ),by positivity⟩

theorem memLp_and_lpNorm_crossoverArcEulerBridgeTraceWord_le {T : ℝ} (hT : 0≤T)
    (r s δ : ℂ) (d : ℝ) (n : ℕ) (m : ℤ) (w : List ℕ)
    (hw : w∈crossoverArcEulerIndexWords (n+1)) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverBrownianBridgePathLaw T)
    let F (f : P×P) := crossoverArcEulerBridgeTraceWord r s δ d n m f w
    MemLp F 2 μ ∧ lpNorm F 2 μ≤2*Real.exp (T/4)*(‖δ‖*(1+‖r*s‖))^w.length := by
  have h := memLp_and_lpNorm_crossoverArcEulerBridgeTraceWord_nat_le hT r s δ d n m w hw 2
    (by norm_num)
  simpa only [Nat.cast_ofNat,show T/8*(2:ℝ)=T/4 by ring] using h

end NHBandPoisson
