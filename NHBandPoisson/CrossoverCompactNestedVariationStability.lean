module

public import NHBandPoisson.CrossoverCompactNestedVariationMoments
public import NHBandPoisson.CrossoverCyclicInverseStability

/-! The nested compact variation is Lipschitz in the two inverse
filter coefficients in first moment. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

variable {Ω J : Type*} [MeasurableSpace Ω] {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 7500000 in
theorem memLp_and_eLpNorm_crossoverCompactNestedVariation_parameter_sub_le
    (μ : Measure Ω) (p : J→J) (z : J→Ω→M) {v : ℝ} (hv : 0≤v)
    (hz : ∀ j,MemLp (z j) 4 μ ∧ eLpNorm (z j) 4 μ≤ENNReal.ofReal v)
    {a b c d r : ℝ} (hb : 1/2≤b) (hd : 1/2≤d) (ha : |-a/b|≤r) (hc : |-c/d|≤r) (hr : r<1)
    {L : ℕ} (hL : 0<L) (hCycle : ∀ i,p^[L] i=i) (i : J) :
    let U (x : Ω) := crossoverCompactNestedVariation p a b L (fun j ↦ z j x) i
    let V (x : Ω) := crossoverCompactNestedVariation p c d L (fun j ↦ z j x) i
    let C := 2/(1-r)^2
    let B := 2*v/(1-r)^2
    let A := 2*B^2/(1-r)^2
    MemLp (U-V) 1 μ ∧ eLpNorm (U-V) 1 μ≤ENNReal.ofReal
      (30*(k:ℝ)*C*A*B^2*(|c-a|+|d-b|)) := by
  intro U V C B A
  let Δ₀ := |c-a|+|d-b|
  let S := ginibreCyclicLinearFilterInverse (E:=M) p a b L
  let T := ginibreCyclicLinearFilterInverse (E:=M) p c d L
  let X (j : J) (x : Ω) := S (fun h ↦ z h x) j
  let Y (j : J) (x : Ω) := T (fun h ↦ z h x) j
  let K (j : J) (x : Ω) := ginibreAngularBCHCommutator (X (p j) x) (X j x)
  let H (j : J) (x : Ω) := ginibreAngularBCHCommutator (Y (p j) x) (Y j x)
  let P (j : J) (x : Ω) := S (fun h ↦ K h x) j
  let Q (j : J) (x : Ω) := T (fun h ↦ H h x) j
  let R (j : J) (x : Ω) := S (fun h ↦ H h x) j
  have hC : 0≤C := by dsimp only [C]; positivity
  have hB : 0≤B := by dsimp only [B]; positivity
  have hA : 0≤A := by dsimp only [A]; positivity
  have hδ : 0≤Δ₀ := by dsimp only [Δ₀]; positivity
  have hTwo : (1:ℝ≥0∞)≤2 := by norm_num
  have hFour : (1:ℝ≥0∞)≤4 := by norm_num
  have hX (j : J) : MemLp (X j) 4 μ ∧ eLpNorm (X j) 4 μ≤ENNReal.ofReal B :=
    (memLp_and_eLpNorm_crossoverCyclicInverse_tail_le μ hFour p z hv hz hb ha hr hL (Nat.zero_le L) j).1
  have hY (j : J) : MemLp (Y j) 4 μ ∧ eLpNorm (Y j) 4 μ≤ENNReal.ofReal B :=
    (memLp_and_eLpNorm_crossoverCyclicInverse_tail_le μ hFour p z hv hz hd hc hr hL (Nat.zero_le L) j).1
  have hXY (j : J) : eLpNorm (X j-Y j) 4 μ≤ENNReal.ofReal (C*B*Δ₀) := by
    have h := memLp_and_eLpNorm_crossoverCyclicInverse_parameter_sub_le μ hFour p z hv hz
      hb hd ha hc hr hL hCycle j
    exact h.2.trans_eq (congrArg ENNReal.ofReal (by dsimp only [C,B,Δ₀]; ring))
  have hK (j : J) : MemLp (K j) 2 μ ∧ eLpNorm (K j) 2 μ≤ENNReal.ofReal (B^2) := by
    rw [pow_two]
    exact memLp_and_eLpNorm_crossoverCompactBCH_le hB (hX _).1 (hX _).1 (hX _).2 (hX _).2
  have hH (j : J) : MemLp (H j) 2 μ ∧ eLpNorm (H j) 2 μ≤ENNReal.ofReal (B^2) := by
    rw [pow_two]
    exact memLp_and_eLpNorm_crossoverCompactBCH_le hB (hY _).1 (hY _).1 (hY _).2 (hY _).2
  have hKH (j : J) : MemLp (K j-H j) 2 μ ∧ eLpNorm (K j-H j) 2 μ≤ENNReal.ofReal (2*C*B^2*Δ₀) := by
    rw [show 2*C*B^2*Δ₀=2*B*(C*B*Δ₀) by ring]
    exact memLp_and_eLpNorm_crossoverCompactBCH_sub_le hB (show 0≤C*B*Δ₀ by positivity)
      (hX (p j)).1 (hX j).1 (hY (p j)).1 (hY j).1 (hX j).2 (hY (p j)).2 (hXY (p j)) (hXY j)
  have hP (j : J) : MemLp (P j) 2 μ :=
    (memLp_and_eLpNorm_crossoverCyclicInverse_tail_le μ hTwo p K
      (sq_nonneg B) hK hb ha hr hL (Nat.zero_le L) j).1.1
  have hQ (j : J) : MemLp (Q j) 2 μ ∧ eLpNorm (Q j) 2 μ≤ENNReal.ofReal A :=
    (memLp_and_eLpNorm_crossoverCyclicInverse_tail_le μ hTwo p H
      (sq_nonneg B) hH hd hc hr hL (Nat.zero_le L) j).1
  have hPR (j : J) : MemLp (P j-R j) 2 μ ∧ eLpNorm (P j-R j) 2 μ≤ENNReal.ofReal (2*C*A*Δ₀) := by
    have hEq : P j-R j=fun x ↦ S (fun h ↦ (K h-H h) x) j := by
      funext x
      change S (fun h ↦ K h x) j-S (fun h ↦ H h x) j=_
      dsimp only [S]
      rw [ginibreCyclicLinearFilterInverse_sub]
      rfl
    rw [hEq]
    have h := (memLp_and_eLpNorm_crossoverCyclicInverse_tail_le μ hTwo p (fun j ↦ K j-H j)
      (show 0≤2*C*B^2*Δ₀ by positivity) hKH hb ha hr hL (Nat.zero_le L) j).1
    exact ⟨h.1,h.2.trans_eq (congrArg ENNReal.ofReal (by dsimp only [A,C]; ring))⟩
  have hRQ (j : J) : MemLp (R j-Q j) 2 μ ∧ eLpNorm (R j-Q j) 2 μ≤ENNReal.ofReal (C*A*Δ₀) := by
    have h := memLp_and_eLpNorm_crossoverCyclicInverse_parameter_sub_le μ hTwo p H
      (sq_nonneg B) hH hb hd ha hc hr hL hCycle j
    exact ⟨h.1,h.2.trans_eq (congrArg ENNReal.ofReal (by dsimp only [C,A,Δ₀]; ring))⟩
  have hPQ (j : J) : eLpNorm (P j-Q j) 2 μ≤ENNReal.ofReal (3*C*A*Δ₀) := by
    have hEq : P j-Q j=(P j-R j)+(R j-Q j) := by abel
    have hM := (hPR j).1.aestronglyMeasurable
    have hN := (hRQ j).1.aestronglyMeasurable
    rw [hEq]
    refine (eLpNorm_mono_real (p:=2) (hM.add hN) (fun x ↦ norm_add_le _ _)).trans ?_
    refine (eLpNorm_norm_add_norm_le hTwo hM hN).trans ((add_le_add (hPR j).2 (hRQ j).2).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  let Δ (x : Ω) := crossoverAngularMixedCubicVariation (X (p i) x) (X i x) (P (p i) x) (P i x)-
    crossoverAngularMixedCubicVariation (Y (p i) x) (Y i x) (Q (p i) x) (Q i x)
  have hEq : U-V= -Δ := by
    funext x
    change crossoverAngularMixedCubicVariation (X (p i) x) (X i x) (-(P (p i) x)) (-(P i x))-
      crossoverAngularMixedCubicVariation (Y (p i) x) (Y i x) (-(Q (p i) x)) (-(Q i x))= -Δ x
    simp only [crossoverAngularMixedCubicVariation_neg,Δ,neg_sub_neg,neg_sub]
  have h := memLp_and_eLpNorm_crossoverCompactVariation_sub_le hA hB
    (show 0≤C*B*Δ₀ by positivity) (show 0≤3*C*A*Δ₀ by positivity)
    (hX (p i)).1 (hX i).1 (hY (p i)).1 (hY i).1 (hP (p i)) (hP i) (hQ (p i)).1 (hQ i).1
    (hQ (p i)).2 (hQ i).2 (hX (p i)).2 (hX i).2 (hY (p i)).2 (hY i).2
    (hXY (p i)) (hXY i) (hPQ (p i)) (hPQ i)
  have hI : MemLp Δ 1 μ := h.1
  have hBound : eLpNorm Δ 1 μ≤ENNReal.ofReal (30*(k:ℝ)*C*A*B^2*Δ₀) :=
    h.2.trans_eq (congrArg ENNReal.ofReal (by ring))
  rw [hEq]
  exact ⟨hI.neg,by rw [eLpNorm_neg]; exact hBound⟩

end NHBandPoisson
