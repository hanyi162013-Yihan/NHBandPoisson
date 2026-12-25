module

public import NHBandPoisson.CrossoverCompactVariationLp
public import NHBandPoisson.CrossoverCyclicInverseLp

/-! A geometric approximation of both levels of the inverse filter
controls the quartic inverse correction in first moment. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

variable {Ω J : Type*} [MeasurableSpace Ω] {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def crossoverCompactNestedVariation (p : J→J) (a b : ℝ) (L : ℕ) (z : J→M) (i : J) : ℂ :=
  let Y := ginibreCyclicLinearFilterInverse p a b L z
  let C (j : J) := ginibreAngularBCHCommutator (Y (p j)) (Y j)
  let Q := ginibreCyclicLinearFilterInverse p a b L C
  crossoverAngularMixedCubicVariation (Y (p i)) (Y i) (-(Q (p i))) (-(Q i))

def crossoverCompactNestedVariationTake (p : J→J) (d c : ℝ) (K : ℕ) (z : J→M) (i : J) : ℂ :=
  let Y (j : J) := c • ginibreCyclicGeometricSum p d K z j
  let C (j : J) := ginibreAngularBCHCommutator (Y (p j)) (Y j)
  let Q (j : J) := c • ginibreCyclicGeometricSum p d K C j
  crossoverAngularMixedCubicVariation (Y (p i)) (Y i) (-(Q (p i))) (-(Q i))

theorem crossoverAngularMixedCubicVariation_neg (X Y A B : M) :
    crossoverAngularMixedCubicVariation X Y (-A) (-B)=
      -crossoverAngularMixedCubicVariation X Y A B := by
  simp only [crossoverAngularMixedCubicVariation,Matrix.neg_mul,Matrix.trace_neg]
  ring

private theorem ginibreCyclicGeometricSum_sub_input
    (p : J→J) (a : ℝ) (K : ℕ) (z w : J→M) (i : J) :
    ginibreCyclicGeometricSum p a K z i-ginibreCyclicGeometricSum p a K w i=
      ginibreCyclicGeometricSum p a K (z-w) i := by
  simp only [ginibreCyclicGeometricSum,Pi.sub_apply,smul_sub,Finset.sum_sub_distrib]

set_option maxHeartbeats 7000000 in
theorem memLp_and_eLpNorm_crossoverCompactNestedVariation_tail_le
    (μ : Measure Ω) (p : J→J) (z : J→Ω→M) {v : ℝ} (hv : 0≤v)
    (hz : ∀ j,MemLp (z j) 4 μ ∧ eLpNorm (z j) 4 μ≤ENNReal.ofReal v)
    {a b r : ℝ} (hb : 1/2≤b) (ha : |-a/b|≤r) (hr : r<1)
    {K L : ℕ} (hL : 0<L) (hKL : K≤L) (i : J) :
    let U (x : Ω) := crossoverCompactNestedVariation p a b L (fun j ↦ z j x) i
    let V (x : Ω) := crossoverCompactNestedVariationTake p (-a/b) b⁻¹ K (fun j ↦ z j x) i
    let B := 2*v/(1-r)^2
    let A := 2*B^2/(1-r)^2
    MemLp (U-V) 1 μ ∧ eLpNorm (U-V) 1 μ≤ENNReal.ofReal (60*(k:ℝ)*A*B^2*r^K) := by
  intro U V B A
  let d := -a/b
  let Y (j : J) (x : Ω) := ginibreCyclicLinearFilterInverse p a b L (fun h ↦ z h x) j
  let Y₀ (j : J) (x : Ω) := b⁻¹ • ginibreCyclicGeometricSum p d K (fun h ↦ z h x) j
  let C (j : J) (x : Ω) := ginibreAngularBCHCommutator (Y (p j) x) (Y j x)
  let C₀ (j : J) (x : Ω) := ginibreAngularBCHCommutator (Y₀ (p j) x) (Y₀ j x)
  let Q (j : J) (x : Ω) := ginibreCyclicLinearFilterInverse p a b L (fun h ↦ C h x) j
  let R (j : J) (x : Ω) := b⁻¹ • ginibreCyclicGeometricSum p d K (fun h ↦ C h x) j
  let Q₀ (j : J) (x : Ω) := b⁻¹ • ginibreCyclicGeometricSum p d K (fun h ↦ C₀ h x) j
  let S (j : J) (x : Ω) := b⁻¹ • ginibreCyclicGeometricSum p d K (fun h ↦ (C h-C₀ h) x) j
  have hB : 0≤B := by dsimp only [B]; positivity
  have hA : 0≤A := by dsimp only [A]; positivity
  have hr₀ := (abs_nonneg _).trans ha
  have hTail : 0≤r^K := pow_nonneg hr₀ _
  have hTwo : (1:ℝ≥0∞)≤2 := by norm_num
  have hY (j : J) := memLp_and_eLpNorm_crossoverCyclicInverse_tail_le μ
    (by norm_num : (1:ℝ≥0∞)≤4) p z hv hz hb ha hr hL hKL j
  have hYLp (j : J) : MemLp (Y j) 4 μ ∧ eLpNorm (Y j) 4 μ≤ENNReal.ofReal B := (hY j).1
  have hY₀Lp (j : J) : MemLp (Y₀ j) 4 μ ∧ eLpNorm (Y₀ j) 4 μ≤ENNReal.ofReal B := (hY j).2.1
  have hΔY (j : J) : eLpNorm (Y j-Y₀ j) 4 μ≤ENNReal.ofReal (2*B*r^K) := (hY j).2.2.2
  have hC (j : J) : MemLp (C j) 2 μ ∧ eLpNorm (C j) 2 μ≤ENNReal.ofReal (B^2) := by
    rw [pow_two]
    exact memLp_and_eLpNorm_crossoverCompactBCH_le hB (hYLp _).1 (hYLp _).1 (hYLp _).2 (hYLp _).2
  have hC₀ (j : J) : MemLp (C₀ j) 2 μ ∧ eLpNorm (C₀ j) 2 μ≤ENNReal.ofReal (B^2) := by
    rw [pow_two]
    exact memLp_and_eLpNorm_crossoverCompactBCH_le hB (hY₀Lp _).1 (hY₀Lp _).1 (hY₀Lp _).2 (hY₀Lp _).2
  have hΔC (j : J) : MemLp (C j-C₀ j) 2 μ ∧ eLpNorm (C j-C₀ j) 2 μ≤ENNReal.ofReal (4*B^2*r^K) := by
    rw [show 4*B^2*r^K=2*B*(2*B*r^K) by ring]
    exact memLp_and_eLpNorm_crossoverCompactBCH_sub_le hB (show 0≤2*B*r^K by positivity)
      (hYLp (p j)).1 (hYLp j).1 (hY₀Lp (p j)).1 (hY₀Lp j).1 (hYLp j).2 (hY₀Lp (p j)).2
      (hΔY (p j)) (hΔY j)
  have hQ (j : J) := memLp_and_eLpNorm_crossoverCyclicInverse_tail_le μ hTwo p C
    (sq_nonneg B) hC hb ha hr hL hKL j
  have hQ₀ (j : J) := memLp_and_eLpNorm_crossoverCyclicInverse_tail_le μ hTwo p C₀
    (sq_nonneg B) hC₀ hb ha hr hL hKL j
  have hQLp (j : J) : MemLp (Q j) 2 μ := (hQ j).1.1
  have hQ₀Lp (j : J) : MemLp (Q₀ j) 2 μ ∧ eLpNorm (Q₀ j) 2 μ≤ENNReal.ofReal A := (hQ₀ j).2.1
  have hΔQR (j : J) : MemLp (Q j-R j) 2 μ ∧ eLpNorm (Q j-R j) 2 μ≤ENNReal.ofReal (2*A*r^K) :=
    (hQ j).2.2
  have hS (j : J) : MemLp (S j) 2 μ ∧ eLpNorm (S j) 2 μ≤ENNReal.ofReal (4*A*r^K) := by
    have h := (memLp_and_eLpNorm_crossoverCyclicInverse_tail_le μ hTwo p (fun j ↦ C j-C₀ j)
      (show 0≤4*B^2*r^K by positivity) hΔC hb ha hr hL hKL j).2.1
    exact ⟨h.1,h.2.trans_eq (congrArg ENNReal.ofReal (by dsimp only [A]; ring))⟩
  have hΔQ (j : J) : eLpNorm (Q j-Q₀ j) 2 μ≤ENNReal.ofReal (6*A*r^K) := by
    have hEq : Q j-Q₀ j=(Q j-R j)+S j := by
      funext x
      have hRS : R j x-Q₀ j x=S j x := by
        dsimp only [R,Q₀,S,Pi.sub_apply]
        rw [← smul_sub,ginibreCyclicGeometricSum_sub_input]
        rfl
      simp only [Pi.add_apply,Pi.sub_apply,← hRS]
      abel
    have hM := (hΔQR j).1.aestronglyMeasurable
    have hN := (hS j).1.aestronglyMeasurable
    rw [hEq]
    refine (eLpNorm_mono_real (p:=2) (hM.add hN) (fun x ↦ norm_add_le _ _)).trans ?_
    refine (eLpNorm_norm_add_norm_le hTwo hM hN).trans ((add_le_add (hΔQR j).2 (hS j).2).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  let Δ (x : Ω) := crossoverAngularMixedCubicVariation (Y (p i) x) (Y i x) (Q (p i) x) (Q i x)-
    crossoverAngularMixedCubicVariation (Y₀ (p i) x) (Y₀ i x) (Q₀ (p i) x) (Q₀ i x)
  have hEq : U-V= -Δ := by
    funext x
    change crossoverAngularMixedCubicVariation (Y (p i) x) (Y i x) (-(Q (p i) x)) (-(Q i x))-
      crossoverAngularMixedCubicVariation (Y₀ (p i) x) (Y₀ i x) (-(Q₀ (p i) x)) (-(Q₀ i x))= -Δ x
    simp only [crossoverAngularMixedCubicVariation_neg,Δ,neg_sub_neg,neg_sub]
  have h := memLp_and_eLpNorm_crossoverCompactVariation_sub_le hA hB
    (show 0≤2*B*r^K by positivity) (show 0≤6*A*r^K by positivity)
    (hYLp (p i)).1 (hYLp i).1 (hY₀Lp (p i)).1 (hY₀Lp i).1
    (hQLp (p i)) (hQLp i) (hQ₀Lp (p i)).1 (hQ₀Lp i).1 (hQ₀Lp (p i)).2 (hQ₀Lp i).2
    (hYLp (p i)).2 (hYLp i).2 (hY₀Lp (p i)).2 (hY₀Lp i).2
    (hΔY (p i)) (hΔY i) (hΔQ (p i)) (hΔQ i)
  have hD : MemLp Δ 1 μ := h.1
  have hBound : eLpNorm Δ 1 μ≤ENNReal.ofReal (60*(k:ℝ)*A*B^2*r^K) :=
    h.2.trans_eq (congrArg ENNReal.ofReal (by ring))
  rw [hEq]
  exact ⟨hD.neg,by rw [eLpNorm_neg]; exact hBound⟩

end NHBandPoisson
