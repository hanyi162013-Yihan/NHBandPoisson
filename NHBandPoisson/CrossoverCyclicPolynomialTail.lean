module

public import NHBandPoisson.CrossoverCyclicInverseLp
public import NHBandPoisson.CrossoverPolynomialScoreMoment

/-! The expected error in a cyclic polynomial score average is
geometrically small in the retained filter length. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

theorem integrable_and_integral_abs_crossoverCyclicScore_tail_le
    {Ω J E : Type*} [MeasurableSpace Ω] [Fintype J]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) [IsFiniteMeasure μ] (prev : J→J)
    (F : E→ℝ) (hF : Continuous F) {m : ℕ} (hm : 0<m) {D : ℝ} (hD : 0≤D)
    (hLocal : ∀ x y,|F x-F y|≤D*(max ‖x‖ ‖y‖)^m*‖x-y‖)
    (z : J→Ω→E) {v : ℝ} (hv : 0≤v)
    (hMom : ∀ p ∈ ({2,((2*m:ℕ):ℝ≥0∞)}:Finset ℝ≥0∞),∀ i,
      MemLp (z i) p μ ∧ eLpNorm (z i) p μ≤ENNReal.ofReal v)
    {a b r : ℝ} (hb : 1/2≤b) (hr₀ : 0<r) (ha : |-a/b|≤r) (hr : r<1)
    {K N : ℕ} (hN : 0<N) (hKN : K≤N) (s : ℝ) :
    let X (x : Ω) := s*∑ i,F (ginibreCyclicLinearFilterInverse prev a b N (fun j ↦ z j x) i)
    let Y (x : Ω) := s*∑ i,F (b⁻¹ • ginibreCyclicGeometricSum prev (-a/b) K (fun j ↦ z j x) i)
    let B := 2*v/(1-r)^2
    Integrable (fun x ↦ X x-Y x) μ ∧
      (∫ x,|X x-Y x| ∂μ)≤(|s| *(Fintype.card J:ℝ))*(D/2)*((2*B)^2+2*B^(2*m))*r^K := by
  intro X Y B
  classical
  let U (i : J) (x : Ω) := ginibreCyclicLinearFilterInverse prev a b N (fun j ↦ z j x) i
  let V (i : J) (x : Ω) := b⁻¹ • ginibreCyclicGeometricSum prev (-a/b) K (fun j ↦ z j x) i
  let f (i : J) (x : Ω) := F (U i x)-F (V i x)
  let C := (D/2)*((2*B)^2+2*B^(2*m))*r^K
  have hB : 0≤B := by dsimp only [B]; positivity
  have hP : (1:ℝ≥0∞)≤((2*m:ℕ):ℝ≥0∞) := by
    exact_mod_cast (show 1≤2*m by omega)
  have hBound (i : J) : Integrable (f i) μ ∧ (∫ x,|f i x| ∂μ)≤C := by
    have h₂ := memLp_and_eLpNorm_crossoverCyclicInverse_tail_le μ (by norm_num : (1:ℝ≥0∞)≤2)
      prev z hv (hMom 2 (by simp)) hb ha hr hN hKN i
    have hₘ := memLp_and_eLpNorm_crossoverCyclicInverse_tail_le μ hP
      prev z hv (hMom _ (by simp)) hb ha hr hN hKN i
    exact integrable_and_integral_abs_crossoverScore_sub_le μ F hF hm hD hLocal
      (U i) (V i) hB (show 0≤2*B by positivity) (pow_pos hr₀ K)
      hₘ.1.1 hₘ.2.1.1 h₂.2.2.1 hₘ.1.2 hₘ.2.1.2 h₂.2.2.2
  have h := integrable_and_integral_abs_crossoverScoreSum_sub_le μ F U V s hBound
  exact ⟨h.1,h.2.trans_eq (by dsimp only [C]; ring)⟩

end NHBandPoisson
