module

public import NHBandPoisson.CrossoverQuadraticGramPathLimit
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The time average of a positive definite Gram path is positive
definite, as required for the covariance normalization. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

def crossoverGramAverage (k : ℕ) (μ : Measure unitInterval)
    (P : C(unitInterval,Fin k→Fin k→ℂ)) : M[k] :=
  fun i j ↦ ∫ t,P t i j ∂μ

set_option maxHeartbeats 3600000 in
theorem crossoverGramAverage_posDef (k : ℕ) (μ : Measure unitInterval) [IsProbabilityMeasure μ]
    (P : C(unitInterval,Fin k→Fin k→ℂ)) (hP : ∀ t,Matrix.PosDef (P t : M[k])) :
    (crossoverGramAverage k μ P).PosDef := by
  let A := crossoverGramAverage k μ P
  let F (i j : Fin k) (t : unitInterval) := P t i j
  have hF (i j : Fin k) : Continuous (F i j) := (continuous_apply j).comp ((continuous_apply i).comp P.continuous)
  have hInt (i j : Fin k) : Integrable (F i j) μ :=
    (hF i j).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩
  · show Aᴴ=A
    ext i j
    change (starRingEnd ℂ) (∫ t,F j i t ∂μ)=(∫ t,F i j t ∂μ)
    rw [← integral_conj (𝕜:=ℂ)]
    exact integral_congr_ae (ae_of_all _ fun t ↦ congrFun (congrFun (hP t).isHermitian i) j)
  · intro x hx
    let G (t : unitInterval) := star x ⬝ᵥ ((P t : M[k]) *ᵥ x)
    have hG (t : unitInterval) : 0<G t := (hP t).dotProduct_mulVec_pos hx
    have hGCont : Continuous G := by
      unfold G dotProduct mulVec
      exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul
        (continuous_finsetSum _ fun j _ ↦ (hF i j).mul continuous_const)
    have hGInt : Integrable G μ := hGCont.integrable_of_hasCompactSupport (.of_compactSpace _)
    have he : star x ⬝ᵥ (A *ᵥ x)=∫ t,G t ∂μ := by
      let V (i : Fin k) (t : unitInterval) := star x i*(∑ j,F i j t*x j)
      have hVC (i : Fin k) : Continuous (V i) :=
        continuous_const.mul (continuous_finsetSum _ fun j _ ↦ (hF i j).mul continuous_const)
      have hV (i : Fin k) : Integrable (V i) μ := (hVC i).integrable_of_hasCompactSupport (.of_compactSpace _)
      change (∑ i,star x i*(∑ j,A i j*x j))=∫ t,∑ i,V i t ∂μ
      rw [integral_finsetSum _ fun i _ ↦ hV i]
      apply Finset.sum_congr rfl
      intro i _
      let U (j : Fin k) (t : unitInterval) := F i j t*x j
      have hU (j : Fin k) : Integrable (U j) μ := (hInt i j).mul_const _
      change star x i*(∑ j,A i j*x j)=∫ t,star x i*(∑ j,U j t) ∂μ
      rw [integral_const_mul,integral_finsetSum _ fun j _ ↦ hU j]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      exact (integral_mul_const _ _).symm
    change 0<star x ⬝ᵥ (A *ᵥ x)
    rw [he,Complex.pos_iff]
    change 0<RCLike.re (∫ t,G t ∂μ) ∧ 0=RCLike.im (∫ t,G t ∂μ)
    rw [← integral_re hGInt,← integral_im hGInt]
    have hRe (t : unitInterval) : 0<(G t).re := (Complex.pos_iff.mp (hG t)).1
    have hIm (t : unitInterval) : RCLike.im (G t)=0 := (Complex.pos_iff.mp (hG t)).2.symm
    refine ⟨?_,?_⟩
    · change 0<∫ t,(G t).re ∂μ
      rw [integral_pos_iff_support_of_nonneg (fun t ↦ (hRe t).le) hGInt.re]
      convert (zero_lt_one : (0:ℝ≥0∞)<1) using 1
      have hS : Function.support (fun t ↦ (G t).re)=univ := by ext t; simp [(hRe t).ne']
      rw [hS,measure_univ]
    · simp only [hIm,integral_zero]

theorem crossoverQuadraticGramAverage_posDef (k : ℕ) (μ : Measure unitInterval) [IsProbabilityMeasure μ]
    (x : C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)) :
    (crossoverGramAverage k μ (crossoverQuadraticGramPath k x)).PosDef :=
  crossoverGramAverage_posDef k μ _ (crossoverQuadraticGramPath_posDef k x)

end NHBandPoisson
