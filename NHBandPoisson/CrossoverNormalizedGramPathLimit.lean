module

public import NHBandPoisson.CrossoverNormalizedGramPath

/-! Gram normalization is continuous on the quadratic path state,
so the sequence-independent quadratic limit survives this readout. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "Γ[" k "]" => C(unitInterval,Fin k→Fin k→ℂ)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×Γ[k]

theorem continuous_crossoverGramAverage (k : ℕ) (μ : Measure unitInterval) [IsProbabilityMeasure μ] :
    Continuous (crossoverGramAverage k μ) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  apply (show LipschitzWith 1 (fun P : Γ[k] ↦ crossoverGramAverage k μ P i j) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro P Q
  simp only [NNReal.coe_one,one_mul,dist_eq_norm]
  let f (P : Γ[k]) (t : unitInterval) := P t i j
  have hInt (P : Γ[k]) : Integrable (f P) μ :=
    ((continuous_apply j).comp ((continuous_apply i).comp P.continuous)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  change ‖(∫ t,f P t ∂μ)-(∫ t,f Q t ∂μ)‖≤‖P-Q‖
  rw [← integral_sub (hInt P) (hInt Q)]
  refine (norm_integral_le_of_norm_le_const (μ:=μ) (C:=‖P-Q‖) (f:=fun t ↦ f P t-f Q t) ?_).trans_eq ?_
  · exact ae_of_all _ fun t ↦
      ((norm_le_pi_norm ((P-Q) t i) j).trans (norm_le_pi_norm ((P-Q) t) i)).trans
        ((P-Q).norm_coe_le_norm t)
  · rw [Measure.real,measure_univ,ENNReal.toReal_one,mul_one]

set_option maxHeartbeats 4100000 in
theorem continuous_crossoverQuadraticNormalizedGramPath (k : ℕ) (μ : Measure unitInterval)
    [IsProbabilityMeasure μ] :
    Continuous (fun x : X[k] ↦ crossoverNormalizedGramPath k μ (crossoverQuadraticGramPath k x)) := by
  let P := crossoverQuadraticGramPath k
  let A (x : X[k]) := crossoverGramAverage k μ (P x)
  let S (x : X[k]) := CFC.sqrt (A x)
  let B (x : X[k]) := (S x)⁻¹
  have hP : Continuous P := continuous_crossoverQuadraticGramPath k
  have hA : Continuous A := (continuous_crossoverGramAverage k μ).comp hP
  have hPos (x : X[k]) : (A x).PosDef := crossoverQuadraticGramAverage_posDef k μ x
  have hS : Continuous S := CFC.continuousOn_sqrt.comp_continuous hA (fun x ↦ (hPos x).posSemidef.nonneg)
  have hSunit (x : X[k]) : IsUnit (S x) := by
    apply isUnit_of_mul_isUnit_left (y:=S x)
    change IsUnit (CFC.sqrt (A x)*CFC.sqrt (A x))
    rw [CFC.sqrt_mul_sqrt_self _ (hPos x).posSemidef.nonneg]
    exact (hPos x).isUnit
  have hB : Continuous B := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hp : (S x).det≠0 := ((Matrix.isUnit_iff_isUnit_det _).mp (hSunit x)).ne_zero
    apply (continuousAt_matrix_inv (S x) ?_).comp (f:=S) hS.continuousAt
    rw [show (Ring.inverse : ℂ→ℂ)=Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hp
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hP' : Continuous (fun p : X[k]×unitInterval ↦ Matrix.of (P p.1 p.2)) :=
    (hP.comp continuous_fst).eval continuous_snd
  exact ((hB.comp continuous_fst).matrix_mul hP').matrix_mul (hB.comp continuous_fst)

theorem exists_crossoverQuadraticNormalizedGramCommonLimit (k : ℕ) (μ : Measure unitInterval)
    [IsProbabilityMeasure μ] {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hδ : 0<δ) (hqδ : q₀≤1-δ) (hτ : 0<τ) :
    ∃ A : ProbabilityMeasure Γ[k+1],
      ∀ (q : ℕ→ℝ), (∀ n,0≤q n) → (∀ n,q n≤1-δ) → Tendsto q atTop (𝓝 q₀) →
      ∀ (l : ℕ→ℕ),Tendsto l atTop atTop →
      ∀ (W : ℕ→ℝ),(∀ n,0<W n) → Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ) →
      ∀ hFin : ∀ n,ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ<⊤,
      Tendsto (fun n ↦ ((crossoverQuadraticFramePathMeasure k (l n) (q n) (W n) (hFin n)).normalize).map
        (fun x ↦ crossoverNormalizedGramPath (k+1) μ (crossoverQuadraticGramPath (k+1) x))) atTop (𝓝 A) := by
  obtain ⟨A,hA,H⟩ := exists_crossoverQuadraticFrameCommonLimit k hq₀ hδ hqδ hτ
  have hf := continuous_crossoverQuadraticNormalizedGramPath (k+1) μ
  refine ⟨A.normalize.map (fun x ↦ crossoverNormalizedGramPath (k+1) μ (crossoverQuadraticGramPath (k+1) x)),?_⟩
  intro q hq hqδ' hQL l hL W hW hRatio hFin
  have h := FiniteMeasure.tendsto_normalize_of_tendsto (H q hq hqδ' hQL l hL W hW hRatio hFin) hA
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hf

end NHBandPoisson
