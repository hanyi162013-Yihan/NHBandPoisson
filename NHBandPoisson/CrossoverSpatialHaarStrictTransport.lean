module

public import NHBandPoisson.CrossoverSpatialNormalizedHaarPinTransport
public import NHBandPoisson.CrossoverSpatialDividedResponse

/-! Product transport for Haar flags with strict triangular coordinates. -/

@[expose] public noncomputable section

open Function Matrix MeasureTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "R[" k "," m "]" => F[k] ⊕ Fin m
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "P[" k "]" => FlagLowerEntry (k+1) → ℂ
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)
local notation "G[" k "," l "]" => J[l] → M[k]

def crossoverSpatialFrameGram (k l : ℕ) (x : X[k,l]) : G[k,l] :=
  ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))

theorem measurable_crossoverSpatialFrameGram (k l : ℕ) :
    Measurable (crossoverSpatialFrameGram k l) :=
  measurable_ginibreNormalizeSchurMassField.comp
    (measurable_anchoredSchurConeField.comp measurable_ginibreFrameClosedAnchoredReadout)

def crossoverSpatialCenteredHaarMeasure (k l m p : ℕ)
    (d : R[k,m] ≃ Site ((k+1)+p) (l+1)) : Measure (ComplexUnitary R[k,m]) :=
  let W := (k+1)+p
  let q := schurFlagRingPivots d (Nat.le_add_right (k+1) p)
  let σ : ℝ≥0 := (6 * (W:ℝ≥0))⁻¹
  (complexUnitaryHaar R[k,m]).withDensity
    (fun u ↦ schurFlagRingSpatialConstraintDensity d q σ (schurFlagUnitaryColumns u) 0)

def crossoverSpatialStrictMeasure (k : ℕ) : Measure P[k] :=
  (ENNReal.ofReal (Real.pi⁻¹))^Fintype.card (FlagLowerEntry (k+1)) • volume

instance (k : ℕ) : SFinite (crossoverSpatialStrictMeasure k) := by
  unfold crossoverSpatialStrictMeasure
  infer_instance

theorem map_crossoverSpatialCenteredHaarStrict_eq (k l m p : ℕ)
    (d : R[k,m] ≃ Site ((k+1)+p) (l+1)) (hL : 3 ≤ l+1)
    (hMass₀ : ginibreFrameTrueTangentMeasure k l ((k+1)+p) 0 univ ≠ 0)
    (hMassF : ginibreFrameTrueTangentMeasure k l ((k+1)+p) 0 univ ≠ ⊤) :
    let B (u : ComplexUnitary R[k,m]) := fun i ↦ schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i
    ((crossoverSpatialCenteredHaarMeasure k l m p d).prod (crossoverSpatialStrictMeasure k)).map
      (Prod.map B id) = crossoverSpatialCenteredHaarPinNormalization k l p •
        (crossoverSpatialFrameStrictMeasure k l ((k+1)+p)).map
          (Prod.map (crossoverSpatialFrameGram k l) id) := by
  intro B
  let μ := crossoverSpatialCenteredHaarMeasure k l m p d
  let ν := ginibreFrameNormalizedTrueTangentMeasure k l ((k+1)+p) 0
  let σ := crossoverSpatialStrictMeasure k
  let A := crossoverSpatialFrameGram k l
  have hB : Measurable B := (measurable_schurFlagRingBlockMass_field d).comp
    (continuous_subtype_val.matrix_submatrix id Sum.inl).measurable
  have hA : Measurable A := measurable_crossoverSpatialFrameGram k l
  have hMap : μ.map B = crossoverSpatialCenteredHaarPinNormalization k l p • ν.map A :=
    map_crossoverSpatialCenteredHaarPin_eq_normalized_tangent_gram k l m p d hL hMass₀ hMassF
  change (μ.prod σ).map (Prod.map B id) = _ • (ν.prod σ).map (Prod.map A id)
  rw [← Measure.map_prod_map μ σ hB measurable_id, ← Measure.map_prod_map ν σ hA measurable_id, hMap,
    Measure.prod_smul_left]

theorem lintegral_crossoverSpatialCenteredHaarStrict_eq (k l m p : ℕ)
    (d : R[k,m] ≃ Site ((k+1)+p) (l+1)) (hL : 3 ≤ l+1)
    (hMass₀ : ginibreFrameTrueTangentMeasure k l ((k+1)+p) 0 univ ≠ 0)
    (hMassF : ginibreFrameTrueTangentMeasure k l ((k+1)+p) 0 univ ≠ ⊤)
    (f : G[k,l] × P[k] → ℝ≥0∞) (hf : Measurable f) :
    let B (u : ComplexUnitary R[k,m]) := fun i ↦ schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i
    (∫⁻ u, f (B u.1,u.2) ∂(crossoverSpatialCenteredHaarMeasure k l m p d).prod (crossoverSpatialStrictMeasure k)) =
      crossoverSpatialCenteredHaarPinNormalization k l p *
        ∫⁻ x, f (crossoverSpatialFrameGram k l x.1,x.2) ∂crossoverSpatialFrameStrictMeasure k l ((k+1)+p) := by
  intro B
  have hB : Measurable B := (measurable_schurFlagRingBlockMass_field d).comp
    (continuous_subtype_val.matrix_submatrix id Sum.inl).measurable
  have hA := measurable_crossoverSpatialFrameGram k l
  change (∫⁻ u, f (Prod.map B id u) ∂(crossoverSpatialCenteredHaarMeasure k l m p d).prod
      (crossoverSpatialStrictMeasure k)) = _ *
    ∫⁻ x, f (Prod.map (crossoverSpatialFrameGram k l) id x) ∂crossoverSpatialFrameStrictMeasure k l ((k+1)+p)
  rw [← lintegral_map hf (hB.prodMap measurable_id),
    map_crossoverSpatialCenteredHaarStrict_eq k l m p d hL hMass₀ hMassF,
    lintegral_smul_measure,lintegral_map hf (hA.prodMap measurable_id),smul_eq_mul]

end NHBandPoisson
