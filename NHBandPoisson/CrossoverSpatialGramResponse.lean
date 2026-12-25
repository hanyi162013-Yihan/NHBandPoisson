module

public import NHBandPoisson.CrossoverSpatialHaarStrictTransport
public import NHBandPoisson.CrossoverSpatialConditionalPolarPin

/-! Conditional normalized determinant response as a function of the
site Gram matrices and strict triangular coordinates. -/

@[expose] public noncomputable section

open Function Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "R[" k "," m "]" => F[k] ⊕ Fin m
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "P[" k "]" => FlagLowerEntry (k+1) → ℂ
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)
local notation "G[" k "," l "]" => (J[l] → M[k]) × P[k]
local notation "C[" k "," l "]" => (J[l] → HermitianMatrixCoordinates (k+1)) ×
  (J[l] → ComplexUnitary F[k])

def crossoverSpatialGramCoordinateWeight (k l W : ℕ) (ξ : F[k] → ℂ) (a : J[l] → ℂ)
    (v : G[k,l] × C[k,l]) : ℂ :=
  crossoverSpatialCanonicalGramPinWeight W v.1.1 ξ (schurFlagUpperOfSpectral ξ v.1.2)
    a (crossoverSpatialRadialRead k l v.2.1) v.2.2

set_option maxHeartbeats 6000000 in
theorem measurable_crossoverSpatialGramCoordinateWeight (k l W : ℕ) (ξ : F[k] → ℂ)
    (a : J[l] → ℂ) : Measurable (crossoverSpatialGramCoordinateWeight k l W ξ a) := by
  let D := G[k,l] × C[k,l]
  let H := ((J[l] → M[k]) × M[k]) × ((J[l] → M[k]) × (J[l] → ComplexUnitary F[k]))
  let u (v : D) := schurFlagUpperOfSpectral ξ v.1.2
  let r (v : D) := crossoverSpatialRadialRead k l v.2.1
  let read (v : D) : H := ((v.1.1,u v),(r v,v.2.2))
  have hu₀ : Continuous (fun v : P[k] ↦ schurFlagUpperOfSpectral ξ v) :=
    continuous_schurFlagUpperOfSpectral.comp (continuous_const.prodMk continuous_id)
  have hu : Measurable u := hu₀.measurable.comp (measurable_snd.comp measurable_fst)
  have hr : Measurable r :=
    (continuous_crossoverSpatialRadialRead k l).measurable.comp (measurable_fst.comp measurable_snd)
  have hRead : Measurable read :=
    ((measurable_fst.comp measurable_fst).prodMk hu).prodMk
      (hr.prodMk (measurable_snd.comp measurable_snd))
  let f (v : H) := crossoverSpatialCanonicalGramPinWeight W v.1.1 ξ v.1.2 a v.2.1 v.2.2
  have hf : Measurable f := measurable_crossoverSpatialCanonicalGramPinWeight W ξ a
  change Measurable (f ∘ read)
  exact hf.comp hRead

theorem crossoverSpatialGramCoordinateWeight_eq (k l W : ℕ) (ξ : F[k] → ℂ) (a : J[l] → ℂ)
    (x : X[k,l]) (u : P[k]) (r : C[k,l]) :
    crossoverSpatialGramCoordinateWeight k l W ξ a ((crossoverSpatialFrameGram k l x,u),r) =
      crossoverSpatialPinCoordinateWeight k l W ξ a (x,u,r) :=
  crossoverSpatialCanonicalGramPinWeight_eq_physical W x ξ (schurFlagUpperOfSpectral ξ u) a
    (crossoverSpatialRadialRead k l r.1) r.2

def crossoverSpatialGramDividedResponse (k l W : ℕ) (ξ : F[k] → ℂ) (a : J[l] → ℂ)
    (v : G[k,l]) : ℝ≥0∞ :=
  ENNReal.ofReal (∫ r, crossoverSpatialGramCoordinateWeight k l W ξ a (v,r)
    ∂crossoverSpatialFullRadialAngularMeasure k l W).re

theorem measurable_crossoverSpatialGramDividedResponse (k l W : ℕ) (ξ : F[k] → ℂ)
    (a : J[l] → ℂ) : Measurable (crossoverSpatialGramDividedResponse k l W ξ a) :=
  (Complex.continuous_re.measurable.comp
    (measurable_crossoverSpatialGramCoordinateWeight k l W ξ a).stronglyMeasurable.integral_prod_right'.measurable).ennreal_ofReal

theorem crossoverSpatialGramDividedResponse_eq (k l W : ℕ) (ξ : F[k] → ℂ) (a : J[l] → ℂ)
    (x : X[k,l]) (u : P[k]) :
    crossoverSpatialGramDividedResponse k l W ξ a (crossoverSpatialFrameGram k l x,u) =
      crossoverSpatialDividedResponse k l W ξ a (x,u) := by
  unfold crossoverSpatialGramDividedResponse crossoverSpatialDividedResponse
  simp_rw [crossoverSpatialGramCoordinateWeight_eq]

set_option maxHeartbeats 11000000 in
theorem ae_integrable_crossoverSpatialGramCoordinateWeight_haar (k l m p : ℕ)
    (d : R[k,m] ≃ Site ((k+1)+p) (l+1)) (hL : 3 ≤ l+1)
    (hMass₀ : ginibreFrameTrueTangentMeasure k l ((k+1)+p) 0 univ ≠ 0)
    (hMassF : ginibreFrameTrueTangentMeasure k l ((k+1)+p) 0 univ ≠ ⊤)
    (ξ : F[k] → ℂ) (a : J[l] → ℂ)
    (hInt : Integrable (crossoverSpatialPinCoordinateWeight k l ((k+1)+p) ξ a)
      (crossoverSpatialPinProductMeasure k l ((k+1)+p))) :
    let W := (k+1)+p
    let B (u : ComplexUnitary R[k,m]) := fun i ↦ schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i
    ∀ᵐ v ∂(crossoverSpatialCenteredHaarMeasure k l m p d).prod (crossoverSpatialStrictMeasure k),
      Integrable (fun r ↦ crossoverSpatialGramCoordinateWeight k l W ξ a ((B v.1,v.2),r))
        (crossoverSpatialFullRadialAngularMeasure k l W) := by
  intro W B
  let ν := crossoverSpatialFrameStrictMeasure k l W
  let μ := (crossoverSpatialCenteredHaarMeasure k l m p d).prod (crossoverSpatialStrictMeasure k)
  let η := crossoverSpatialFullRadialAngularMeasure k l W
  let A := crossoverSpatialFrameGram k l
  let w := crossoverSpatialGramCoordinateWeight k l W ξ a
  let S := {v : G[k,l] | Integrable (fun r ↦ w (v,r)) η}
  have hw : Measurable w := measurable_crossoverSpatialGramCoordinateWeight k l W ξ a
  have hS : MeasurableSet S := by
    have he : Measurable (fun v ↦ ∫⁻ r, ENNReal.ofReal ‖w (v,r)‖ ∂η) :=
      hw.norm.ennreal_ofReal.lintegral_prod_right'
    have hh : S = {v | (∫⁻ r, ENNReal.ofReal ‖w (v,r)‖ ∂η) < ⊤} := by
      ext v
      exact ⟨fun h ↦ (hasFiniteIntegral_iff_norm _).mp h.2,
        fun h ↦ ⟨(hw.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,
          (hasFiniteIntegral_iff_norm _).mpr h⟩⟩
    rw [hh]
    exact measurableSet_lt he measurable_const
  have hA : Measurable (Prod.map A (id : P[k] → P[k])) :=
    (measurable_crossoverSpatialFrameGram k l).prodMap measurable_id
  have hB : Measurable (Prod.map B (id : P[k] → P[k])) :=
    ((measurable_schurFlagRingBlockMass_field d).comp
      (continuous_subtype_val.matrix_submatrix id Sum.inl).measurable).prodMap measurable_id
  have : IsFiniteMeasure (ginibreFrameNormalizedTrueTangentMeasure k l W 0) :=
    ⟨(ginibreFrameNormalizedTrueTangentMeasure_univ_le_one k l W 0).trans_lt ENNReal.one_lt_top⟩
  have : SFinite ν := by unfold ν crossoverSpatialFrameStrictMeasure; infer_instance
  have hm := (measurePreserving_crossoverSpatialPinProductAssoc k l W).integrable_comp_of_integrable hInt
  have hν : ∀ᵐ v ∂ν, Prod.map A id v ∈ S := by
    filter_upwards [hm.prod_right_ae] with v hv
    change Integrable (fun r ↦ crossoverSpatialPinCoordinateWeight k l W ξ a (v.1,v.2,r)) η at hv
    change Integrable (fun r ↦ w ((A v.1,v.2),r)) η
    simpa only [w,A,crossoverSpatialGramCoordinateWeight_eq] using hv
  have hMap : μ.map (Prod.map B id) = crossoverSpatialCenteredHaarPinNormalization k l p •
      ν.map (Prod.map A id) :=
    map_crossoverSpatialCenteredHaarStrict_eq k l m p d hL hMass₀ hMassF
  change ∀ᵐ v ∂μ, Prod.map B id v ∈ S
  apply (ae_map_iff hB.aemeasurable hS).mp
  rw [hMap]
  exact Measure.ae_smul_measure ((ae_map_iff hA.aemeasurable hS).mpr hν) _

end NHBandPoisson
