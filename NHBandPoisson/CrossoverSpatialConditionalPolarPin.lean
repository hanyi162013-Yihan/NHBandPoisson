module

public import NHBandPoisson.CrossoverSpatialCanonicalGramPinWeight
public import NHBandPoisson.CrossoverSpatialRadialPolarTransport
public import NHBandPoisson.CrossoverArcSpatialRedistribution

/-! The conditional microscopic pin integral is the exact canonical
polar determinant moment times the explicit source-free normalization
and the spatial Gaussian pin. -/

@[expose] public noncomputable section

open Function Matrix MeasureTheory
open scoped ENNReal BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "Ω" => (J → M) × (J → U)
local notation "C" => (J → HermitianMatrixCoordinates (k+1)) × (J → U)

def crossoverSpatialCanonicalRawPolarPin (W : ℕ) (G : J → M)
    (ξ : F → ℂ) (B : M) (a : J → ℂ) (R : J → M) (Y : J → U) : ℂ :=
  let ε := (Real.sqrt ((l+1:ℝ)*W))⁻¹
  let Q := ginibreGramBlockAmplitude G
  let V := ginibreGramBlockComplement G
  let z (j : F) := (ε:ℂ)*ξ j
  let T (i : J) := (ε:ℂ) • (B-a i • (1:M))
  let D := ginibreSpatialProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q V V T
    (Matrix.diagonal (fun i : J × F ↦ -(ε:ℂ)*a i.1))
  let E (i : J) := Vᴴ*ginibreRingAmplitudeBlock i*V
  let K (i : J) := flagComplementCovariance (ginibreRingAmplitudeActive i) Q V
  ginibreFormalSpatialFactoredDeterminant (RingHom.id ℂ) D z
    (fun i j ↦ (ε:ℂ)*(ξ j-a i)) E K ginibreRingOrdinaryWeight (W-(k+1))
    (fun i ↦ R i*(Y i).val) (fun i ↦ (Y i).valᴴ)

def crossoverSpatialCanonicalGramGaussianPin (W : ℕ) (G : J → M) (B : M) (a : J → ℂ) : ℝ :=
  let ε := (Real.sqrt ((l+1:ℝ)*W))⁻¹
  let Q := ginibreGramBlockAmplitude G
  let T (i : J) := (ε:ℂ) • (B-a i • (1:M))
  Real.exp (-(W:ℝ)*ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q T)

set_option maxHeartbeats 4500000 in
theorem crossoverSpatialCanonicalGramPinWeight_eq_rawPolar (W : ℕ) (G : J → M)
    (ξ : F → ℂ) (B : M) (a : J → ℂ) (R : J → M) (Y : J → U) :
    let Δ := (ginibreTangentFourierDeterminant l 0 : ℂ)^Fintype.card (F × F)
    crossoverSpatialCanonicalGramPinWeight W G ξ B a R Y =
      ((crossoverSpatialCanonicalGramGaussianPin W G B a:ℂ)/Δ) *
        crossoverSpatialCanonicalRawPolarPin W G ξ B a R Y := by
  intro Δ
  let ε := (Real.sqrt ((l+1:ℝ)*W))⁻¹
  let Q := ginibreGramBlockAmplitude G
  let V := ginibreGramBlockComplement G
  let z (j : F) := (ε:ℂ)*ξ j
  let T (i : J) := (ε:ℂ) • (B-a i • (1:M))
  let s := crossoverSpatialCanonicalGramGaussianPin W G B a
  let d := ginibreRingSpatialSpecialRadialFactor z T a ε Q V R Y
  let o := ∏ i, (ginibreRingOrdinaryRedistributedFactor (fun j => (ε:ℂ)*(ξ j-a i)) R Y i)^(W-(k+1))
  change (o*(s:ℂ))*(d/Δ) = ((s:ℂ)/Δ)*(d*o)
  ring

set_option maxHeartbeats 4600000 in
theorem crossoverSpatialRadialPolarNormalization_ne_zero_ne_top (k l W : ℕ) (hW : k+1 < W) :
    crossoverSpatialRadialPolarNormalization k l W ≠ 0 ∧
      crossoverSpatialRadialPolarNormalization k l W ≠ ⊤ := by
  have hWr : 0 < (W:ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hZ₀,hZF⟩ := crossoverCompactAngularTangentVolume_ne_zero_ne_top k l (W-(k+1)) (Nat.sub_pos_of_lt hW)
  have hD₀ (n : ℕ) : (ginibreScaledWishartDensityConstant (W:ℝ) (k+1) n)^(l+1) ≠ 0 :=
    pow_ne_zero _ (ginibreScaledWishartDensityConstant_ne_zero _ hWr _ _)
  have hDF (n : ℕ) : (ginibreScaledWishartDensityConstant (W:ℝ) (k+1) n)^(l+1) ≠ ⊤ :=
    ENNReal.pow_ne_top (ginibreScaledWishartDensityConstant_ne_top _ _ _)
  constructor
  · exact mul_ne_zero (mul_ne_zero (hD₀ _) (ENNReal.inv_ne_zero.mpr hZF)) (ENNReal.inv_ne_zero.mpr (hDF _))
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (hDF _) (ENNReal.inv_ne_top.mpr hZ₀))
      (ENNReal.inv_ne_top.mpr (hD₀ _))

set_option maxHeartbeats 10000000 in
theorem integral_crossoverSpatialCanonicalGramPinWeight_eq_polar (W : ℕ) (hW : k+1 < W) (G : J → M)
    (ξ : F → ℂ) (B : M) (a : J → ℂ)
    (hInt : Integrable (fun p : C ↦ crossoverSpatialCanonicalGramPinWeight W G ξ B a
      (crossoverSpatialRadialRead k l p.1) p.2) (crossoverSpatialFullRadialAngularMeasure k l W)) :
    let Δ := (ginibreTangentFourierDeterminant l 0 : ℂ)^Fintype.card (F × F)
    let N₀ := crossoverSpatialRadialPolarNormalization k l W
    let μ := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
    let ν := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) (k+1) (k+1))
    (∫ p : C, crossoverSpatialCanonicalGramPinWeight W G ξ B a (crossoverSpatialRadialRead k l p.1) p.2
      ∂crossoverSpatialFullRadialAngularMeasure k l W) =
      ((N₀.toReal:ℂ)*((crossoverSpatialCanonicalGramGaussianPin W G B a:ℂ)/Δ)) *
        ∫ R : J → M, ∫ Y : J → U, crossoverSpatialCanonicalRawPolarPin W G ξ B a R Y ∂μ ∂ν := by
  intro Δ N₀ μ ν
  let η := crossoverSpatialFullRadialAngularMeasure k l W
  let read (p : C) := (crossoverSpatialRadialRead k l p.1,p.2)
  let f (p : Ω) := crossoverSpatialCanonicalGramPinWeight W G ξ B a p.1 p.2
  let raw (p : Ω) := crossoverSpatialCanonicalRawPolarPin W G ξ B a p.1 p.2
  let c := (crossoverSpatialCanonicalGramGaussianPin W G B a:ℂ)/Δ
  have hc : c ≠ 0 := by
    have h₀ : ginibreTangentFourierDeterminant l 0 ≠ 0 :=
      (ginibreTangentFourierDeterminant_pos (q:=0) le_rfl (δ:=1)
        zero_lt_one le_rfl (by norm_num) l).ne'
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr h₀))
  have he (p : Ω) : f p = c*raw p := crossoverSpatialCanonicalGramPinWeight_eq_rawPolar W G ξ B a p.1 p.2
  have hRead : Measurable read := ((continuous_crossoverSpatialRadialRead k l).measurable.comp
    measurable_fst).prodMk measurable_snd
  let F₀ (p : ((J → M) × M) × Ω) := crossoverSpatialCanonicalGramPinWeight W p.1.1 ξ p.1.2 a p.2.1 p.2.2
  have hF₀ : Measurable F₀ := measurable_crossoverSpatialCanonicalGramPinWeight (k:=k) (l:=l) W ξ a
  have hf : Measurable f := by
    change Measurable (F₀ ∘ (fun p : Ω ↦ ((G,B),p)))
    exact hF₀.comp (measurable_const.prodMk measurable_id)
  have hMap : η.map read = N₀ • ν.prod μ :=
    map_crossoverSpatialFullRadialAngularMeasure_eq_WishartHaar k l W (by omega)
  obtain ⟨hN₀,hNF⟩ := crossoverSpatialRadialPolarNormalization_ne_zero_ne_top k l W hW
  have hInt' : Integrable f (ν.prod μ) := by
    have h := (integrable_map_measure (μ:=η) hf.aestronglyMeasurable hRead.aemeasurable).mpr hInt
    rw [hMap] at h
    exact (integrable_smul_measure hN₀ hNF).mp h
  have hRaw : Integrable raw (ν.prod μ) := by
    apply (hInt'.const_mul c⁻¹).congr
    exact Filter.Eventually.of_forall fun p ↦ by
      change c⁻¹*f p = raw p
      rw [he,← mul_assoc,inv_mul_cancel₀ hc,one_mul]
  change (∫ p, (f ∘ read) p ∂η) = ((N₀.toReal:ℂ)*c) * _
  have h := integral_map (μ:=η) hRead.aemeasurable hf.aestronglyMeasurable
  change (∫ p, f p ∂η.map read) = ∫ p, (f ∘ read) p ∂η at h
  rw [← h,hMap,integral_smul_measure]
  simp_rw [he]
  have : IsProbabilityMeasure (ginibreScaledWishartLaw (W:ℝ) (k+1) (k+1)) := by
    unfold ginibreScaledWishartLaw
    exact (Measure.isProbabilityMeasure_map_iff
      ((continuous_id.const_smul (W:ℝ)⁻¹).measurable.aemeasurable)).mpr inferInstance
  have : IsProbabilityMeasure ν := by dsimp only [ν]; infer_instance
  rw [integral_const_mul, integral_prod _ hRaw]
  rw [Complex.real_smul, mul_assoc]

end NHBandPoisson
