module

public import NHBandPoisson.BoxInverseFrobeniusMoment
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Least singular value tails from moments of the full inverse.
A small singular value is expressed by a unit vector with small image. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def coordinateSquareMass {I : Type*} [Fintype I] (v : I → ℂ) : ℝ :=
  ∑ i, ‖v i‖^2

def vectorColumn {I : Type*} (v : I → ℂ) : Matrix I Unit ℂ := fun i _ ↦ v i

theorem matrixSquareMass_vectorColumn {I : Type*} [Fintype I] (v : I → ℂ) :
    matrixSquareMass (vectorColumn v)=coordinateSquareMass v := by
  simp [matrixSquareMass,vectorColumn,coordinateSquareMass]

theorem coordinateSquareMass_mulVec_le {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℂ) (v : J → ℂ) :
    coordinateSquareMass (A.mulVec v)≤matrixSquareMass A*coordinateSquareMass v := by
  have h : A*vectorColumn v=vectorColumn (A.mulVec v) := by ext i j; rfl
  simpa only [h,matrixSquareMass_vectorColumn] using matrixSquareMass_mul_le A (vectorColumn v)

def leastSingularSublevel (W ℓ : ℕ) (z : ℂ) (t : ℝ) : Set (BandMatrix W ℓ) :=
  {A | ∃ v : BandVector W ℓ, coordinateSquareMass v=1 ∧
    coordinateSquareMass ((shiftedBandMatrix A z).mulVec v)≤t^2}

theorem measure_leastSingularSublevel_le_inverseMoment (μ : Measure (BandMatrix W ℓ)) (z : ℂ)
    (hDet : ∀ᵐ A ∂μ, (shiftedBandMatrix A z).det≠0) (t : ℝ) (ht : 0≤t) {p : ℝ} (hp : 0<p) :
    μ (leastSingularSublevel W ℓ z t) ≤ ENNReal.ofReal (t^(2*p))*
      ∫⁻ A, squareMassPower p (shiftedBandMatrix A z)⁻¹ ∂μ := by
  let C := ENNReal.ofReal (t^(2*p))
  let g (A : BandMatrix W ℓ) := squareMassPower p (shiftedBandMatrix A z)⁻¹
  let f (A : BandMatrix W ℓ) := C*g A
  have hg : Measurable g := (measurable_squareMassPower p).comp
    (measurable_complexMatrixInverse.comp (continuous_shiftedBandMatrix z).measurable)
  have hf : Measurable f := hg.const_mul C
  have hSub : leastSingularSublevel W ℓ z t ≤ᵐ[μ] {A | 1≤f A} := by
    filter_upwards [hDet] with A hA hEvent
    obtain ⟨v,hv,hV⟩ := hEvent
    let B := shiftedBandMatrix A z
    have hMul : B⁻¹.mulVec (B.mulVec v)=v := by
      rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hA),Matrix.one_mulVec]
    have hS := coordinateSquareMass_mulVec_le B⁻¹ (B.mulVec v)
    rw [hMul,hv] at hS
    have hPos := matrixSquareMass_nonneg B⁻¹
    have h := Real.rpow_le_rpow zero_le_one
      (hS.trans (mul_le_mul_of_nonneg_left hV hPos)) hp.le
    rw [Real.one_rpow,Real.mul_rpow hPos (sq_nonneg t)] at h
    have htP : t^(2*p)=(t^2)^p := Real.rpow_natCast_mul ht 2 p
    change 1≤C*g A
    unfold C g squareMassPower
    rw [htP,← ENNReal.ofReal_mul (Real.rpow_nonneg (sq_nonneg t) p),← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_comm]
    exact h
  calc
    _ ≤ μ {A | 1≤f A} := measure_mono_ae hSub
    _ ≤ ∫⁻ A, f A ∂μ := by simpa only [one_mul] using mul_meas_ge_le_lintegral hf 1
    _ = _ := lintegral_const_mul _ hg

/-- The periodic least singular value tail (3.12) in the large-width
regime. The factor in the threshold is the three-halves power. -/
theorem measure_ring_leastSingularSublevel_largeWidth {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ C>0, ∃ W₀ : ℕ, ∀ W≥W₀, 2≤W → ∀ z : ℂ, ‖z‖^2≤1-δ → ∀ m : ℕ, ∀ t≥0,
      matrixLaw W (m+3) (leastSingularSublevel W (m+3) z t) ≤
        ENNReal.ofReal (C*(W : ℝ)^17*(m+3 : ℕ)*min (↑(m+3 : ℕ)) (2*(1+64*(W : ℝ)))*
          t^(3/2 : ℝ)) := by
  obtain ⟨C,hC,W₀,h⟩ := lintegral_ringResolventSquareMassPower_largeWidth hδ hδ'
  refine ⟨C,hC,W₀,?_⟩
  intro W hW hW2 z hz m t ht
  have hW0 : 0<W := by omega
  have hA : ∀ᵐ A ∂matrixLaw W (m+3), (shiftedBandMatrix A z).det≠0 := by
    filter_upwards [ae_ring_deletedBlock_det_ne_zero hW0 z (0 : Fin (m+3))] with A hA
    exact hA.1
  refine (measure_leastSingularSublevel_le_inverseMoment _ z hA t ht
    (by norm_num : (0:ℝ)<3/4)).trans ?_
  rw [show (2 : ℝ)*(3/4)=(3/2 : ℝ) by norm_num]
  refine (mul_le_mul_of_nonneg_left (h W hW hW2 z hz m) zero_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem measure_open_leastSingularSublevel_largeWidth {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ C>0, ∃ W₀ : ℕ, ∀ W≥W₀, 2≤W → ∀ z : ℂ, ‖z‖^2≤1-δ → ∀ ℓ : ℕ, ∀ t≥0,
      openMatrixLaw W ℓ (leastSingularSublevel W ℓ z t) ≤
        ENNReal.ofReal (C*(W : ℝ)^14*(ℓ : ℝ)*min (ℓ : ℝ) (2*(1+64*(W : ℝ)))*
          t^(3/2 : ℝ)) := by
  obtain ⟨C,hC,W₀,h⟩ := lintegral_openResolventSquareMassPower_largeWidth hδ hδ'
  refine ⟨C,hC,W₀,?_⟩
  intro W hW hW2 z hz ℓ t ht
  have hW0 : 0<W := by omega
  have hA : ∀ᵐ A ∂openMatrixLaw W ℓ, (shiftedBandMatrix A z).det≠0 := by
    filter_upwards [ae_open_det_shift_submatrix_ne_zero hW0 (Function.Embedding.refl (Site W ℓ)) z] with A hA
    exact hA
  refine (measure_leastSingularSublevel_le_inverseMoment _ z hA t ht
    (by norm_num : (0:ℝ)<3/4)).trans ?_
  rw [show (2 : ℝ)*(3/4)=(3/2 : ℝ) by norm_num]
  refine (mul_le_mul_of_nonneg_left (h W hW hW2 z hz ℓ) zero_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end NHBandPoisson
