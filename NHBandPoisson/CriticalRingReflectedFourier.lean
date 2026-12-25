module

public import NHBandPoisson.CriticalRingCircleMassReflection
public import NHBandPoisson.CriticalRingExpectedGridFourierLaw
public import NHBandPoisson.RingDiscreteFourierSelection

/-! Reflection conjugates every centered Fourier coordinate.
The expected products therefore have real values. -/

@[expose] public noncomputable section

open AddCircle MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate

namespace NHBandPoisson

private theorem fourier_neg_argument (j : ℤ) (t : UnitAddCircle) :
    fourier j (-t) = fourier (-j) t := by
  simp only [fourier_apply,zsmul_neg,neg_zsmul]

theorem circleMassFourierCoordinate_reflect (j : ℤ) (f : C(UnitAddCircle, ℝ)) :
    circleMassFourierCoordinate j (circleMassReflect f) = conj (circleMassFourierCoordinate j f) := by
  rw [← circleMassFourierCoordinate_neg]
  unfold circleMassFourierCoordinate fourierCoeff
  rw [neg_neg]
  let G (t : UnitAddCircle) := fourier j t*((f t-1:ℝ):ℂ)
  change (∫ t : UnitAddCircle, fourier (-j) t*((f (-t)-1:ℝ):ℂ) ∂haarAddCircle) = ∫ t, G t ∂haarAddCircle
  calc
    _ = ∫ t, G (-t) ∂haarAddCircle := by
      apply integral_congr_ae
      exact ae_of_all _ (fun t ↦ by dsimp only [G]; rw [fourier_neg_argument])
    _ = _ := integral_neg_eq_self G haarAddCircle

theorem blockMassVectorFourierCoordinate_neg {L : ℕ} (j : ℤ) (x : Fin L → ℝ) :
    blockMassVectorFourierCoordinate (-j) x = conj (blockMassVectorFourierCoordinate j x) := by
  unfold blockMassVectorFourierCoordinate
  simp only [neg_neg,Complex.real_smul,map_mul,Complex.conj_ofReal,map_sum,← fourier_neg]

theorem blockMassVectorFourierCoordinate_reflect {L : ℕ} [NeZero L]
    (j : ℤ) (x : Fin L → ℝ) :
    blockMassVectorFourierCoordinate j (reflectBlockMassVector x) =
      conj (blockMassVectorFourierCoordinate j x) := by
  rw [← blockMassVectorFourierCoordinate_neg]
  unfold blockMassVectorFourierCoordinate
  rw [neg_neg]
  let G (b : Fin L) := fourier j (blockCoordinate b : UnitAddCircle)*((x b-1:ℝ):ℂ)
  change ((L:ℝ)⁻¹) • (∑ b : Fin L, fourier (-j) (blockCoordinate b : UnitAddCircle)*((x (-b)-1:ℝ):ℂ)) =
    ((L:ℝ)⁻¹) • ∑ b, G b
  have h : (∑ b : Fin L, G (-b)) = ∑ b, G b := Equiv.sum_comp (Equiv.neg _) G
  rw [← h]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  dsimp only [G]
  rw [coe_blockCoordinate_neg,fourier_neg_argument]

private theorem integral_reflection_product_im_eq_zero {X I : Type*}
    [MeasurableSpace X] (P : ProbabilityMeasure X) (T : X → X)
    (hT : Measurable T) (hP : P.map T = P)
    (s : Finset I) (F : I → X → ℂ) (hF : ∀ i, Measurable (F i))
    (hReflect : ∀ i x, F i (T x) = conj (F i x)) :
    (∫ x, ∏ i ∈ s, F i x ∂(P : Measure X)).im = 0 := by
  let μ := (P : Measure X)
  let G (x : X) := ∏ i ∈ s, F i x
  have hG : Measurable G := Finset.measurable_fun_prod _ fun i _ ↦ hF i
  have hMap : μ.map T = μ := congrArg ProbabilityMeasure.toMeasure hP
  have he : (∫ x, G x ∂μ) = conj (∫ x, G x ∂μ) := by
    calc
      _ = ∫ x, G x ∂μ.map T := by rw [hMap]
      _ = ∫ x, G (T x) ∂μ := integral_map hT.aemeasurable hG.aestronglyMeasurable
      _ = ∫ x, conj (G x) ∂μ := integral_congr_ae
        (ae_of_all _ fun x ↦ by simp only [G,hReflect,map_prod])
      _ = _ := integral_conj
  have h := congrArg Complex.im he
  rw [Complex.conj_im] at h
  linarith only [h]

theorem integral_ringWindowPhysicalMassFourierProduct_im_eq_zero {W L : ℕ} [NeZero L]
    (left : Bool) {U : Set ℂ} (hU : MeasurableSet U) {I : Type*} (s : Finset I) (j : I → ℤ) :
    (∫ x, ∏ i ∈ s, blockMassVectorFourierCoordinate (j i) x
      ∂(ringWindowPhysicalBlockMassProbability W L left U : Measure (Fin L → ℝ))).im = 0 :=
  integral_reflection_product_im_eq_zero _ reflectBlockMassVector (measurable_reflectBlockMassVector L)
    (ringWindowPhysicalBlockMassProbability_map_reflect left hU) s
    (fun i ↦ blockMassVectorFourierCoordinate (j i))
    (fun i ↦ (continuous_blockMassVectorFourierCoordinate (j i)).measurable)
    (fun i x ↦ blockMassVectorFourierCoordinate_reflect (j i) x)

theorem integral_circleMassFourierProduct_im_eq_zero
    (P : ProbabilityMeasure C(UnitAddCircle, ℝ)) (hP : P.map circleMassReflect = P)
    {I : Type*} (s : Finset I) (j : I → ℤ) :
    (∫ f, ∏ i ∈ s, circleMassFourierCoordinate (j i) f ∂(P : Measure C(UnitAddCircle, ℝ))).im = 0 :=
  integral_reflection_product_im_eq_zero P circleMassReflect continuous_circleMassReflect.measurable hP
    s (fun i ↦ circleMassFourierCoordinate (j i))
    (fun i ↦ (continuous_circleMassFourierCoordinate (j i)).measurable)
    (fun i f ↦ circleMassFourierCoordinate_reflect (j i) f)

end NHBandPoisson
