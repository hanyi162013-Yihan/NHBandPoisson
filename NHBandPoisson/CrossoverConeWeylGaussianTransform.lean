module

public import NHBandPoisson.CrossoverConeWeylChamberKernel
public import NHBandPoisson.CrossoverConeRadialLaplacian
public import NHBandPoisson.EuclideanGaussianDensity

/-! On permutation-invariant tests the analytic Weyl transition is
the ordinary Gaussian transition conjugated by the Weyl denominator. -/

@[expose] public noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "X[" k "]" => Fin k → ℝ
local notation "μ[" k "]" => Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ))

theorem crossoverConeCoordinateGaussian_eq_withDensity {k : ℕ} {T : ℝ} (hT : 0 < T) (x : X[k]) :
    Measure.pi (fun i ↦ gaussianReal (x i) T.toNNReal) = μ[k].withDensity
      (fun y ↦ ENNReal.ofReal (∏ i, gaussianPDFReal (x i) T.toNNReal (y i))) := by
  have hv := (Real.toNNReal_pos.mpr hT).ne'
  simp_rw [gaussianReal_of_var_ne_zero _ hv]
  exact pi_withDensity_ofReal_product (fun _ : Fin k ↦ volume)
    (fun i ↦ gaussianPDFReal (x i) T.toNNReal)
    (fun i ↦ integrable_gaussianPDFReal (x i) T.toNNReal)
    (fun i ↦ gaussianPDFReal_nonneg (x i) T.toNNReal)

set_option maxHeartbeats 2500000 in
theorem integral_crossoverConeWeylRadialKernel_eq_gaussian_transform {k : ℕ} {T : ℝ}
    (hT : 0 < T) {x : X[k]} (hx : StrictMono x) (f : X[k] → ℝ) (hf : Measurable f)
    (hSym : ∀ y (σ : Equiv.Perm (Fin k)), f (y ∘ σ) = f y)
    {C : ℝ} (hB : ∀ y, ‖crossoverConeWeylDenominator y * f y‖ ≤ C) :
    (∫ y, f y ∂crossoverConeWeylRadialKernel k T x) =
      (Real.exp (-T*ginibreWeylZeroEnergy k/2) / crossoverConeWeylDenominator x) *
      ∫ y, crossoverConeWeylDenominator y * f y ∂Measure.pi (fun i ↦ gaussianReal (x i) T.toNNReal) := by
  let F (y : X[k]) := crossoverConeWeylDenominator y * f y
  let c (σ : Equiv.Perm (Fin k)) : ℝ := (↑(Equiv.Perm.sign σ) : ℤ)
  let G (σ : Equiv.Perm (Fin k)) (y : X[k]) :=
    ∏ i, gaussianPDFReal (x (σ i)) T.toNNReal (y i)
  let ν (σ : Equiv.Perm (Fin k)) := Measure.pi (fun i ↦ gaussianReal (x (σ i)) T.toNNReal)
  let ν₀ := Measure.pi (fun i ↦ gaussianReal (x i) T.toNNReal)
  have hF : Measurable F := (contDiff_crossoverConeWeylDenominator (n := 0)).continuous.measurable.mul hf
  have hAlt (y : X[k]) (σ : Equiv.Perm (Fin k)) : F (y ∘ σ) = c σ * F y := by
    have hW : crossoverConeWeylDenominator (y ∘ σ) = c σ * crossoverConeWeylDenominator y :=
      Matrix.det_permute' σ (Matrix.of fun i j : Fin k ↦
        Real.exp (((i.val:ℝ)-ginibreWeylFrequencyCenter k)*y j))
    dsimp only [F]
    rw [hSym,hW,mul_assoc]
  have hG (σ : Equiv.Perm (Fin k)) : Measurable (G σ) :=
    Finset.measurable_prod _ fun i _ ↦ (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply i)
  have hG₀ (σ : Equiv.Perm (Fin k)) (y : X[k]) : 0 ≤ G σ y :=
    Finset.prod_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _
  have hν (σ : Equiv.Perm (Fin k)) : ν σ = μ[k].withDensity (fun y ↦ ENNReal.ofReal (G σ y)) :=
    crossoverConeCoordinateGaussian_eq_withDensity hT (x ∘ σ)
  have hFInt (σ : Equiv.Perm (Fin k)) : Integrable F (ν σ) :=
    (integrable_const C).mono' hF.aestronglyMeasurable (ae_of_all _ hB)
  have hTermInt (σ : Equiv.Perm (Fin k)) : Integrable (fun y ↦ c σ * (G σ y * F y)) μ[k] := by
    have h := hFInt σ
    rw [hν,integrable_withDensity_iff_integrable_smul' ((hG σ).ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h
    exact (h.congr (ae_of_all _ fun y ↦ by
      dsimp only
      rw [ENNReal.toReal_ofReal (hG₀ σ y),smul_eq_mul])).const_mul _
  have hTerm (σ : Equiv.Perm (Fin k)) :
      (∫ y, c σ * (G σ y * F y) ∂μ[k]) = ∫ y, F y ∂ν₀ := by
    have hMap : ν₀.map (fun y ↦ y ∘ σ) = ν σ := by
      have h := Measure.pi_map_piCongrLeft σ.symm (fun i ↦ gaussianReal (x (σ i)) T.toNNReal)
      have hE : (MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) σ.symm : X[k] → X[k]) =
          fun y ↦ y ∘ σ := by
        funext y i
        rw [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_eq_cast]
        rfl
      simpa only [hE,Equiv.apply_symm_apply] using h
    have hWeighted : (∫ y, G σ y * F y ∂μ[k]) = ∫ y, F y ∂ν σ := by
      rw [hν,integral_withDensity_eq_integral_toReal_smul ((hG σ).ennreal_ofReal)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp only
        rw [ENNReal.toReal_ofReal (hG₀ σ y),smul_eq_mul])
    have hs : c σ * c σ = 1 := by
      rcases Int.isUnit_eq_one_or (Equiv.Perm.sign σ).isUnit with h | h <;> simp [c,h]
    have hM : Measurable (fun y : X[k] ↦ y ∘ σ) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i)
    rw [integral_const_mul,hWeighted,← hMap,integral_map hM.aemeasurable hF.aestronglyMeasurable]
    simp_rw [hAlt,integral_const_mul]
    rw [← mul_assoc,hs,one_mul]
  have hExpansion (y : X[k]) :
      crossoverConeWeylRadialDensity T x y * f y =
        (Real.exp (-T*ginibreWeylZeroEnergy k/2)/((k.factorial:ℝ)*crossoverConeWeylDenominator x)) *
          ∑ σ, c σ * (G σ y * F y) := by
    have hDet : crossoverConeGaussianAlternant T x y = ∑ σ, c σ * G σ y := by
      unfold crossoverConeGaussianAlternant
      rw [← Matrix.det_transpose]
      simp only [Matrix.det_apply',Matrix.transpose_apply,Matrix.of_apply,c,G]
    unfold crossoverConeWeylRadialDensity
    rw [hDet]
    simp only [F]
    rw [mul_assoc,mul_assoc (∑ σ, c σ * G σ y),Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun σ _ ↦ by ring
  rw [crossoverConeWeylRadialKernel_apply,integral_withDensity_eq_integral_toReal_smul
    ((measurable_crossoverConeWeylRadialDensity_right T x).ennreal_ofReal)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (crossoverConeWeylRadialDensity_nonneg hT hx _),smul_eq_mul,hExpansion]
  rw [integral_const_mul,integral_finsetSum _ (fun σ _ ↦ hTermInt σ)]
  simp_rw [hTerm]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  have hn : (k.factorial:ℝ) ≠ 0 := by positivity
  have hd := (crossoverConeWeylDenominator_pos hx).ne'
  field_simp
  rfl

theorem integral_crossoverConeWeylChamberKernel_eq_gaussian_transform {k : ℕ} {T : ℝ}
    (hT : 0 < T) (x : CrossoverWeylChamber k) (f : X[k] → ℝ) (hf : Measurable f)
    (hSym : ∀ y (σ : Equiv.Perm (Fin k)), f (y ∘ σ) = f y)
    {C : ℝ} (hB : ∀ y, ‖crossoverConeWeylDenominator y * f y‖ ≤ C) :
    (∫ y : CrossoverWeylChamber k, f y.val ∂crossoverConeWeylChamberKernel k T x) =
      (Real.exp (-T*ginibreWeylZeroEnergy k/2) / crossoverConeWeylDenominator x.val) *
      ∫ y, crossoverConeWeylDenominator y * f y ∂Measure.pi (fun i ↦ gaussianReal (x.val i) T.toNNReal) := by
  have hF : Measurable (fun y : CrossoverWeylChamber k ↦ f y.val) := hf.comp measurable_subtype_coe
  rw [crossoverConeWeylChamberKernel_apply,integral_map
    (measurable_crossoverWeylChamberSort k).aemeasurable
    hF.aestronglyMeasurable]
  have h : (∫ y, f (crossoverWeylChamberSort k y).val ∂crossoverConeWeylRadialKernel k T x.val) =
      ∫ y, f y ∂crossoverConeWeylRadialKernel k T x.val := by
    apply integral_congr_ae
    filter_upwards [ae_crossoverConeWeylRadialKernel_injective T x.val] with y hy
    rw [crossoverWeylChamberSort_val hy,hSym]
  rw [h,integral_crossoverConeWeylRadialKernel_eq_gaussian_transform hT x.property f hf hSym hB]

end NHBandPoisson
