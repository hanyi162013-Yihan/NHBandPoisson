module

public import NHBandPoisson.ComplexUnitaryHaar
public import NHBandPoisson.GaussianBlockMassLaw
public import NHBandPoisson.GaussianRowGramNonsingular

/-! A first-column decomposition for a complex Gaussian Gram matrix. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace NHBandPoisson

def complexWishartColumnGram {I J : Type*} [Fintype I] (x : Matrix J I ℂ) : Matrix J J ℂ :=
  xᵀᴴ * xᵀ

def complexWishartLaw (n k : ℕ) : Measure (Matrix (Fin k) (Fin k) ℂ) :=
  (circularGaussianRowArrayLaw (Fin k) (Fin n) (1/2)).map complexWishartColumnGram

theorem continuous_complexWishartColumnGram {I J : Type*} [Fintype I] :
    Continuous (complexWishartColumnGram (I := I) (J := J)) :=
  continuous_id.matrix_transpose.matrix_conjTranspose.matrix_mul continuous_id.matrix_transpose

instance (n k : ℕ) : IsProbabilityMeasure (complexWishartLaw n k) :=
  (isProbabilityMeasure_map_iff continuous_complexWishartColumnGram.measurable.aemeasurable).mpr
    inferInstance

private theorem complexWishartColumnGram_unitary {I J : Type*} [Fintype I] [DecidableEq I]
    (U : ComplexUnitary I) (x : Matrix J I ℂ) :
    complexWishartColumnGram (fun j ↦ U.val *ᵥ x j) = complexWishartColumnGram x := by
  have h : (fun j ↦ U.val *ᵥ x j : Matrix J I ℂ)ᵀ = U.val*xᵀ := by
    ext i j
    rfl
  unfold complexWishartColumnGram
  rw [h,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U.valᴴ U.val xᵀ,
    complexUnitary_conjTranspose_mul,Matrix.one_mul]

private theorem measurePreserving_leftUnitary_circularGaussianRowArray
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (σ : ℝ≥0) (U : ComplexUnitary I) :
    MeasurePreserving (fun x : Matrix J I ℂ ↦ fun j ↦ U.val *ᵥ x j)
      (circularGaussianRowArrayLaw J I σ) (circularGaussianRowArrayLaw J I σ) := by
  have hm : Measurable (fun x : I → ℂ ↦ U.val *ᵥ x) :=
    (continuous_const.matrix_mulVec continuous_id).measurable
  refine ⟨Measurable.of_eval (fun j ↦ hm.comp (measurable_pi_apply j)),?_⟩
  let ν := Measure.pi (fun _ : I ↦ circularGaussian σ)
  let f (x : I → ℂ) := U.val *ᵥ x
  change (Measure.pi (fun _ : J ↦ ν)).map (fun x : J → I → ℂ ↦ fun j ↦ f (x j)) =
    Measure.pi (fun _ : J ↦ ν)
  have h : ν.map f = ν := map_circularGaussian_pi_mulVec σ U.val (complexUnitary_mul_conjTranspose U)
  let _ : IsProbabilityMeasure (ν.map f) := (isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  exact (Measure.pi_map_pi (μ := fun _ : J ↦ ν) (f := fun _ ↦ f) (fun _ ↦ hm.aemeasurable)).trans
    (congrArg (fun μ : Measure (I → ℂ) ↦ Measure.pi (fun _ : J ↦ μ)) h)

def alignedGaussianColumn (n : ℕ) (r : ℝ) : Fin (n+1) → ℂ :=
  Pi.single 0 (Real.sqrt r : ℂ)

private theorem continuous_alignedGaussianColumn (n : ℕ) :
    Continuous (alignedGaussianColumn n) := by
  apply continuous_pi
  intro i
  by_cases h : i = 0
  · subst i
    simpa only [alignedGaussianColumn,Pi.single_eq_same,Function.comp_def] using
      Complex.continuous_ofReal.comp Real.continuous_sqrt
  · simpa only [alignedGaussianColumn,Pi.single_eq_of_ne h] using
      (continuous_const : Continuous (fun _ : ℝ ↦ (0:ℂ)))

private theorem exists_unitary_mulVec_eq_alignedGaussianColumn {n : ℕ}
    (g : Fin (n+1) → ℂ) :
    ∃ U : ComplexUnitary (Fin (n+1)),
      U.val *ᵥ g = alignedGaussianColumn n (directionLengthSq g) := by
  by_cases h : g = 0
  · refine ⟨1,?_⟩
    rw [h,Matrix.mulVec_zero]
    ext i
    simp [alignedGaussianColumn,directionLengthSq]
  have hE : 0 < directionLengthSq g := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    have hh : ‖g i‖^2 ≤ directionLengthSq g :=
      Finset.single_le_sum (f := fun j ↦ ‖g j‖^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    exact (sq_pos_of_pos (norm_pos_iff.mpr hi)).trans_le hh
  let c := Real.sqrt (directionLengthSq g)
  have hc : 0 < c := Real.sqrt_pos_of_pos hE
  have hc₂ : c^2 = directionLengthSq g := Real.sq_sqrt hE.le
  let v (i : Fin (n+1)) := (c:ℂ)⁻¹ * g i
  have hv : directionLengthSq v = 1 := by
    simp only [directionLengthSq,v,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hc.le,
      mul_pow,← Finset.mul_sum]
    change c⁻¹^2 * directionLengthSq g = 1
    rw [← hc₂,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hc.ne')]
  have hw : directionLengthSq (Pi.single (0 : Fin (n+1)) (1:ℂ)) = 1 := by
    rw [directionLengthSq,Finset.sum_eq_single (0 : Fin (n+1))]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  obtain ⟨U,hU⟩ := exists_complexUnitary_mulVec_eq hv hw
  have hG : g = (c:ℂ) • v := by
    funext i
    change g i = (c:ℂ) * ((c:ℂ)⁻¹*g i)
    rw [← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast hc.ne'),one_mul]
  refine ⟨U,?_⟩
  conv_lhs => rw [hG]
  rw [Matrix.mulVec_smul,hU]
  ext i
  by_cases hi : i = 0 <;> simp [hi,alignedGaussianColumn,c]

set_option maxHeartbeats 2000000 in
theorem lintegral_complexWishartLaw_firstColumn (n k : ℕ)
    {F : Matrix (Fin (k+1)) (Fin (k+1)) ℂ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ A, F A ∂complexWishartLaw (n+1) (k+1)) =
      ∫⁻ r, (∫⁻ x : Matrix (Fin k) (Fin (n+1)) ℂ,
        F (complexWishartColumnGram (Fin.cons (alignedGaussianColumn n r) x))
          ∂circularGaussianRowArrayLaw (Fin k) (Fin (n+1)) (1/2)) ∂gammaMeasure (n+1) 1 := by
  let G := Fin (n+1) → ℂ
  let Y := Matrix (Fin k) (Fin (n+1)) ℂ
  let μ := Measure.pi (fun _ : Fin (n+1) ↦ circularGaussian (1/2))
  let ν := circularGaussianRowArrayLaw (Fin k) (Fin (n+1)) (1/2)
  let C (p : G × Y) : Matrix (Fin (k+1)) (Fin (n+1)) ℂ := Fin.cons p.1 p.2
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) ↦ G) 0
  have hE := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) ↦ μ) 0).symm E
  have hEC : (E.symm : G × Y → Matrix (Fin (k+1)) (Fin (n+1)) ℂ) = C := by
    funext p j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · exact congrArg Prod.fst (E.apply_symm_apply p)
    · exact congrArg (fun p : G × Y ↦ p.2 i) (E.apply_symm_apply p)
  rw [hEC] at hE
  let D := F ∘ complexWishartColumnGram (I := Fin (n+1)) (J := Fin (k+1))
  have hD : Measurable D := hF.comp continuous_complexWishartColumnGram.measurable
  rw [complexWishartLaw,lintegral_map hF continuous_complexWishartColumnGram.measurable]
  change (∫⁻ x, D x ∂Measure.pi (fun _ : Fin (k+1) ↦ μ)) = _
  rw [← hE.lintegral_comp hD]
  change (∫⁻ p : G × Y, (D ∘ C) p ∂μ.prod ν) = _
  have hC : Measurable C := hE.measurable
  have hDC : Measurable (D ∘ C) := hD.comp hC
  rw [lintegral_prod (μ := μ) (ν := ν) (D ∘ C) hDC.aemeasurable]
  let A (p : ℝ × Y) := D (C (alignedGaussianColumn n p.1,p.2))
  have hA : Measurable A := (hD.comp hE.measurable).comp
    (((continuous_alignedGaussianColumn n).measurable.comp measurable_fst).prodMk measurable_snd)
  let K (r : ℝ) := ∫⁻ x, A (r,x) ∂ν
  have hK : Measurable K := hA.lintegral_prod_right'
  have hAlign (g : G) : (∫⁻ x, D (C (g,x)) ∂ν) = K (directionLengthSq g) := by
    obtain ⟨U,hU⟩ := exists_unitary_mulVec_eq_alignedGaussianColumn g
    let T (x : Y) : Y := fun j ↦ U.val *ᵥ x j
    have hT := measurePreserving_leftUnitary_circularGaussianRowArray (J := Fin k) (1/2) U
    let r := directionLengthSq g
    let L (x : Y) := A (r,x)
    have hL : Measurable L := hA.comp (measurable_const.prodMk measurable_id)
    have he (x : Y) : C (alignedGaussianColumn n r,T x) =
        fun j ↦ U.val *ᵥ C (g,x) j := by
      funext j
      refine Fin.cases ?_ (fun _ ↦ rfl) j
      exact hU.symm
    calc
      _ = ∫⁻ x, L (T x) ∂ν := by
        apply lintegral_congr
        intro x
        change D (C (g,x)) = D (C (alignedGaussianColumn n r,T x))
        rw [he]
        exact congrArg F (complexWishartColumnGram_unitary U (C (g,x))).symm
      _ = _ := hT.lintegral_comp hL
  change (∫⁻ g, ∫⁻ x, D (C (g,x)) ∂ν ∂μ) = _
  simp_rw [hAlign]
  exact lintegral_standardGaussianBlockMass n hK

end NHBandPoisson
