module

public import NHBandPoisson.GinibreWishartDirectionConcentration
public import NHBandPoisson.ComplexWishartDensityCoordinates

/-! A finite polarization test gives an exponential bound for the full Wishart matrix. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set Filter
open scoped BigOperators Matrix Matrix.Norms.Elementwise Topology ComplexConjugate

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ

private theorem star_wishartSingle (i : F) (a : ℂ) :
    star (Pi.single i a : F → ℂ) = Pi.single i (conj a) := by
  ext j
  by_cases h : j=i <;> simp [h]

theorem ginibreWishartQuadraticValue_single (R : M) (i : F) :
    ginibreWishartQuadraticValue (Pi.single i 1) R = (R i i).re := by
  rw [ginibreWishartQuadraticValue,star_wishartSingle,Matrix.mulVec_single_one]
  simp [Matrix.col]

private theorem ginibreWishartQuadraticValue_pair (R : M) (i j : F) (a b : ℂ) :
    ginibreWishartQuadraticValue (Pi.single i a + Pi.single j b) R =
      (conj a * (R i i*a + R i j*b) + conj b * (R j i*a + R j j*b)).re := by
  rw [ginibreWishartQuadraticValue,star_add,star_wishartSingle,star_wishartSingle,
    Matrix.mulVec_add,add_dotProduct,single_dotProduct,single_dotProduct]
  simp only [Matrix.mulVec_single]
  congr 1

def ginibreWishartPairScale : ℂ := (Real.sqrt (1/2:ℝ) : ℂ)

private theorem ginibreWishartPairScale_sq : (Real.sqrt (1/2:ℝ))^2 = 1/2 :=
  Real.sq_sqrt (by norm_num)

private theorem norm_sq_ginibreWishartPairScale : ‖ginibreWishartPairScale‖^2 = 1/2 := by
  rw [ginibreWishartPairScale,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),ginibreWishartPairScale_sq]

def ginibreWishartPairDirection (imaginary : Bool) (i j : F) : F → ℂ :=
  if i=j then Pi.single i 1
  else Pi.single i ginibreWishartPairScale +
    Pi.single j (if imaginary then ginibreWishartPairScale*Complex.I else ginibreWishartPairScale)

theorem directionLengthSq_wishartSingle (i : F) :
    directionLengthSq (Pi.single i 1) = 1 := by
  unfold directionLengthSq
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem directionLengthSq_wishartPair (c : Bool) (i j : F) :
    directionLengthSq (ginibreWishartPairDirection c i j) = 1 := by
  by_cases h : i=j
  · simp only [ginibreWishartPairDirection,ite_eq_left h]
    exact directionLengthSq_wishartSingle i
  rw [ginibreWishartPairDirection,ite_eq_right h]
  let b := if c then ginibreWishartPairScale*Complex.I else ginibreWishartPairScale
  have hb : ‖b‖^2 = 1/2 := by
    cases c <;> simp [b,norm_sq_ginibreWishartPairScale]
  change (∑ a : F, ‖(Pi.single i ginibreWishartPairScale + Pi.single j b : F → ℂ) a‖^2) = 1
  have hTerm (a : F) :
      ‖(Pi.single i ginibreWishartPairScale + Pi.single j b : F → ℂ) a‖^2 =
        (if a=i then ‖ginibreWishartPairScale‖^2 else 0)+(if a=j then ‖b‖^2 else 0) := by
    by_cases ha : a=i
    · subst a
      simp [h]
    · by_cases h' : a=j
      · subst a
        simp [ha]
      · simp [ha,h']
  simp only [hTerm,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    norm_sq_ginibreWishartPairScale,hb]
  norm_num

theorem ginibreWishartQuadraticValue_realPair (R : M) (hR : R.IsHermitian)
    {i j : F} (h : i≠j) :
    ginibreWishartQuadraticValue (ginibreWishartPairDirection false i j) R =
      ((R i i).re+(R j j).re)/2+(R i j).re := by
  have hji : R j i = conj (R i j) := by
    simpa only [Matrix.conjTranspose_apply,Complex.star_def] using (hR.apply j i).symm
  rw [ginibreWishartPairDirection,ite_eq_right h]
  simp only [Bool.false_eq_true,ite_false,ginibreWishartQuadraticValue_pair,hji,
    ginibreWishartPairScale,Complex.conj_ofReal,Complex.mul_re,Complex.add_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.conj_re,zero_mul,mul_zero,sub_zero]
  nlinarith only [ginibreWishartPairScale_sq,
    congrArg (fun x : ℝ ↦ x * ((R i i).re + (R j j).re + 2*(R i j).re)) ginibreWishartPairScale_sq]

theorem ginibreWishartQuadraticValue_imaginaryPair (R : M) (hR : R.IsHermitian)
    {i j : F} (h : i≠j) :
    ginibreWishartQuadraticValue (ginibreWishartPairDirection true i j) R =
      ((R i i).re+(R j j).re)/2-(R i j).im := by
  have hji : R j i = conj (R i j) := by
    simpa only [Matrix.conjTranspose_apply,Complex.star_def] using (hR.apply j i).symm
  rw [ginibreWishartPairDirection,ite_eq_right h]
  simp only [ite_true,ginibreWishartQuadraticValue_pair,hji,
    ginibreWishartPairScale,Complex.conj_re,Complex.conj_im,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    zero_mul,mul_zero,sub_zero,zero_sub,mul_one,add_zero,zero_add]
  nlinarith only [ginibreWishartPairScale_sq,
    congrArg (fun x : ℝ ↦ x * ((R i i).re + (R j j).re - 2*(R i j).im)) ginibreWishartPairScale_sq]

theorem ae_ginibreScaledWishartLaw_isHermitian (w : ℝ) (r k : ℕ) :
    ∀ᵐ R ∂ginibreScaledWishartLaw w r k, R.IsHermitian := by
  unfold ginibreScaledWishartLaw
  have hHerm : MeasurableSet {R : Matrix (Fin k) (Fin k) ℂ | R.IsHermitian} :=
    (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).measurableSet
  have hf : Measurable (fun R : Matrix (Fin k) (Fin k) ℂ ↦ (w⁻¹:ℝ) • R) :=
    (continuous_id.const_smul w⁻¹).measurable
  rw [ae_map_iff hf.aemeasurable hHerm]
  filter_upwards [ae_complexWishartLaw_isHermitian r k] with R hR
  exact hR.smul (show IsSelfAdjoint (w⁻¹ : ℝ) from rfl)

private theorem dist_ginibreWishart_lt_of_pair_tests (R : M) (hR : R.IsHermitian) {ε : ℝ}
    (hε : 0 < ε)
    (hTest : ∀ (c : Bool) (i j : F),
      |ginibreWishartQuadraticValue (ginibreWishartPairDirection c i j) R-1| < ε) :
    dist R 1 < 4*ε := by
  have hEntry : ∀ i : F, |(R i i).re-1| < ε := by
    intro i
    simpa only [ginibreWishartPairDirection,ite_true,ginibreWishartQuadraticValue_single] using
      hTest false i i
  apply (dist_pi_lt_iff (by positivity : 0 < 4*ε)).mpr
  intro i
  apply (dist_pi_lt_iff (by positivity : 0 < 4*ε)).mpr
  intro j
  by_cases h : i=j
  · subst j
    have hi : (R i i).im = 0 := by
      have hh := congrArg Complex.im (hR.apply i i)
      simp only [Complex.star_def,Complex.conj_im] at hh
      linarith
    rw [Matrix.one_apply_eq,dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,hi,sub_zero,abs_zero,add_zero]
    linarith [hEntry i]
  · rw [Matrix.one_apply_ne h,dist_zero_right]
    have hRe := hTest false i j
    have hIm := hTest true i j
    rw [ginibreWishartQuadraticValue_realPair R hR h,abs_lt] at hRe
    rw [ginibreWishartQuadraticValue_imaginaryPair R hR h,abs_lt] at hIm
    have h₁ := abs_lt.mp (hEntry i)
    have h₂ := abs_lt.mp (hEntry j)
    have h₃ : |(R i j).re| < 2*ε := abs_lt.mpr ⟨by linarith [hRe.1,h₁.2,h₂.2],
      by linarith [hRe.2,h₁.1,h₂.1]⟩
    have h₄ : |(R i j).im| < 2*ε := abs_lt.mpr ⟨by linarith [hIm.2,h₁.1,h₂.1],
      by linarith [hIm.1,h₁.2,h₂.2]⟩
    exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by linarith)

/-- Exponential concentration of a scaled rectangular Wishart about the identity in entry norm. -/
theorem measureReal_ginibreWishart_matrix_far (r : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    (ginibreScaledWishartLaw (r+1) (r+1) k).real {R : M | 4*ε ≤ dist R 1} ≤
      (2*(k:ℝ)^2)*(
        Real.exp (-((ε-Real.log (1+ε))*(r+1))) +
          Real.exp (-((-ε-Real.log (1-ε))*(r+1)))) := by
  let v (a : Bool × F × F) := ginibreWishartPairDirection a.1 a.2.1 a.2.2
  have h := measureReal_ginibreWishart_finite_directions_far r v
    (fun a ↦ directionLengthSq_wishartPair a.1 a.2.1 a.2.2) hε hε₁
  let ν := ginibreScaledWishartLaw (r+1) (r+1) k
  let _ : IsProbabilityMeasure ν := by
    let w : ℝ := r+1
    have hf : Measurable (fun R : M ↦ (w⁻¹:ℝ) • R) := (continuous_id.const_smul w⁻¹).measurable
    exact (Measure.isProbabilityMeasure_map_iff (μ := complexWishartLaw (r+1) k)
      hf.aemeasurable).mpr inferInstance
  have hCard : (Fintype.card (Bool × F × F):ℝ) = 2*(k:ℝ)^2 := by
    simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [hCard] at h
  apply le_trans _ h
  apply ENNReal.toReal_mono (measure_ne_top ν _)
  apply measure_mono_ae
  filter_upwards [ae_ginibreScaledWishartLaw_isHermitian (r+1) (r+1) k] with R hR
  intro hDist
  change 4*ε ≤ dist R 1 at hDist
  by_contra hBad
  push Not at hBad
  exact (not_lt_of_ge hDist) (dist_ginibreWishart_lt_of_pair_tests R hR hε
    (fun c i j ↦ hBad (c,i,j)))

/-- The probability that any of finitely many independent radii leaves the identity chart. -/
theorem measureReal_ginibreWishart_field_far {J : Type*} [Fintype J] (r : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    (Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (r+1) (r+1) k)).real
      {R : J → M | ∃ i, 4*ε ≤ dist (R i) 1} ≤
      ((Fintype.card J:ℝ)*(2*(k:ℝ)^2))*(
        Real.exp (-((ε-Real.log (1+ε))*(r+1))) +
          Real.exp (-((-ε-Real.log (1-ε))*(r+1)))) := by
  let ν := ginibreScaledWishartLaw (r+1) (r+1) k
  let μ := Measure.pi (fun _ : J ↦ ν)
  let A : Set M := {R | 4*ε ≤ dist R 1}
  let _ : IsProbabilityMeasure ν := by
    let w : ℝ := r+1
    have hf : Measurable (fun R : M ↦ (w⁻¹:ℝ) • R) := (continuous_id.const_smul w⁻¹).measurable
    exact (Measure.isProbabilityMeasure_map_iff (μ := complexWishartLaw (r+1) k)
      hf.aemeasurable).mpr inferInstance
  have hDist : Continuous (fun R : M ↦ dist R (1:M)) :=
    continuous_id.dist continuous_const
  have hA : MeasurableSet A := hDist.measurable measurableSet_Ici
  have hSet : {R : J → M | ∃ i, 4*ε ≤ dist (R i) 1} = ⋃ i : J, (fun R : J → M ↦ R i) ⁻¹' A := by
    ext R
    simp [A]
  have h (i : J) : μ.real ((fun R : J → M ↦ R i) ⁻¹' A) = ν.real A := by
    have hm := measurePreserving_eval (μ := fun _ : J ↦ ν) i
    rw [← map_measureReal_apply hm.measurable hA]
    exact congrArg (fun t : Measure M ↦ t.real A) hm.map_eq
  rw [hSet]
  change μ.real _ ≤ _
  calc
    _ ≤ ∑ i : J, μ.real ((fun R : J → M ↦ R i) ⁻¹' A) := measureReal_iUnion_fintype_le _
    _ = (Fintype.card J:ℝ)*ν.real A := by
      simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (measureReal_ginibreWishart_matrix_far r hε hε₁) (by positivity)

end NHBandPoisson
