module

public import NHBandPoisson.CrossoverConeRadialHeatExtension
public import NHBandPoisson.CrossoverConeRadialGaussianExpansion
public import NHBandPoisson.GinibreOrbitalVandermondeProducts
public import Mathlib.Data.Nat.Factorial.BigOperators

/-! The confluent Weyl heat density from the identity has mass one.
The integral is evaluated as an alternating determinant of moments of
shifted Gaussians. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

private theorem integrable_crossoverGaussianPow (m : ℝ) (v : ℝ≥0) (n : ℕ) :
    Integrable (fun y : ℝ ↦ y^n) (gaussianReal m v) := by
  refine ((memLp_id_gaussianReal (μ:=m) (v:=v) n).integrable_norm_pow').mono'
    ((continuous_id.pow n).aestronglyMeasurable) ?_
  exact ae_of_all _ (fun y ↦ by rw [norm_pow, id_eq])

private theorem crossoverGaussianPow_moment (m : ℝ) (v : ℝ≥0) (n : ℕ) :
    (∫ y : ℝ, y^n ∂gaussianReal m v) =
      ∑ j ∈ Finset.range (n+1),
        m^j * ((n.choose j : ℝ) * ∫ y : ℝ, y^(n-j) ∂gaussianReal 0 v) := by
  have hS : (gaussianReal 0 v).map (fun y : ℝ ↦ m+y)=gaussianReal m v := by
    simpa only [zero_add] using gaussianReal_map_const_add (μ:=0) (v:=v) m
  have hM : Measurable (fun y : ℝ ↦ m+y) := measurable_const.add measurable_id
  have hF : Continuous (fun y : ℝ ↦ y^n) := continuous_id.pow n
  rw [← hS, integral_map hM.aemeasurable hF.aestronglyMeasurable]
  have hBin (y : ℝ) : (m+y)^n =
      ∑ j ∈ Finset.range (n+1), m^j * ((n.choose j : ℝ) * y^(n-j)) := by
    rw [add_pow]
    exact Finset.sum_congr rfl (fun j _ ↦ by ring)
  simp_rw [hBin]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
  · exact fun j _ ↦ ((integrable_crossoverGaussianPow 0 v (n-j)).const_mul _).const_mul _

private theorem det_crossoverGaussianPowMomentMatrix {k : ℕ} (m : Fin k→ℝ) (v : ℝ≥0) :
    (Matrix.of fun i j : Fin k ↦ ∫ y : ℝ, y^j.val ∂gaussianReal (m i) v).det =
      (Matrix.vandermonde m).det := by
  let C : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦
    if i ≤ j then (j.val.choose i.val : ℝ)*(∫ y : ℝ, y^(j.val-i.val) ∂gaussianReal 0 v) else 0
  have hTri : C.IsUpperTriangular := fun i j h ↦ ite_eq_right (not_le_of_gt h)
  have hDet : C.det=1 := by
    rw [Matrix.det_of_isUpperTriangular hTri]
    simp [C]
  have hMat : (Matrix.of fun i j : Fin k ↦ ∫ y : ℝ, y^j.val ∂gaussianReal (m i) v) =
      Matrix.vandermonde m * C := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.vandermonde_apply, C]
    let f (l : ℕ) := m i ^ l * if l ≤ j.val then
      (j.val.choose l : ℝ) * ∫ y : ℝ, y^(j.val-l) ∂gaussianReal 0 v else 0
    change (∫ y : ℝ, y^j.val ∂gaussianReal (m i) v)=∑ l : Fin k, f l.val
    rw [crossoverGaussianPow_moment, Fin.sum_univ_eq_sum_range]
    calc
      _ = ∑ l ∈ Finset.range (j.val+1), f l := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have h₁ : l ≤ j.val := by simp only [Finset.mem_range] at hl; omega
        simp [f,h₁]
      _ = _ := Finset.sum_subset (Finset.range_subset_range.mpr j.isLt) fun l _ hl ↦ by
        have hj : ¬ l ≤ j.val := by simp only [Finset.mem_range] at hl; omega
        simp [f,hj]
  rw [hMat, Matrix.det_mul, hDet, mul_one]

private theorem det_crossoverAffineWeylSpectrum (k : ℕ) (T c : ℝ) :
    (Matrix.vandermonde (fun i : Fin k ↦ T*((i.val:ℝ)-c))).det =
      T^(∑ i : Fin k, i.val) * ∏ i : Fin k, (i.val.factorial:ℝ) := by
  induction k with
  | zero =>
    rw [Matrix.det_vandermonde]
    simp
  | succ k ih =>
    rw [ginibreVandermonde_det_castSucc, Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    have hF : (∏ i : Fin k, ((k:ℝ)-(i.val:ℝ)))=(k.factorial:ℝ) := by
      calc
        _ = ∏ i : Fin k, ((i.val:ℝ)+1) := by
          symm
          refine Fintype.prod_equiv Fin.revPerm _ _ (fun i ↦ ?_)
          simp only [Fin.revPerm_apply, Fin.val_rev]
          have h₁ : i.val + 1 ≤ k := i.isLt
          rw [Nat.cast_sub h₁, Nat.cast_add, Nat.cast_one]
          ring
        _ = _ := by
          let f (i : ℕ) : ℝ := (i:ℝ)+1
          change (∏ i : Fin k, f i.val)=(k.factorial:ℝ)
          rw [Fin.prod_univ_eq_prod_range]
          dsimp only [f]
          exact_mod_cast Finset.prod_range_add_one_eq_factorial k
    have hProd : (∏ i : Fin k, (T*((k:ℝ)-c)-T*((i.val:ℝ)-c))) = T^k*(k.factorial:ℝ) := by
      simp_rw [show ∀ i : Fin k, T*((k:ℝ)-c)-T*((i.val:ℝ)-c)=T*((k:ℝ)-(i.val:ℝ))
        from fun i ↦ by ring]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hF]
    rw [hProd, pow_add]
    ring

set_option maxHeartbeats 4500000 in
private theorem integral_crossoverWeylVandermonde_gaussian {k : ℕ} {T : ℝ} (hT : 0<T) :
    (∫ y : Fin k→ℝ, (∏ i, gaussianPDFReal 0 T.toNNReal (y i)) *
        (Matrix.vandermonde y).det * crossoverConeWeylDenominator y
        ∂Measure.pi (fun _ : Fin k ↦ (volume:Measure ℝ))) =
      Real.exp (T*ginibreWeylZeroEnergy k/2) *
        (ginibreWeylGaussianMass k*T^crossoverConePositiveRootCount k) := by
  let v := T.toNNReal
  let ρ (j : Fin k) := crossoverConeWeylFrequency j
  let m (j : Fin k) := T*ρ j
  let A (j : Fin k) := Real.exp (T*(ρ j)^2/2)
  let f (j : Fin k) (y : ℝ) : ℂ := (y^j.val : ℝ)
  let g (j : Fin k) (y : ℝ) : ℂ := gaussianPDFReal 0 v y*Real.exp (ρ j*y)
  let B : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ ∫ y : ℝ, y^j.val ∂gaussianReal (m i) v
  have hv : v≠0 := (Real.toNNReal_pos.mpr hT).ne'
  have hP (i j : Fin k) : Integrable (fun y : ℝ ↦ y^i.val * gaussianPDFReal (m j) v y) volume := by
    have h := integrable_crossoverGaussianPow (m j) v i.val
    rw [gaussianReal_of_var_ne_zero _ hv,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at h
    simpa only [toReal_gaussianPDF,smul_eq_mul,mul_comm] using h
  have hShift (i j : Fin k) (y : ℝ) :
      f i y * g j y = ((A j * (y^i.val * gaussianPDFReal (m j) v y):ℝ):ℂ) := by
    simp only [f,g,← Complex.ofReal_mul,v]
    rw [crossoverGaussianPDF_exp_mul_eq_shift hT]
    simp only [zero_add,m,A]
    push_cast
    simp only [mul_zero,zero_add]
    ac_rfl
  have hI (i j : Fin k) : Integrable (fun y ↦ f i y*g j y) volume := by
    simp_rw [hShift]
    exact ((hP i j).const_mul _).ofReal
  have hEntry (i j : Fin k) : (∫ y,f i y*g j y) = ((A j * B j i:ℝ):ℂ) := by
    simp_rw [hShift]
    rw [integral_complex_ofReal, integral_const_mul]
    congr 2
    change (∫ y : ℝ, y^i.val * gaussianPDFReal (m j) v y) = ∫ y : ℝ,y^i.val ∂gaussianReal (m j) v
    rw [integral_gaussianReal_eq_integral_smul hv]
    simp only [smul_eq_mul,mul_comm]
  have hMat : (Matrix.of fun i j ↦ ∫ y,f i y*g j y)=
      (Matrix.of fun i j ↦ A j * B j i).map Complex.ofReal := by
    ext i j
    exact hEntry i j
  have hF (y : Fin k→ℝ) : (Matrix.of fun i j ↦ f j (y i)).det=((Matrix.vandermonde y).det:ℂ) :=
    (Complex.ofRealHom.map_det (Matrix.vandermonde y)).symm
  have hG (y : Fin k→ℝ) : (Matrix.of fun i j ↦ g j (y i)).det =
      (((∏ i, gaussianPDFReal 0 v (y i))*crossoverConeWeylDenominator y : ℝ):ℂ) := by
    let D : Matrix (Fin k) (Fin k) ℝ := Matrix.of (fun i j ↦ Real.exp (ρ i*y j))
    have hG' : (Matrix.of fun i j ↦ g j (y i)) =
        (Matrix.of fun i j ↦ gaussianPDFReal 0 v (y i) * Dᵀ i j).map Complex.ofReal := by
      ext i j
      simp [g,D,Complex.ofReal_mul]
    let E : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ gaussianPDFReal 0 v (y i) * Dᵀ i j
    have hE : (E.map Complex.ofReal).det=(E.det:ℂ) := (Complex.ofRealHom.map_det E).symm
    rw [hG']
    change (E.map Complex.ofReal).det=_
    rw [hE]
    unfold E
    rw [Matrix.det_mul_column, Matrix.det_transpose]
    rfl
  have h := integral_ginibreAlternatingKernel_comp (volume:Measure ℝ) f g hI
  simp_rw [hF,hG,← Complex.ofReal_mul,integral_complex_ofReal] at h
  let E : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ A j*B j i
  have hE : (E.map Complex.ofReal).det=(E.det:ℂ) := (Complex.ofRealHom.map_det E).symm
  rw [hMat] at h
  change _ = (k.factorial:ℂ)*(E.map Complex.ofReal).det at h
  rw [hE] at h
  have hB' : (Matrix.of fun i j ↦ A j * B j i).det =
      (∏ j, A j)*B.det := by
    change (Matrix.of fun i j ↦ A j * Bᵀ i j).det=_
    rw [Matrix.det_mul_row, Matrix.det_transpose]
  have hA : (∏ j, A j)=Real.exp (T*ginibreWeylZeroEnergy k/2) := by
    simp only [A, ← Real.exp_sum, ginibreWeylZeroEnergy, ρ, crossoverConeWeylFrequency]
    congr 1
    rw [← Finset.sum_div, ← Finset.mul_sum]
  have hB : B.det=T^crossoverConePositiveRootCount k * ∏ i : Fin k, (i.val.factorial:ℝ) := by
    rw [show B.det = (Matrix.vandermonde m).det from det_crossoverGaussianPowMomentMatrix m v,
      crossoverConePositiveRootCount_eq_triangularDimension]
    exact det_crossoverAffineWeylSpectrum k T _
  have hE' : E.det=(∏ j, A j)*B.det := hB'
  rw [hE',hA,hB] at h
  have hReal :
      (∫ y : Fin k→ℝ, (Matrix.vandermonde y).det*
        ((∏ i, gaussianPDFReal 0 v (y i))*crossoverConeWeylDenominator y)
        ∂Measure.pi (fun _ : Fin k ↦ (volume:Measure ℝ))) =
      (k.factorial:ℝ)*(Real.exp (T*ginibreWeylZeroEnergy k/2)*
        (T^crossoverConePositiveRootCount k * ∏ i : Fin k, (i.val.factorial:ℝ))) := by
    exact_mod_cast h
  calc
    _ = (∫ y : Fin k→ℝ, (Matrix.vandermonde y).det*
        ((∏ i, gaussianPDFReal 0 v (y i))*crossoverConeWeylDenominator y)
        ∂Measure.pi (fun _ : Fin k ↦ (volume:Measure ℝ))) :=
      integral_congr_ae (ae_of_all _ (fun y ↦ by dsimp only [v]; ring))
    _ = _ := by rw [hReal,ginibreWeylGaussianMass]; ring

/-- Density with respect to flat logarithmic spectral coordinates, starting at
the identity. -/
def crossoverConeIdentityRadialHeatDensity {k : ℕ} (T : ℝ) (y : Fin k→ℝ) : ℝ :=
  crossoverConeContinuousRadialHeatKernel T (0 : Fin k→ℝ) y *
    crossoverConeWeylDenominator y^2

theorem crossoverConeIdentityRadialHeatDensity_nonneg {k : ℕ} {T : ℝ} (hT : 0<T)
    (y : Fin k→ℝ) : 0≤crossoverConeIdentityRadialHeatDensity T y := by
  unfold crossoverConeIdentityRadialHeatDensity crossoverConeContinuousRadialHeatKernel
    crossoverConeRadialHeatFactor crossoverConeGaussianOrbitalFactor
  exact mul_nonneg
    (mul_nonneg
      (div_nonneg (mul_nonneg
        (Finset.prod_nonneg fun _ _ ↦ by positivity)
        (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _))
        (mul_nonneg (ginibreWeylGaussianMass_pos k).le (pow_nonneg hT.le _)))
      (div_nonneg (mul_nonneg (Real.exp_nonneg _) (ginibreOrbitalRealIntegral_nonneg _ _))
        (mul_nonneg (crossoverConeWeylRatio_pos _).le (crossoverConeWeylRatio_pos _).le)))
    (sq_nonneg _)

theorem continuous_crossoverConeIdentityRadialHeatDensity {k : ℕ} (T : ℝ) :
    Continuous (crossoverConeIdentityRadialHeatDensity (k:=k) T) := by
  have hD : Continuous (crossoverConeWeylDenominator (k:=k)) := by
    unfold crossoverConeWeylDenominator
    exact (continuous_matrix fun i j ↦ Real.continuous_exp.comp
      ((continuous_apply j).const_mul _)).matrix_det
  exact ((continuous_crossoverConeContinuousRadialHeatKernel T).comp
    ((continuous_const : Continuous (fun _ : Fin k→ℝ ↦ (0 : Fin k→ℝ))).prodMk continuous_id)).mul (hD.pow 2)

theorem integral_crossoverConeIdentityRadialHeatDensity_eq_one {k : ℕ} {T : ℝ} (hT : 0<T) :
    (∫ y,crossoverConeIdentityRadialHeatDensity (k:=k) T y
      ∂Measure.pi (fun _ : Fin k ↦ (volume:Measure ℝ)))=1 := by
  have hDen : (ginibreWeylGaussianMass k*T^crossoverConePositiveRootCount k)≠0 :=
    (mul_pos (ginibreWeylGaussianMass_pos k) (pow_pos hT _)).ne'
  have hExp : Real.exp (-T*ginibreWeylZeroEnergy k/2) =
      (Real.exp (T*ginibreWeylZeroEnergy k/2))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  have hRead (y : Fin k→ℝ) : crossoverConeIdentityRadialHeatDensity T y =
      (Real.exp (-T*ginibreWeylZeroEnergy k/2)/
        (ginibreWeylGaussianMass k*T^crossoverConePositiveRootCount k)) *
      ((∏ i, gaussianPDFReal 0 T.toNNReal (y i))*(Matrix.vandermonde y).det*
        crossoverConeWeylDenominator y) := by
    unfold crossoverConeIdentityRadialHeatDensity crossoverConeContinuousRadialHeatKernel
      crossoverConeGaussianOrbitalFactor crossoverConeRadialHeatFactor
    simp only [Pi.zero_apply, zero_div,crossoverConeWeylRatio_zero,one_mul]
    rw [show (fun _ : Fin k ↦ (0:ℝ))=0 from rfl, ginibreOrbitalRealIntegral_zero_right]
    simp only [mul_one, gaussianPDFReal_def, Real.coe_toNNReal _ hT.le, sub_zero,zero_pow
      (by norm_num : (2:ℕ)≠0),neg_zero,zero_div,Real.exp_zero,Finset.prod_const_one]
    rw [crossoverConeWeylDenominator_eq_vandermonde_mul_ratio]
    field_simp [hDen,(crossoverConeWeylRatio_pos y).ne']
  simp_rw [hRead]
  rw [integral_const_mul, integral_crossoverWeylVandermonde_gaussian hT, hExp]
  field_simp [hDen, Real.exp_ne_zero, (ginibreWeylGaussianMass_pos k).ne']

/-- The analytic radial law from the identity is a probability in every rank. -/
def crossoverConeIdentityRadialHeatLaw {k : ℕ} {T : ℝ} (hT : 0<T) :
    ProbabilityMeasure (Fin k→ℝ) := by
  let ν := Measure.pi (fun _ : Fin k ↦ (volume:Measure ℝ))
  let F := crossoverConeIdentityRadialHeatDensity (k:=k) T
  have h := integral_crossoverConeIdentityRadialHeatDensity_eq_one (k:=k) hT
  have hI : Integrable F ν := Integrable.of_integral_ne_zero (by rw [h]; norm_num)
  refine ⟨ν.withDensity (fun y ↦ ENNReal.ofReal (F y)),⟨?_⟩⟩
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (crossoverConeIdentityRadialHeatDensity_nonneg hT)),
    h,ENNReal.ofReal_one]

end NHBandPoisson
