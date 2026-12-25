module

public import NHBandPoisson.CrossoverConeGaussianAlternant
public import NHBandPoisson.GinibreOrbitalRealHCIZ
public import Mathlib.Data.Fin.Tuple.Sort

/-! The Weyl transform of the Gaussian alternating kernel is a
probability law for logarithmic eigenvalues, represented symmetrically
on the full coordinate space. -/

@[expose] public noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace NHBandPoisson

def crossoverConeGaussianOrbitalFactor {k : ℕ} (T : ℝ) (x y : Fin k→ℝ) : ℝ :=
  (∏ i,(Real.sqrt (2*Real.pi*T))⁻¹*Real.exp (-(y i)^2/(2*T))) *
    (∏ j,Real.exp (-(x j)^2/(2*T)))

theorem crossoverConeGaussianAlternant_eq_orbitalDet {k : ℕ} {T : ℝ} (hT : 0<T)
    (x y : Fin k→ℝ) :
    crossoverConeGaussianAlternant T x y =
      crossoverConeGaussianOrbitalFactor T x y*(ginibreOrbitalExpMatrix y (fun j ↦ x j/T)).det := by
  let a (i : Fin k) := x i/T
  let K := ginibreOrbitalExpMatrix y a
  let u (i : Fin k) := (Real.sqrt (2*Real.pi*T))⁻¹*Real.exp (-(y i)^2/(2*T))
  let v (j : Fin k) := Real.exp (-(x j)^2/(2*T))
  let C : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ v j*K i j
  have hMat : (Matrix.of fun i j : Fin k ↦ gaussianPDFReal (x j) T.toNNReal (y i))=
      Matrix.of fun i j ↦ u i*C i j := by
    ext i j
    simp only [Matrix.of_apply,gaussianPDFReal,Real.coe_toNNReal _ hT.le,u,v,C,K,ginibreOrbitalExpMatrix,a]
    have hE : -(y i-x j)^2/(2*T) = -(y i)^2/(2*T)+(-(x j)^2/(2*T)+x j/T*y i) := by
      field_simp [hT.ne']
      ring
    rw [hE,Real.exp_add,Real.exp_add]
    ring
  unfold crossoverConeGaussianAlternant
  rw [hMat,Matrix.det_mul_column]
  unfold C
  rw [Matrix.det_mul_row]
  change (∏ i,u i)*((∏ i,v i)*K.det)=((∏ i,u i)*(∏ i,v i))*K.det
  rw [mul_assoc]

theorem crossoverConeGaussianAlternant_nonneg_of_sorted {k : ℕ} {T : ℝ} (hT : 0<T)
    {x y : Fin k→ℝ} (hx : StrictMono x) (hy : StrictMono y) :
    0≤crossoverConeGaussianAlternant T x y := by
  let a (i : Fin k) := x i/T
  let K := ginibreOrbitalExpMatrix y a
  have ha : StrictMono a := fun i j hij ↦ div_lt_div_of_pos_right (hx hij) hT
  have hK₀ := ginibreOrbitalRealIntegral_nonneg y a
  rw [ginibreOrbitalRealIntegral_eq_det k y a hy ha] at hK₀
  have hd : 0<((Matrix.vandermonde y).det*(Matrix.vandermonde a).det) :=
    mul_pos (ginibreVandermonde_det_pos y hy) (ginibreVandermonde_det_pos a ha)
  have hf : 0<∏ j : Fin k,(j.val.factorial:ℝ) := Finset.prod_pos fun j _ ↦ by positivity
  have hK' : 0≤K.det/((Matrix.vandermonde y).det*(Matrix.vandermonde a).det) :=
    nonneg_of_mul_nonneg_right hK₀ hf
  have hK : 0≤K.det := (div_le_div_iff_of_pos_right hd).mp (by simpa only [zero_div] using hK')
  rw [crossoverConeGaussianAlternant_eq_orbitalDet hT]
  exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)
    (Finset.prod_nonneg fun _ _ ↦ by positivity)) hK

private theorem crossoverConeWeylGaussian_product_perm {k : ℕ} (T : ℝ)
    (x y : Fin k→ℝ) (σ : Equiv.Perm (Fin k)) :
    crossoverConeGaussianAlternant T x (y∘σ)*crossoverConeWeylDenominator (y∘σ)=
      crossoverConeGaussianAlternant T x y*crossoverConeWeylDenominator y := by
  let p : ℝ := (↑(Equiv.Perm.sign σ):ℤ)
  have hP : p*p=1 := by
    rcases Int.isUnit_eq_one_or (Equiv.Perm.sign σ).isUnit with h | h <;> simp [p,h]
  have h1 : crossoverConeGaussianAlternant T x (y∘σ)=p*crossoverConeGaussianAlternant T x y :=
    Matrix.det_permute σ (Matrix.of fun i j : Fin k ↦ gaussianPDFReal (x j) T.toNNReal (y i))
  have h2 : crossoverConeWeylDenominator (y∘σ)=p*crossoverConeWeylDenominator y :=
    Matrix.det_permute' σ (Matrix.of fun i j : Fin k ↦ Real.exp (((i.val:ℝ)-ginibreWeylFrequencyCenter k)*y j))
  rw [h1,h2,mul_mul_mul_comm,hP,one_mul]

theorem crossoverConeGaussianAlternant_mul_Weyl_nonneg {k : ℕ} {T : ℝ} (hT : 0<T)
    {x : Fin k→ℝ} (hx : StrictMono x) (y : Fin k→ℝ) :
    0≤crossoverConeGaussianAlternant T x y*crossoverConeWeylDenominator y := by
  by_cases hY : Injective y
  · let σ := Tuple.sort y
    have hy : StrictMono (y∘σ) := (Tuple.monotone_sort y).strictMono_of_injective (hY.comp σ.injective)
    rw [← crossoverConeWeylGaussian_product_perm T x y σ]
    exact mul_nonneg (crossoverConeGaussianAlternant_nonneg_of_sorted hT hx hy)
      (crossoverConeWeylDenominator_pos hy).le
  · obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hY
    have h : crossoverConeWeylDenominator y=0 := by
      rw [crossoverConeWeylDenominator_eq_vandermonde,
        Matrix.det_vandermonde_eq_zero_iff.mpr ⟨i,j,congrArg Real.exp hij,hne⟩,mul_zero]
    rw [h,mul_zero]

def crossoverConeWeylRadialDensity {k : ℕ} (T : ℝ) (x y : Fin k→ℝ) : ℝ :=
  (Real.exp (-T*ginibreWeylZeroEnergy k/2)/((k.factorial:ℝ)*crossoverConeWeylDenominator x)) *
    (crossoverConeGaussianAlternant T x y*crossoverConeWeylDenominator y)

theorem crossoverConeWeylRadialDensity_nonneg {k : ℕ} {T : ℝ} (hT : 0<T) {x : Fin k→ℝ}
    (hx : StrictMono x) (y : Fin k→ℝ) :
    0≤crossoverConeWeylRadialDensity T x y := by
  unfold crossoverConeWeylRadialDensity
  exact mul_nonneg (div_nonneg (Real.exp_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
    (crossoverConeWeylDenominator_pos hx).le))
    (crossoverConeGaussianAlternant_mul_Weyl_nonneg hT hx y)

theorem integral_crossoverConeWeylRadialDensity_eq_one {k : ℕ} {T : ℝ} (hT : 0<T)
    {x : Fin k→ℝ} (hx : StrictMono x) :
    (∫ y,crossoverConeWeylRadialDensity T x y ∂Measure.pi (fun _ : Fin k ↦ (volume:Measure ℝ)))=1 := by
  unfold crossoverConeWeylRadialDensity
  rw [integral_const_mul,integral_crossoverConeGaussianAlternant_mul_Weyl hT]
  have h : (k.factorial:ℝ)*crossoverConeWeylDenominator x≠0 :=
    (mul_pos (by positivity) (crossoverConeWeylDenominator_pos hx)).ne'
  rw [show -T*ginibreWeylZeroEnergy k/2=-(T*ginibreWeylZeroEnergy k/2) by ring,Real.exp_neg]
  field_simp [h,Real.exp_ne_zero _,(crossoverConeWeylDenominator_pos hx).ne']

theorem measurable_crossoverConeWeylRadialDensity_right {k : ℕ} (T : ℝ) (x : Fin k→ℝ) :
    Measurable (crossoverConeWeylRadialDensity T x) := by
  have hGaussian : Measurable (fun y : Fin k→ℝ ↦
      (Matrix.of fun i j : Fin k ↦ gaussianPDFReal (x j) T.toNNReal (y i) : Matrix (Fin k) (Fin k) ℝ)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply i)
  have hWeyl : Continuous (fun y : Fin k→ℝ ↦ Matrix.of fun i j : Fin k ↦
      Real.exp (((i.val:ℝ)-ginibreWeylFrequencyCenter k)*y j)) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      Real.continuous_exp.comp ((continuous_apply j).const_mul _)
  unfold crossoverConeWeylRadialDensity crossoverConeGaussianAlternant crossoverConeWeylDenominator
  exact ((continuous_id.matrix_det.measurable.comp hGaussian).mul
    (continuous_id.matrix_det.comp hWeyl).measurable).const_mul _

def crossoverConeWeylRadialLaw {k : ℕ} {T : ℝ} (hT : 0<T) {x : Fin k→ℝ}
    (hx : StrictMono x) : ProbabilityMeasure (Fin k→ℝ) := by
  let μ := Measure.pi (fun _ : Fin k ↦ (volume:Measure ℝ))
  let F := crossoverConeWeylRadialDensity T x
  have h := integral_crossoverConeWeylRadialDensity_eq_one hT hx
  have hI : Integrable F μ := Integrable.of_integral_ne_zero (by rw [h]; norm_num)
  refine ⟨μ.withDensity (fun y ↦ ENNReal.ofReal (F y)),⟨?_⟩⟩
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (crossoverConeWeylRadialDensity_nonneg hT hx)),
    h,ENNReal.ofReal_one]

end NHBandPoisson
