module

public import NHBandPoisson.GinibreHermitianOrbitalFourier
public import Mathlib.Topology.Order.DenselyOrdered

/-! The Gaussian orbital transform extends across all collision
planes by continuity, and its value at zero gives the exact mass. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "γ" => (gaussianReal 0 1)
local notation "ω" => Measure.pi (fun _ : F ↦ γ)

def ginibreWeylGaussianWeight (x : F → ℝ) : ℝ := (Matrix.vandermonde x).det^2

theorem ginibreWeylGaussianWeight_nonneg (x : F → ℝ) : 0≤ginibreWeylGaussianWeight x := sq_nonneg _

theorem continuous_ginibreWeylGaussianWeight : Continuous (ginibreWeylGaussianWeight (k:=k)) := by
  have h : Continuous (Matrix.vandermonde : (F → ℝ) → Matrix F F ℝ) := by
    apply continuous_matrix
    intro i j
    simp only [Matrix.vandermonde_apply]
    exact (continuous_apply i).pow j.val
  exact h.matrix_det.pow _

theorem integrable_ginibreWeylGaussianWeight : Integrable (ginibreWeylGaussianWeight (k:=k)) ω := by
  let s (σ : Equiv.Perm F) : ℝ := (↑(Equiv.Perm.sign σ : ℤˣ) : ℤ)
  have hX (p q : ℕ) : Integrable (fun x : ℝ ↦ x^p*x^q) γ := by
    have h := (memLp_id_gaussianReal (μ:=0) (v:=1) (p+q:ℕ)).integrable_norm_pow'
    refine h.mono' (((continuous_id.pow p).mul (continuous_id.pow q)) :
      Continuous (fun x : ℝ ↦ x^p*x^q)).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x ↦ by rw [norm_mul,norm_pow,norm_pow,← pow_add,id_eq]
  let f (σ ρ : Equiv.Perm F) (x : F → ℝ) :=
    (s σ*s ρ)*∏ i, (x i)^(σ i).val*(x i)^(ρ i).val
  have hF (σ ρ : Equiv.Perm F) : Integrable (f σ ρ) ω :=
    (Integrable.fin_nat_prod (f := fun i (x : ℝ) ↦ x^(σ i).val*x^(ρ i).val)
      (μ := fun _ : F ↦ γ) fun i ↦ hX _ _).const_mul _
  have hE (x : F → ℝ) : ginibreWeylGaussianWeight x = ∑ σ, ∑ ρ, f σ ρ x := by
    unfold ginibreWeylGaussianWeight
    rw [pow_two,← Matrix.det_transpose (Matrix.vandermonde x),Matrix.det_apply',Finset.sum_mul]
    simp only [Matrix.transpose_apply,Matrix.vandermonde_apply]
    simp_rw [Finset.mul_sum,f,Finset.prod_mul_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro ρ _
    unfold s
    ac_rfl
  rw [show ginibreWeylGaussianWeight = fun x ↦ ∑ σ, ∑ ρ, f σ ρ x from funext hE]
  exact integrable_finsetSum _ (fun σ _ ↦ integrable_finsetSum _ (fun ρ _ ↦ hF σ ρ))

theorem dense_ginibreRealInjectiveSpectra (k : ℕ) :
    Dense {x : Fin k → ℝ | Function.Injective x} := by
  intro x
  let d (i : Fin k) : ℝ := i.val
  let p (t : ℝ) (i : Fin k) := x i+t*d i
  let r (ij : Fin k × Fin k) := (x ij.2-x ij.1)/(d ij.1-d ij.2)
  have hD : Dense (Set.range r)ᶜ := Set.Countable.dense_compl ℝ (Set.finite_range r).countable
  have hP : Continuous p := continuous_pi fun i ↦ continuous_const.add (continuous_id.mul continuous_const)
  have hSub : p '' (Set.range r)ᶜ ⊆ {x : Fin k → ℝ | Function.Injective x} := by
    rintro _ ⟨t,ht,rfl⟩ i j hEq
    by_contra hij
    have hd : d i≠d j := by
      intro h
      apply hij
      apply Fin.ext
      change (i.val:ℝ)=(j.val:ℝ) at h
      exact_mod_cast h
    have ht' : t = r (i,j) := by
      apply (eq_div_iff (sub_ne_zero.mpr hd)).mpr
      change x i+t*d i=x j+t*d j at hEq
      change t*(d i-d j)=x j-x i
      linear_combination hEq
    exact ht ⟨(i,j),ht'.symm⟩
  have h := closure_mono hSub (mem_closure_image (f:=p) hP.continuousAt (hD (0:ℝ)))
  simpa [p] using h

theorem re_ginibrePairedOrbitalExponent_imaginary (a x : F → ℝ) (u : ComplexUnitary F) :
    (ginibrePairedOrbitalExponent (fun i ↦ Complex.I*(a i:ℂ)) (fun i ↦ (x i:ℂ)) u).re=0 := by
  rw [ginibrePairedOrbitalExponent_eq_sum,Complex.re_sum]
  simp [Complex.re_sum,Complex.mul_re,Complex.mul_im,-Complex.ofReal_pow]

theorem norm_ginibreOrbitalComplexIntegral_imaginary_le (a x : F → ℝ) :
    ‖ginibreOrbitalComplexIntegral (fun i ↦ Complex.I*(a i:ℂ)) (fun i ↦ (x i:ℂ))‖≤1 := by
  unfold ginibreOrbitalComplexIntegral
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp_rw [Complex.norm_exp,re_ginibrePairedOrbitalExponent_imaginary,Real.exp_zero]
  simp

theorem continuous_ginibreOrbitalComplexIntegral_imaginary :
    Continuous (fun p : (F → ℝ) × (F → ℝ) ↦
      ginibreOrbitalComplexIntegral (fun i ↦ Complex.I*(p.1 i:ℂ)) (fun i ↦ (p.2 i:ℂ))) := by
  unfold ginibreOrbitalComplexIntegral
  apply continuous_of_dominated (bound := fun _ ↦ (1:ℝ))
  · intro p
    exact (Complex.continuous_exp.comp (continuous_ginibrePairedOrbitalExponent _ _)).aestronglyMeasurable
  · exact fun p ↦ Eventually.of_forall fun u ↦ by
      rw [Complex.norm_exp,re_ginibrePairedOrbitalExponent_imaginary,Real.exp_zero]
  · exact integrable_const _
  · refine Eventually.of_forall fun u ↦ Complex.continuous_exp.comp ?_
    simp_rw [ginibrePairedOrbitalExponent_eq_sum]
    apply continuous_finsetSum
    intro j _
    apply continuous_finsetSum
    intro i _
    fun_prop

set_option maxHeartbeats 700000 in
theorem integral_ginibreWeylGaussian_orbital_fourier (a : F → ℝ) :
    (∫ x : F → ℝ, (ginibreWeylGaussianWeight x:ℂ)*
      ginibreOrbitalComplexIntegral (fun i ↦ Complex.I*(a i:ℂ)) (fun i ↦ (x i:ℂ)) ∂ω) =
    (ginibreWeylGaussianMass k:ℂ)*(∏ i : F, (Real.exp (-(a i)^2/2):ℂ)) := by
  let f (a x : F → ℝ) := (ginibreWeylGaussianWeight x:ℂ)*
    ginibreOrbitalComplexIntegral (fun i ↦ Complex.I*(a i:ℂ)) (fun i ↦ (x i:ℂ))
  let g (a : F → ℝ) := (ginibreWeylGaussianMass k:ℂ)*(∏ i : F, (Real.exp (-(a i)^2/2):ℂ))
  have hf : Continuous (fun a ↦ ∫ x, f a x ∂ω) := by
    apply continuous_of_dominated (bound := ginibreWeylGaussianWeight)
    · intro a
      exact ((Complex.continuous_ofReal.comp continuous_ginibreWeylGaussianWeight).mul
        ((continuous_ginibreOrbitalComplexIntegral_imaginary (k:=k)).comp
          (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    · refine fun a ↦ Eventually.of_forall fun x ↦ ?_
      unfold f
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (ginibreWeylGaussianWeight_nonneg x)]
      exact mul_le_of_le_one_right (ginibreWeylGaussianWeight_nonneg x)
        (norm_ginibreOrbitalComplexIntegral_imaginary_le a x)
    · exact integrable_ginibreWeylGaussianWeight
    · refine Eventually.of_forall fun x ↦ ?_
      have hp : Continuous (fun a : F → ℝ ↦ (a,x)) := continuous_id.prodMk continuous_const
      have hC := (continuous_ginibreOrbitalComplexIntegral_imaginary (k:=k)).comp hp
      exact continuous_const.mul hC
  have hg : Continuous g := continuous_const.mul (continuous_finsetProd _ fun i _ ↦
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (((continuous_apply i).pow 2).neg.div_const 2)))
  have hS : {a : F → ℝ | Function.Injective a} ⊆ {a | (∫ x, f a x ∂ω)=g a} := by
    intro a ha
    change (∫ x, f a x ∂ω)=g a
    simpa only [f,g,ginibreWeylGaussianWeight,Complex.ofReal_pow,det_ginibreVandermonde_ofReal] using
      integral_ginibreWeylGaussian_orbital_fourier_of_injective a ha
  exact closure_minimal hS (isClosed_eq hf hg) (dense_ginibreRealInjectiveSpectra k a)

theorem integral_ginibreWeylGaussianWeight :
    (∫ x : F → ℝ, ginibreWeylGaussianWeight x ∂ω)=ginibreWeylGaussianMass k := by
  have h := integral_ginibreWeylGaussian_orbital_fourier (k:=k) (0:F → ℝ)
  have hZ (x : F → ℝ) : ginibreOrbitalComplexIntegral (fun i : F ↦ Complex.I*((0:F → ℝ) i:ℂ))
      (fun i ↦ (x i:ℂ))=1 := by
    unfold ginibreOrbitalComplexIntegral ginibrePairedOrbitalExponent
    simp
  simp_rw [hZ,mul_one] at h
  simp only [Pi.zero_apply,zero_pow (by decide : (2:ℕ)≠0),neg_zero,zero_div,Real.exp_zero,
    Complex.ofReal_one,Finset.prod_const_one,mul_one] at h
  rw [integral_complex_ofReal (f := ginibreWeylGaussianWeight)] at h
  exact Complex.ofReal_injective h

end NHBandPoisson
