module

public import NHBandPoisson.KacRice

/-! For a fixed right line the Gaussian action density has a quadratic
spectral cost, and the conditional Kac–Rice determinant is holomorphic. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix ENNReal ComplexConjugate

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def ringFiberSpectralCost (v : BandVector W ℓ) : ℝ :=
  3*(W:ℝ)*∑ k, blockMass v k/neighborhoodMass v k

theorem ringFiberSpectralCost_nonneg (v : BandVector W ℓ) :
    0≤ringFiberSpectralCost v := by
  unfold ringFiberSpectralCost neighborhoodMass blockMass
  positivity

theorem ringFiberSpectralCost_le (v : BandVector W ℓ) :
    ringFiberSpectralCost v≤3*((W*ℓ:ℕ):ℝ) := by
  unfold ringFiberSpectralCost
  have h (k : Fin ℓ) : blockMass v k/neighborhoodMass v k≤1 := by
    have hm : 0≤blockMass v k := by unfold blockMass; positivity
    have hle : blockMass v k≤neighborhoodMass v k := by
      unfold neighborhoodMass
      have h₁ : 0≤blockMass v ((finRotate ℓ).symm k) := by unfold blockMass; positivity
      have h₂ : 0≤blockMass v (finRotate ℓ k) := by unfold blockMass; positivity
      linarith
    by_cases hn : neighborhoodMass v k=0
    · simp [hn]
    · exact (div_le_one (lt_of_le_of_ne (hm.trans hle) (Ne.symm hn))).mpr hle
  have hs : (∑ k, blockMass v k/neighborhoodMass v k)≤(ℓ:ℝ) := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using
      (Finset.sum_le_sum (fun k _ ↦ h k) :
        (∑ k : Fin ℓ, blockMass v k/neighborhoodMass v k)≤∑ _k : Fin ℓ, (1:ℝ))
  rw [Nat.cast_mul]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hs (by positivity : 0≤3*(W:ℝ))

theorem rowActionDensity_at_smul_eq_gaussian_cost (hℓ : 3≤ℓ) (hW : 0<W)
    (v : BandVector W ℓ) (hv : ∀ k, 0<blockMass v k) (z : ℂ) :
    rowActionDensity v (z • v)=rowActionDensity v 0*
      ENNReal.ofReal (Real.exp (-ringFiberSpectralCost v*‖z‖^2)) := by
  rw [rowActionDensity_at_smul hℓ hW v hv,
    ← zero_smul ℂ v,rowActionDensity_at_smul hℓ hW v hv 0]
  let a (k : Fin ℓ) := (3*(W:ℝ)/(Real.pi*neighborhoodMass v k))^W
  have ha : 0≤∏ k, a k := Finset.prod_nonneg fun k _ ↦
    pow_nonneg (div_nonneg (by positivity) (mul_nonneg Real.pi_pos.le (neighborhoodMass_pos v k hv).le)) W
  have h0 : (∏ k : Fin ℓ, (3*(W:ℝ)/(Real.pi*neighborhoodMass v k))^W*
      Real.exp (-3*(W:ℝ)*‖(0:ℂ)‖^2*blockMass v k/neighborhoodMass v k))=∏ k, a k := by
    simp [a]
  rw [h0,← ENNReal.ofReal_mul ha]
  congr 1
  change (∏ k, a k*Real.exp (-3*(W:ℝ)*‖z‖^2*blockMass v k/neighborhoodMass v k))=_
  rw [Finset.prod_mul_distrib,← Real.exp_sum,ringFiberSpectralCost]
  congr 2
  calc
    _ = ∑ k, (-(3*(W:ℝ))*‖z‖^2)*(blockMass v k/neighborhoodMass v k) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem norm_complex_exp_linear_sq (u z : ℂ) :
    ‖Complex.exp (u*z)‖^2=Real.exp (2*(u*z).re) := by
  rw [Complex.norm_exp,← Real.exp_nat_mul]
  norm_num

theorem exp_gaussian_cost_translate (a : ℝ) (z ζ : ℂ) :
    Real.exp (-a*‖z+ζ‖^2)=Real.exp (-a*‖z‖^2)*
      (Real.exp (-a*‖ζ‖^2)*‖Complex.exp (-(a:ℂ)*conj z*ζ)‖^2) := by
  rw [norm_complex_exp_linear_sq,← Real.exp_add,← Real.exp_add]
  congr 1
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_add,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.neg_re,Complex.neg_im,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem conditionedMatrix_smul_spectral_affine (v : BandVector W ℓ) (x : BandRows W ℓ)
    (z : ℂ) :
    conditionedMatrix v (z • v) x=conditionedMatrix v 0 x+z • conditionedMatrix v v 0 := by
  funext i j
  simp only [conditionedMatrix,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,matrixFromRows_apply]
  by_cases h : Adjacent i.1 j.1
  · simp [h,restoreRows,gaussianRowLift,residualRows,gaussianRowResidual,gaussianRowAction]
    ring
  · simp [h]

theorem differentiable_det_pinnedResidualJacobian_of_affine (i : Site W ℓ)
    (x : BandVector W ℓ) (A P : BandMatrix W ℓ) :
    Differentiable ℂ (fun z : ℂ ↦ (pinnedResidualJacobianMatrix
      (A+z • P) i (Function.update x i z)).det) := by
  have hv (z : ℂ) : pinnedVector i (Function.update x i z)=pinnedVector i x := by
    funext j
    by_cases h : j=i <;> simp [pinnedVector,h,Function.update_of_ne]
  simp only [pinnedResidualJacobianMatrix,Function.update_self,hv]
  let v := pinnedVector i x
  let T := pinnedTangentMatrix i
  let U := Matrix.vecMulVec v (Pi.single i 1)
  let J (z : ℂ) : BandMatrix W ℓ := (A+z • P-z • 1)*T-U
  change Differentiable ℂ (fun z : ℂ ↦ (J z).det)
  have hJ (r s : Site W ℓ) : Differentiable ℂ (fun z : ℂ ↦ J z r s) := by
    simp only [J,Matrix.sub_apply,Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    apply Differentiable.sub_const
    apply Differentiable.fun_sum
    intro j _
    exact (((differentiable_const (A r j)).add (differentiable_id.mul_const (P r j))).sub
      (differentiable_id.mul_const ((1:BandMatrix W ℓ) r j))).mul_const (T j s)
  have hProd (e : Equiv.Perm (Site W ℓ)) (t : Finset (Site W ℓ)) :
      Differentiable ℂ (fun z : ℂ ↦ ∏ j ∈ t, J z (e j) j) := by
    classical
    induction t using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact differentiable_const _
    | insert j t hj ih =>
      simp only [Finset.prod_insert hj]
      exact (hJ (e j) j).mul ih
  simp only [Matrix.det_apply']
  apply Differentiable.fun_sum
  intro e _
  exact (hProd e Finset.univ).const_mul _

theorem differentiable_det_conditioned_pinnedResidualJacobian (i : Site W ℓ)
    (x : BandVector W ℓ) (b : BandRows W ℓ) :
    Differentiable ℂ (fun z : ℂ ↦ (pinnedResidualJacobianMatrix
      (conditionedMatrix (pinnedVector i x) (z • pinnedVector i x) b) i
        (Function.update x i z)).det) := by
  simp_rw [conditionedMatrix_smul_spectral_affine]
  exact differentiable_det_pinnedResidualJacobian_of_affine i x _ _

end NHBandPoisson
