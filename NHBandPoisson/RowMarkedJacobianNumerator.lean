module

public import NHBandPoisson.GammaAdjugateMark
public import NHBandPoisson.RingFiberTranslation

/-! The first-point row mark cancels the first spectral Jacobian
denominator and leaves a sum of squared holomorphic cofactors. -/

@[expose] public section

open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def rowMarkedJacobianNumerator
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (S : BandMatrix W ℓ) (a : Site W ℓ) : ℝ :=
  (∑ j : AdjacentRowColumns R a, ‖S.adjugate j.val a‖^2)/(3*(W:ℝ))

theorem rowMarkedJacobianNumerator_nonneg
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (S : BandMatrix W ℓ) (a : Site W ℓ) :
    0≤rowMarkedJacobianNumerator R S a := by
  unfold rowMarkedJacobianNumerator
  positivity

theorem continuous_rowMarkedJacobianNumerator
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (a : Site W ℓ) :
    Continuous (fun S : BandMatrix W ℓ ↦ rowMarkedJacobianNumerator R S a) := by
  unfold rowMarkedJacobianNumerator
  apply Continuous.div_const
  exact continuous_finsetSum _ (fun j _ ↦ ((continuous_adjugate_apply j.val a).norm.pow 2))

theorem gaussianRowSpectralMark_mul_pinnedJacobianSq
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (hW : 0<W)
    (A : BandMatrix W ℓ) (i : Site W ℓ) (x : BandVector W ℓ) (a : Site W ℓ)
    (hEigen : A *ᵥ pinnedVector i x=x i • pinnedVector i x)
    (hReg : (x i,A)∈boxSpectralRegularSet W ℓ) :
    gaussianRowSpectralMark W A (x i) a (Function.Embedding.subtype (fun j ↦ R a.1 j.1))*
      ENNReal.ofReal (‖(pinnedResidualJacobianMatrix A i x).det‖^2)=
      ENNReal.ofReal (rowMarkedJacobianNumerator R (A-x i • 1) a) := by
  let S : BandMatrix W ℓ := A-x i • 1
  let d := ‖S.charpoly.coeff 1‖^2
  have hD : A.charpoly.derivative.eval (x i)≠0 := by
    have h := hReg.1.eval₂_derivative_ne_zero (RingHom.id ℂ) (x := x i)
      (by rw [Polynomial.eval₂_id]; exact hReg.2.1)
    simpa only [Polynomial.eval₂_id] using h
  have hd : d≠0 := by
    unfold d S
    rw [charpoly_coeff_one_shift]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hD)
  have hMinor : (principalMinor (shiftedBandMatrix A (x i)) a).det≠0 :=
    (eval_principalMinor_charpoly_ne_zero_iff A a (x i)).mp (hReg.2.2 a)
  rw [norm_det_pinnedResidualJacobian_eq_charpoly_coeff _ _ _ hEigen,
    gaussianRowSpectralMark_eq_columnProjectorMass R hW A _ a hReg.2.1 hMinor]
  simp_rw [norm_spectralResidueProjector_eq_shiftedAdjugate,div_pow]
  change ENNReal.ofReal ((∑ j : AdjacentRowColumns R a, ‖S.adjugate j.val a‖^2/d)/(3*(W:ℝ)))*
    ENNReal.ofReal d=ENNReal.ofReal (rowMarkedJacobianNumerator R S a)
  rw [← Finset.sum_div,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold rowMarkedJacobianNumerator
  have hW₀ : (W:ℝ)≠0 := by exact_mod_cast hW.ne'
  field_simp [hd,hW₀]

theorem differentiable_adjugate_entry_affine (A B : BandMatrix W ℓ)
    (i j : Site W ℓ) :
    Differentiable ℂ (fun ζ : ℂ ↦ (A+ζ • B).adjugate i j) := by
  let P (ζ : ℂ) := (A+ζ • B).updateRow j (Pi.single i 1)
  have hEntry (r c : Site W ℓ) : Differentiable ℂ (fun ζ : ℂ ↦ P ζ r c) := by
    by_cases h : r=j
    · simp only [P,Matrix.updateRow_apply,h,ite_eq_left]
      exact differentiable_const _
    · simp only [P,Matrix.updateRow_apply,h,if_false,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
      fun_prop
  have hProd (σ : Equiv.Perm (Site W ℓ)) (t : Finset (Site W ℓ)) :
      Differentiable ℂ (fun ζ : ℂ ↦ ∏ k ∈ t, P ζ (σ k) k) := by
    classical
    induction t using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using differentiable_const (1:ℂ)
    | insert k t hk ih =>
      simp only [Finset.prod_insert hk]
      exact (hEntry (σ k) k).mul ih
  simp only [Matrix.adjugate_apply,Matrix.det_apply']
  apply Differentiable.fun_sum
  intro σ _
  exact (hProd σ Finset.univ).const_mul _

end NHBandPoisson
