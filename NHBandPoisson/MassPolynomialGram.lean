module

public import NHBandPoisson.NonnegativeMassPolynomial
public import NHBandPoisson.HomogeneousAmplitudeMixture
public import NHBandPoisson.DeterminantGramMixtures

/-! The nonnegative determinant expansion gives coefficientwise
nonnegative polynomials in the original block masses. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

theorem amplitudeGramWeight_hasMassPolynomial {E I J : Type*} [Fintype I] [DecidableEq I]
    {μ : E → J → ℝ} {d : ℕ} (hd : 0<d)
    (k : I) (ν : ℝ) (hν₀ : 0≤ν) (hν : ν≤(d:ℝ)) (z : ℂ) (hz : ‖z‖≤1)
    (p : E → I → ℝ) (hp : ∀ j, HasNonnegativeMassPolynomial μ (fun x ↦ p x j))
    (t : AmplitudeGramTerm I d) :
    HasNonnegativeMassPolynomial μ (fun x ↦ amplitudeGramWeight k ν z (p x) t) := by
  have hdraw {m : ℕ} (f : Fin m → I) :
      HasNonnegativeMassPolynomial μ (fun x ↦ drawProductWeight (p x) f) :=
    HasNonnegativeMassPolynomial.prod _ _ fun i _ ↦ hp (f i)
  have hc (j : I) : 0≤amplitudeGramCorrection (d := d) k j ν z := by
    unfold amplitudeGramCorrection
    split_ifs
    · apply sub_nonneg.mpr
      apply (div_le_one (by exact_mod_cast hd : (0:ℝ)<d)).mpr
      exact (mul_le_of_le_one_right hν₀ (by nlinarith only [hz,norm_nonneg z])).trans hν
    · exact zero_le_one
  rcases t with ⟨⟨j,i,l⟩,f⟩ | f
  · exact ((((HasNonnegativeMassPolynomial.const
      (mul_nonneg (by norm_num : (0:ℝ)≤1/2) (hc j))).mul (hp j)).mul (hp i)).mul (hp l)).mul (hdraw f)
  · exact ((HasNonnegativeMassPolynomial.const hν₀).mul (hp k)).mul (hdraw f)

theorem determinantMoment_gramMixtures_hasMassPolynomial {E I J : Type*}
    [Fintype I] [DecidableEq I] {T : I → Type*} [∀ i, Fintype (T i)] {μ : E → J → ℝ}
    (w : E → ∀ i,T i → ℝ) (h₀ : ∀ x i t,0≤w x i t)
    (hw : ∀ i t,HasNonnegativeMassPolynomial μ (fun x ↦ w x i t)) (u : ∀ i,T i → I → ℂ) :
    HasNonnegativeMassPolynomial μ (fun x ↦ (determinantMoment (fun i ↦ rowGramMixture (w x i) (u i))).re) := by
  have h : (fun x ↦ (determinantMoment (fun i ↦ rowGramMixture (w x i) (u i))).re) =
      fun x ↦ ∑ f : ∀ i,T i, (∏ i,w x i (f i))*‖(Matrix.of fun i j ↦ u i (f i) j).det‖^2 := by
    funext x
    exact determinantMoment_gramMixtures_re (w x) (h₀ x) u
  rw [h]
  exact HasNonnegativeMassPolynomial.sum _ _ fun f _ ↦
    (HasNonnegativeMassPolynomial.prod _ _ (fun i _ ↦ hw i (f i))).mul
      (HasNonnegativeMassPolynomial.const (sq_nonneg _))

end NHBandPoisson
