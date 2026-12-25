module

public import NHBandPoisson.BandPencilPreimages
public import NHBandPoisson.CompanionPoleMultiplicity
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! The ordinary row-resolvent quotient has at most simple poles at the
eigenvalues of a matrix with simple spectrum. -/

@[expose] public section

open Filter Set
open scoped Matrix Polynomial Topology

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem shiftedDetPolynomial_eq_const_mul_charpoly (A : BandMatrix W ℓ) :
    shiftedDetPolynomial A = Polynomial.C ((-1:ℂ)^Fintype.card (Site W ℓ))*A.charpoly := by
  apply Polynomial.funext
  intro z
  rw [Polynomial.eval_mul,Polynomial.eval_C,eval_shiftedDetPolynomial,eval_charpoly_eq_det_neg_shifted]
  simpa only [neg_neg] using Matrix.det_neg (-(shiftedBandMatrix A z))

theorem shiftedDetPolynomial_separable_of_charpoly (A : BandMatrix W ℓ)
    (hA : A.charpoly.Separable) : (shiftedDetPolynomial A).Separable := by
  rw [shiftedDetPolynomial_eq_const_mul_charpoly]
  exact hA.unit_mul (IsUnit.map Polynomial.C ((isUnit_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num)))))

theorem meromorphicOrderAt_eval_shiftedDetPolynomial_at_simpleRoot (A : BandMatrix W ℓ)
    (hA : A.charpoly.Separable) {w : ℂ} (hw : A.charpoly.IsRoot w) :
    meromorphicOrderAt (fun z ↦ (shiftedDetPolynomial A).eval z) w=(1:WithTop ℤ) := by
  let q := shiftedDetPolynomial A
  have hq : AnalyticAt ℂ (fun z ↦ q.eval z) w := AnalyticOnNhd.eval_polynomial q w (mem_univ _)
  have hqw : q.eval w=0 := (eval_shiftedDetPolynomial_eq_zero_iff_isRoot A w).mpr hw
  have hSep : q.Separable := shiftedDetPolynomial_separable_of_charpoly A hA
  have hD : q.derivative.eval w≠0 := by
    have h := hSep.eval₂_derivative_ne_zero (RingHom.id ℂ) (x := w)
      (by simpa only [Polynomial.eval₂_id] using hqw)
    simpa only [Polynomial.eval₂_id] using h
  rw [hq.meromorphicOrderAt_eq,
    hq.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hqw (by rwa [(q.hasDerivAt w).deriv])]
  rfl

theorem analyticAt_rowResolventQuotient_of_eval_ne_zero (A : BandMatrix W ℓ) (i : Site W ℓ)
    (b : BandVector W ℓ) {w : ℂ} (h : (shiftedDetPolynomial A).eval w≠0) :
    AnalyticAt ℂ (rowResolventQuotient A i b) w :=
  (AnalyticOnNhd.eval_polynomial (rowReplacementDetPolynomial A i b) w (mem_univ _)).div
    (AnalyticOnNhd.eval_polynomial (shiftedDetPolynomial A) w (mem_univ _)) h

theorem meromorphicOrderAt_rowResolventQuotient_eq_neg_one_of_root (A : BandMatrix W ℓ)
    (hA : A.charpoly.Separable) (i : Site W ℓ) (b : BandVector W ℓ) {w : ℂ}
    (hw : A.charpoly.IsRoot w) (hNum : (rowReplacementDetPolynomial A i b).eval w≠0) :
    meromorphicOrderAt (rowResolventQuotient A i b) w=((-1:ℤ):WithTop ℤ) := by
  let p := rowReplacementDetPolynomial A i b
  let q := shiftedDetPolynomial A
  have hp : AnalyticAt ℂ (fun z ↦ p.eval z) w := AnalyticOnNhd.eval_polynomial p w (mem_univ _)
  have hq : AnalyticAt ℂ (fun z ↦ q.eval z) w := AnalyticOnNhd.eval_polynomial q w (mem_univ _)
  have hPo : meromorphicOrderAt (fun z ↦ p.eval z) w=0 := by
    rw [hp.meromorphicOrderAt_eq,hp.analyticOrderAt_eq_zero.mpr hNum]
    rfl
  change meromorphicOrderAt ((fun z ↦ p.eval z)/(fun z ↦ q.eval z)) w=_
  rw [meromorphicOrderAt_div hp.meromorphicAt hq.meromorphicAt,hPo,
    meromorphicOrderAt_eval_shiftedDetPolynomial_at_simpleRoot A hA hw]
  change ((0:ℤ):WithTop ℤ)-((1:ℤ):WithTop ℤ)=_
  rw [← WithTop.LinearOrderedAddCommGroup.coe_sub]
  decide

theorem meromorphicOrderAt_rowResolventQuotient_ge_of_charpoly (A : BandMatrix W ℓ) (i : Site W ℓ)
    (b : BandVector W ℓ) (hA : A.charpoly.Separable) (w : ℂ) :
    (((if A.charpoly.IsRoot w then (-1:ℤ) else 0):ℤ):WithTop ℤ)≤
      meromorphicOrderAt (rowResolventQuotient A i b) w := by
  classical
  let p := rowReplacementDetPolynomial A i b
  let q := shiftedDetPolynomial A
  have hp : AnalyticAt ℂ (fun z ↦ p.eval z) w := AnalyticOnNhd.eval_polynomial p w (mem_univ _)
  have hq : AnalyticAt ℂ (fun z ↦ q.eval z) w := AnalyticOnNhd.eval_polynomial q w (mem_univ _)
  change _≤meromorphicOrderAt ((fun z ↦ p.eval z)/(fun z ↦ q.eval z)) w
  rw [meromorphicOrderAt_div hp.meromorphicAt hq.meromorphicAt]
  by_cases hw : A.charpoly.IsRoot w
  · rw [if_pos hw]
    have hqOrder : meromorphicOrderAt (fun z ↦ q.eval z) w=(1:WithTop ℤ) :=
      meromorphicOrderAt_eval_shiftedDetPolynomial_at_simpleRoot A hA hw
    rw [hqOrder]
    have hpN := hp.meromorphicOrderAt_nonneg
    cases ho : meromorphicOrderAt (fun z ↦ p.eval z) w with
    | top => simp
    | coe a =>
      rw [ho] at hpN
      have ha : 0≤a := by exact_mod_cast hpN
      have hCalc : (-1:ℤ)≤a-1 := by omega
      exact_mod_cast hCalc
  · rw [if_neg hw]
    have hqw : q.eval w≠0 := mt (eval_shiftedDetPolynomial_eq_zero_iff_isRoot A w).mp hw
    have hqOrder : meromorphicOrderAt (fun z ↦ q.eval z) w=0 := by
      rw [hq.meromorphicOrderAt_eq,hq.analyticOrderAt_eq_zero.mpr hqw]
      rfl
    rw [hqOrder,sub_zero]
    exact hp.meromorphicOrderAt_nonneg

end NHBandPoisson
