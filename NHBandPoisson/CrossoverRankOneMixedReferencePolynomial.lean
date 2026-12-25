module

public import NHBandPoisson.CrossoverRankOneMixedFlatGrade
public import NHBandPoisson.CrossoverRankOneFreeReferenceIntegral
public import NHBandPoisson.CrossoverRankOneScalarCorrectionMoments

/-! The scalar likelihood multiplies the flat determinant polynomial
on the two-energy Gaussian reference chart. -/

@[expose] public noncomputable section

open Matrix Polynomial
open scoped BigOperators

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "V" => (J→ℝ) × (J→ℝ)

def crossoverRankOneMixedReferencePositive (k : ℕ) (a : ℂ) (v : V) : J→ℝ :=
  crossoverRankOneScalarReference (‖a‖^2) ((k+1:ℕ):ℝ) v.1

def crossoverRankOneMixedReferenceAngular (k : ℕ) (z : ℂ) (m : ℤ) (v : V) : J→ℝ :=
  fun i ↦ crossoverRankOneScalarReference (‖z‖^2) ((k+1:ℕ):ℝ) v.2 i+
    crossoverRankOneWindingMean (l+1) m

def crossoverRankOneMixedReferenceFreePositive (k : ℕ) (a : ℂ) (v : V) : Fin l→ℝ :=
  fun i ↦ crossoverRankOneMixedReferencePositive k a v i.castSucc

theorem crossoverRankOneFreeArray_mixedReferencePositive (k : ℕ) (a : ℂ) (v : V) :
    crossoverRankOneFreeArray (crossoverRankOneMixedReferenceFreePositive k a v) =
      crossoverRankOneMixedReferencePositive k a v :=
  crossoverRankOneFreeArray_reference_eq _ _ v.1

theorem sum_crossoverRankOneMixedReferenceAngular (k : ℕ) (z : ℂ) (m : ℤ) (v : V) :
    (∑ i,crossoverRankOneMixedReferenceAngular k z m v i)=2*Real.pi*(m:ℝ) := by
  simp only [crossoverRankOneMixedReferenceAngular,Finset.sum_add_distrib,
    sum_crossoverRankOneScalarReference,zero_add,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,crossoverRankOneWindingMean]
  field_simp

theorem measurable_crossoverRankOneMixedReferencePositive (k : ℕ) (a : ℂ) :
    Measurable (crossoverRankOneMixedReferencePositive (l:=l) k a) :=
  (continuous_crossoverRankOneScalarReference _ _).measurable.comp measurable_fst

theorem measurable_crossoverRankOneMixedReferenceAngular (k : ℕ) (z : ℂ) (m : ℤ) :
    Measurable (crossoverRankOneMixedReferenceAngular (l:=l) k z m) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (((measurable_pi_apply i).comp
    (continuous_crossoverRankOneScalarReference _ _).measurable).comp measurable_snd).add_const _

theorem measurable_crossoverRankOneMixedReferenceFreePositive (k : ℕ) (a : ℂ) :
    Measurable (crossoverRankOneMixedReferenceFreePositive (l:=l) k a) :=
  measurable_pi_iff.mpr (fun i ↦
    (measurable_pi_apply i.castSucc).comp (measurable_crossoverRankOneMixedReferencePositive k a))

def crossoverRankOneMixedCutLikelihood (ρ : ℝ) (k : ℕ) (a z : ℂ) (m : ℤ) : V→ℂ :=
  (crossoverRankOneMixedRegularChartReference ρ k a z m).indicator
    (fun v ↦ Complex.exp (crossoverRankOneMixedScalarLogReference k a z m v))

theorem measurable_crossoverRankOneMixedCutLikelihood (ρ : ℝ) (k : ℕ) (a z : ℂ) (m : ℤ) :
    Measurable (crossoverRankOneMixedCutLikelihood (l:=l) ρ k a z m) :=
  (Complex.continuous_exp.measurable.comp
    (measurable_crossoverRankOneMixedScalarLogReference k a z m)).indicator
      (measurableSet_crossoverRankOneMixedRegularChartReference ρ k a z m)

def crossoverRankOneMixedReferencePolynomial (ρ : ℝ) (k : ℕ) (a z : ℂ) (m : ℤ) (v : V) : ℂ[X] :=
  let x := crossoverRankOneMixedReferenceFreePositive k a v
  let b := crossoverRankOneMixedReferencePositive k a v
  let y := crossoverRankOneMixedReferenceAngular k z m v
  let D := crossoverRankOneRegularSiteEdge b y (crossoverRankOneFiniteRegularMean k z y) a
  let D₀ := ginibreFlatAugmentedSiteEdge (l+1) a
  Polynomial.C (crossoverRankOneMixedCutLikelihood ρ k a z m v)*
    crossoverRankOneFlatSourcePolynomial x y (z-a) D₀.det D

theorem natDegree_crossoverRankOneMixedReferencePolynomial_le (ρ : ℝ) (k : ℕ) (a z : ℂ)
    (m : ℤ) (v : V) :
    (crossoverRankOneMixedReferencePolynomial ρ k a z m v).natDegree≤2*(l+1)+2 :=
  (Polynomial.natDegree_C_mul_le _ _).trans
    (natDegree_crossoverRankOneFlatSourcePolynomial_le _ _ _ _ _)

end NHBandPoisson
