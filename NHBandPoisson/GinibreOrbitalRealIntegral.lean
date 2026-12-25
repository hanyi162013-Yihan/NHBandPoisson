module

public import NHBandPoisson.GinibreOrbitalCornerSpectrum
public import Mathlib.MeasureTheory.Integral.Prod

/-! The two diagonal source spectra enter the orbital integral through a bilinear trace. -/

@[expose] public noncomputable section

open Matrix MeasureTheory

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
local notation "U" => ComplexUnitary I

def ginibrePairedOrbitalExponent (a x : I → ℂ) (u : U) : ℂ :=
  Matrix.trace (u.valᴴ*Matrix.diagonal a*u.val*Matrix.diagonal x)

def ginibreOrbitalRealWeight (a x : I → ℝ) (u : U) : ℝ :=
  Real.exp (ginibrePairedOrbitalExponent (fun i ↦ (a i:ℂ)) (fun i ↦ (x i:ℂ)) u).re

def ginibreOrbitalRealIntegral (a x : I → ℝ) : ℝ :=
  ∫ u, ginibreOrbitalRealWeight a x u ∂complexUnitaryHaar I

theorem continuous_ginibrePairedOrbitalExponent (a x : I → ℂ) :
    Continuous (ginibrePairedOrbitalExponent a x) := by
  unfold ginibrePairedOrbitalExponent
  have h : Continuous (fun u : U ↦ u.val) := continuous_subtype_val
  exact (((h.matrix_conjTranspose.mul continuous_const).mul h).mul continuous_const).matrix_trace

theorem continuous_ginibreOrbitalRealWeight (a x : I → ℝ) :
    Continuous (ginibreOrbitalRealWeight a x) :=
  Real.continuous_exp.comp (Complex.continuous_re.comp (continuous_ginibrePairedOrbitalExponent _ _))

theorem ginibreOrbitalRealIntegral_nonneg (a x : I → ℝ) : 0 ≤ ginibreOrbitalRealIntegral a x :=
  integral_nonneg fun _ ↦ Real.exp_nonneg _

theorem measurable_ginibreOrbitalRealIntegral (x : I → ℝ) :
    Measurable (fun a : I → ℝ ↦ ginibreOrbitalRealIntegral a x) := by
  let f (p : (I → ℝ) × U) := ginibreOrbitalRealWeight p.1 x p.2
  have hu : Continuous (fun p : (I → ℝ) × U ↦ p.2.val) := continuous_subtype_val.comp continuous_snd
  have ha : Continuous (fun p : (I → ℝ) × U ↦ Matrix.diagonal (fun i ↦ (p.1 i:ℂ))) :=
    continuous_matrix fun i j ↦ by
      by_cases hij : i=j
      · subst j
        simp only [Matrix.diagonal_apply_eq]
        exact Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)
      · simpa [Matrix.diagonal_apply,hij] using
          (continuous_const : Continuous (fun _ : (I → ℝ) × U ↦ (0:ℂ)))
  have hF : Continuous f := Real.continuous_exp.comp (Complex.continuous_re.comp
    ((((hu.matrix_conjTranspose.mul ha).mul hu).mul continuous_const).matrix_trace))
  exact hF.stronglyMeasurable.integral_prod_right'.measurable

theorem ginibrePairedOrbitalExponent_reindex (e : I ≃ J) (a x : J → ℂ) (u : U) :
    ginibrePairedOrbitalExponent a x (ginibreUnitaryReindex e u) =
      ginibrePairedOrbitalExponent (a ∘ e) (x ∘ e) u := by
  let R := Matrix.reindexAlgEquiv ℂ ℂ e
  have hR (M : Matrix I I ℂ) : (R M).trace=M.trace := by
    unfold Matrix.trace Matrix.diag
    exact Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl)
  have hD (d : J → ℂ) : R (Matrix.diagonal (d ∘ e)) = Matrix.diagonal d := by
    ext i j
    by_cases hij : i=j
    · subst j
      simp [R,Matrix.reindex_apply,Matrix.submatrix_apply]
    · have he : e.symm i≠e.symm j := fun h ↦ hij (e.symm.injective h)
      simp [R,Matrix.reindex_apply,Matrix.submatrix_apply,hij,he]
  have hU : (ginibreUnitaryReindex e u).val=R u.val := rfl
  have hS : (R u.val)ᴴ=R u.valᴴ := (Matrix.conjTranspose_submatrix _ _ _).symm
  rw [ginibrePairedOrbitalExponent,hU,hS,← hD a,← hD x,← map_mul,← map_mul,← map_mul,hR]
  rfl

theorem ginibreOrbitalRealIntegral_reindex (e : I ≃ J) (a x : J → ℝ) :
    ginibreOrbitalRealIntegral a x = ginibreOrbitalRealIntegral (a ∘ e) (x ∘ e) := by
  have hM := measurePreserving_ginibreUnitaryReindex e
  have h := integral_map (μ:=complexUnitaryHaar I) hM.measurable.aemeasurable
    (continuous_ginibreOrbitalRealWeight a x).measurable.aestronglyMeasurable
  rw [hM.map_eq] at h
  unfold ginibreOrbitalRealIntegral
  rw [h]
  apply integral_congr_ae
  filter_upwards with u
  unfold ginibreOrbitalRealWeight
  rw [ginibrePairedOrbitalExponent_reindex]
  rfl

end NHBandPoisson
