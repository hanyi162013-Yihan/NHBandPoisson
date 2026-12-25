module

public import NHBandPoisson.CrossoverCompactQuarticSymmetry
public import NHBandPoisson.CrossoverCompactCubicWickTrace
public import NHBandPoisson.CrossoverCoordinateFilteredPolynomial

/-! Transposition of a Gaussian Hermitian filter is a coordinate sign
change. The filtered commutator contribution to the mixed cubic has
zero Gaussian mean. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory

namespace NHBandPoisson

variable {k : ℕ} {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "X" => (J×I→ℝ)
local notation "μ" => Measure.pi (fun _ : J×I ↦ gaussianReal 0 1)

def crossoverGaussianCoordinateSign (s : I→Bool) (x : X) : X :=
  fun p ↦ if s p.2 then -x p else x p

omit [DecidableEq J] [DecidableEq I] in
theorem measurePreserving_crossoverGaussianCoordinateSign (s : I→Bool) :
    MeasurePreserving (crossoverGaussianCoordinateSign (J:=J) s) μ μ := by
  let f (p : J×I) (x : ℝ) := if s p.2 then -x else x
  have hf (p : J×I) : MeasurePreserving (f p) (gaussianReal 0 1) (gaussianReal 0 1) := by
    unfold f
    split_ifs
    · exact ⟨measurable_neg,by rw [gaussianReal_map_neg,neg_zero]⟩
    · exact MeasurePreserving.id _
  exact measurePreserving_pi _ _ hf

def crossoverCompactFilteredMatrix (H : I→M) (e : Equiv.Perm J) (T : Finset ℕ) (w : ℕ→ℝ)
    (x : X) (j : J) : M :=
  crossoverTraceCoordinateMatrix H (fun i ↦ (crossoverFilteredCoordinate e T w x j i:ℂ))

theorem crossoverCompactFilteredMatrix_sign_eq_transpose
    (H : I→M) (s : I→Bool) (hH : ∀ i,(H i)ᵀ=if s i then -H i else H i)
    (e : Equiv.Perm J) (T : Finset ℕ) (w : ℕ→ℝ) (x : X) (j : J) :
    crossoverCompactFilteredMatrix H e T w (crossoverGaussianCoordinateSign s x) j=
      (crossoverCompactFilteredMatrix H e T w x j)ᵀ := by
  unfold crossoverCompactFilteredMatrix crossoverTraceCoordinateMatrix
  rw [Matrix.transpose_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.transpose_smul,hH]
  unfold crossoverFilteredCoordinate crossoverFilteredInnovation crossoverGaussianCoordinateSign
  split_ifs with hi
  · simp only [hi,ite_true,mul_neg,Finset.sum_neg_distrib,Complex.ofReal_neg,neg_smul,smul_neg]
  · simp [hi]

set_option maxHeartbeats 4400000 in
theorem integral_crossoverCompactFilteredCommutatorVariation_eq_zero
    (H : I→M) (s : I→Bool) (hH : ∀ i,(H i)ᵀ=if s i then -H i else H i)
    (e : Equiv.Perm J) (T : Finset ℕ) (w : ℕ→ℝ) (c : J→J→ℂ) (i j : J) :
    let Y (x : X) (u : J) := crossoverCompactFilteredMatrix H e T w x u
    let C (x : X) (u : J) := ∑ v,c u v • ginibreAngularBCHCommutator (Y x u) (Y x v)
    (∫ x,crossoverAngularMixedCubicVariation (Y x i) (Y x j) (C x i) (C x j) ∂μ)=0 := by
  intro Y C
  let F := crossoverGaussianCoordinateSign (J:=J) s
  have hY (x : X) (i : J) : Y (F x) i=(Y x i)ᵀ :=
    crossoverCompactFilteredMatrix_sign_eq_transpose H s hH e T w x i
  have hC (x : X) (i : J) : C (F x) i=-(C x i)ᵀ := by
    unfold C
    rw [Matrix.transpose_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hY,hY,transpose_ginibreAngularBCHCommutator,Matrix.transpose_smul,smul_neg]
  apply integral_crossoverAngularMixedCubicVariation_eq_zero F
    (measurePreserving_crossoverGaussianCoordinateSign s) _ _ _ _
    (fun x ↦ hY x i) (fun x ↦ hY x j) (fun x ↦ hC x i) (fun x ↦ hC x j)
  apply Continuous.aestronglyMeasurable
  have hM (p : J) : Continuous (fun x : X ↦ Y x p) := by
    unfold Y crossoverCompactFilteredMatrix crossoverTraceCoordinateMatrix crossoverFilteredCoordinate
      crossoverFilteredInnovation
    apply continuous_finsetSum
    intro u _
    apply Continuous.smul (Complex.continuous_ofReal.comp ?_) continuous_const
    refine continuous_finsetSum T fun v _ ↦ ?_
    change Continuous (fun x : X ↦ w v*x ((e^v) p,u))
    have hx : Continuous (fun x : X ↦ x ((e^v) p,u)) := continuous_apply ((e^v) p,u)
    exact hx.const_mul (w v)
  unfold C crossoverAngularMixedCubicVariation ginibreAngularBCHCommutator
  fun_prop

end NHBandPoisson
