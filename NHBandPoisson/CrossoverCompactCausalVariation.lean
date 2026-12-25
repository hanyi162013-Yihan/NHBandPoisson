module

public import NHBandPoisson.CrossoverCompactQuarticSymmetry
public import NHBandPoisson.CrossoverCompactTransposeGaussian
public import NHBandPoisson.GinibreCausalAngularReadout

/-! The finite-memory inverse correction to the compact cubic is
odd under simultaneous matrix transposition. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "V" => (Fin k×Fin k→ℝ)

theorem continuous_ginibreCausalFilterWindow_eval {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (a : ℝ) (K N : ℕ) (z : Fin m→X→E) (hz : ∀ i,Continuous (z i)) (i : Fin m) :
    Continuous (fun x ↦ ginibreCausalFilterWindow a K N (fun j ↦ z j x) i) := by
  unfold ginibreCausalFilterWindow
  apply continuous_finsetSum
  intro d _
  unfold ginibreCausalLag
  split_ifs
  · exact (hz _).const_smul _
  · simp only [smul_zero]
    exact continuous_const

theorem transpose_ginibreCausalFilterWindow {m : ℕ} (a : ℝ) (K N : ℕ) (x : Fin m→M) (i : Fin m) :
    (ginibreCausalFilterWindow a K N x i)ᵀ=
      ginibreCausalFilterWindow a K N (fun j ↦ (x j)ᵀ) i := by
  unfold ginibreCausalFilterWindow
  rw [Matrix.transpose_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [Matrix.transpose_smul]
  unfold ginibreCausalLag
  split_ifs <;> simp

def crossoverCompactCausalFilteredMatrix {m : ℕ} (a b : ℝ) (N : ℕ) (x : Fin m→V) (i : Fin m) : M :=
  b • ginibreCausalFilterWindow a 0 N (fun j ↦ crossoverCompactFrobeniusCoordinates k (x j)) i

def crossoverCompactCausalFilteredBCH {m : ℕ} (a b : ℝ) (N : ℕ) (x : Fin m→V) (i : Fin m) : M :=
  let Y := crossoverCompactCausalFilteredMatrix a b N x
  let C (j : Fin m) := ginibreAngularBCHCommutator (Y (ginibreLinePrevious j)) (Y j)
  b • ginibreCausalFilterWindow a 0 N C i

def crossoverCompactCausalVariation (a b : ℝ) (N : ℕ) (x : Fin (2*N+1)→V) : ℂ :=
  let j := Fin.last (2*N)
  let Y := crossoverCompactCausalFilteredMatrix a b N x
  let Q := crossoverCompactCausalFilteredBCH a b N x
  crossoverAngularMixedCubicVariation (Y (ginibreLinePrevious j)) (Y j) (-(Q (ginibreLinePrevious j))) (-(Q j))

theorem continuous_crossoverCompactCausalFilteredMatrix {m : ℕ} (a b : ℝ) (N : ℕ) (i : Fin m) :
    Continuous (fun x : Fin m→V ↦ crossoverCompactCausalFilteredMatrix a b N x i) :=
  (continuous_ginibreCausalFilterWindow_eval a 0 N _ (fun j ↦
    (crossoverCompactFrobeniusCoordinates k).continuous.comp (continuous_apply j)) i).const_smul b

theorem continuous_crossoverCompactCausalFilteredBCH {m : ℕ} (a b : ℝ) (N : ℕ) (i : Fin m) :
    Continuous (fun x : Fin m→V ↦ crossoverCompactCausalFilteredBCH a b N x i) := by
  let C (j : Fin m) (x : Fin m→V) := ginibreAngularBCHCommutator
    (crossoverCompactCausalFilteredMatrix a b N x (ginibreLinePrevious j))
    (crossoverCompactCausalFilteredMatrix a b N x j)
  have hC (j : Fin m) : Continuous (C j) := by
    have h₁ := continuous_crossoverCompactCausalFilteredMatrix (k:=k) a b N (ginibreLinePrevious j)
    have h₂ := continuous_crossoverCompactCausalFilteredMatrix (k:=k) a b N j
    unfold C ginibreAngularBCHCommutator
    fun_prop
  exact (continuous_ginibreCausalFilterWindow_eval a 0 N C hC i).const_smul b

theorem continuous_crossoverCompactCausalVariation (a b : ℝ) (N : ℕ) :
    Continuous (crossoverCompactCausalVariation (k:=k) a b N) := by
  unfold crossoverCompactCausalVariation crossoverAngularMixedCubicVariation
  have hY (i : Fin (2*N+1)) := continuous_crossoverCompactCausalFilteredMatrix (k:=k) a b N i
  have hQ (i : Fin (2*N+1)) := continuous_crossoverCompactCausalFilteredBCH (k:=k) a b N i
  fun_prop

theorem integral_crossoverCompactCausalVariation_gaussian_eq_zero (a b : ℝ) (N : ℕ) :
    let γ := Measure.pi (fun _ : Fin k×Fin k ↦ gaussianReal 0 1)
    (∫ x,crossoverCompactCausalVariation (k:=k) a b N x ∂Measure.pi (fun _ : Fin (2*N+1) ↦ γ))=0 := by
  intro γ
  let m := 2*N+1
  let P := Measure.pi (fun _ : Fin m ↦ γ)
  let T (x : Fin m→V) := crossoverCompactTransposeCoordinates ∘ x
  have hT : MeasurePreserving T P P :=
    measurePreserving_pi _ _ fun _ ↦ measurePreserving_crossoverCompactTransposeCoordinates k
  let Y (x : Fin m→V) := crossoverCompactCausalFilteredMatrix a b N x
  let Q (x : Fin m→V) := crossoverCompactCausalFilteredBCH a b N x
  have hY (x : Fin m→V) (i : Fin m) : Y (T x) i=(Y x i)ᵀ := by
    simp only [Y,T,crossoverCompactCausalFilteredMatrix,Function.comp_apply,
      crossoverCompactFrobeniusCoordinates_transpose,Matrix.transpose_smul,transpose_ginibreCausalFilterWindow]
  have hQ (x : Fin m→V) (i : Fin m) : Q (T x) i=-(Q x i)ᵀ := by
    change b • ginibreCausalFilterWindow a 0 N (fun j ↦
      ginibreAngularBCHCommutator (Y (T x) (ginibreLinePrevious j)) (Y (T x) j)) i =
      -(b • ginibreCausalFilterWindow a 0 N (fun j ↦
        ginibreAngularBCHCommutator (Y x (ginibreLinePrevious j)) (Y x j)) i)ᵀ
    simp only [hY,transpose_ginibreAngularBCHCommutator,Matrix.transpose_smul,
      transpose_ginibreCausalFilterWindow,ginibreCausalFilterWindow_neg,smul_neg]
  let i := Fin.last (2*N)
  let j := ginibreLinePrevious i
  apply integral_crossoverAngularMixedCubicVariation_eq_zero T hT _ _ _ _
    (fun x ↦ hY x j) (fun x ↦ hY x i) ?_ ?_
    (continuous_crossoverCompactCausalVariation a b N).aestronglyMeasurable
  · intro x
    change -Q (T x) j=-(-Q x j)ᵀ
    rw [hQ,Matrix.transpose_neg]
  · intro x
    change -Q (T x) i=-(-Q x i)ᵀ
    rw [hQ,Matrix.transpose_neg]

end NHBandPoisson
