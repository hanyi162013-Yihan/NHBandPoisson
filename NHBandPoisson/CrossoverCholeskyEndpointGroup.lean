module

public import NHBandPoisson.CrossoverCholeskyEndpointInverse
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! The Cholesky endpoint coordinates form the group of lower triangular
matrices with positive diagonal. Their weighted Euclidean volume is Haar. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

def CrossoverCholeskyEndpointGroup (k : ℕ) := crossoverCholeskyEndpointSpace k

local notation "G[" k "]" => CrossoverCholeskyEndpointGroup k
local notation "Y[" k "]" => crossoverCholeskyEndpointSpace k

theorem crossoverCholeskyEndpointLeftTranslate_zero_left (k : ℕ) (p : Y[k]) :
    crossoverCholeskyEndpointLeftTranslate k (crossoverCholeskyEndpointZero k) p=p := by
  apply injective_crossoverCholeskyStateFromEndpoints_matrix k
  change (crossoverCholeskyStateFromEndpoints k (crossoverCholeskyEndpointLeftTranslate k
    (crossoverCholeskyEndpointZero k) p)).2=(crossoverCholeskyStateFromEndpoints k p).2
  rw [crossoverCholeskyEndpointLeftTranslate_matrix,crossoverCholeskyStateFromEndpoints_zero,Matrix.one_mul]

theorem crossoverCholeskyEndpointInv_mul (k : ℕ) (p : Y[k]) :
    crossoverCholeskyEndpointLeftTranslate k (crossoverCholeskyEndpointInv k p) p=
      crossoverCholeskyEndpointZero k := by
  apply injective_crossoverCholeskyStateFromEndpoints_matrix k
  change (crossoverCholeskyStateFromEndpoints k (crossoverCholeskyEndpointLeftTranslate k
    (crossoverCholeskyEndpointInv k p) p)).2=
      (crossoverCholeskyStateFromEndpoints k (crossoverCholeskyEndpointZero k)).2
  have hD : IsUnit (crossoverCholeskyStateFromEndpoints k p).2.det := by
    rw [det_crossoverCholeskyStateFromEndpoints]
    exact isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
  rw [crossoverCholeskyEndpointLeftTranslate_matrix,crossoverCholeskyEndpointInv_matrix,
    crossoverCholeskyStateFromEndpoints_zero,Matrix.nonsing_inv_mul _ hD]

instance (k : ℕ) : TopologicalSpace G[k] := inferInstanceAs (TopologicalSpace Y[k])
instance (k : ℕ) : MeasurableSpace G[k] := inferInstanceAs (MeasurableSpace Y[k])
instance (k : ℕ) : BorelSpace G[k] := inferInstanceAs (BorelSpace Y[k])
instance (k : ℕ) : SecondCountableTopology G[k] := inferInstanceAs (SecondCountableTopology Y[k])
instance (k : ℕ) : T2Space G[k] := inferInstanceAs (T2Space Y[k])

instance (k : ℕ) : LocallyCompactSpace G[k] := by
  change LocallyCompactSpace Y[k]
  induction k with
  | zero => exact inferInstanceAs (LocallyCompactSpace ℝ)
  | succ k ih =>
    let := ih
    change LocallyCompactSpace (Y[k]×(ℝ×EuclideanSpace ℝ (Fin (k+1)×Fin 2)))
    infer_instance

instance (k : ℕ) : Group G[k] := by
  letI : Mul G[k] := ⟨crossoverCholeskyEndpointLeftTranslate k⟩
  letI : One G[k] := ⟨crossoverCholeskyEndpointZero k⟩
  letI : Inv G[k] := ⟨crossoverCholeskyEndpointInv k⟩
  exact Group.ofLeftAxioms (crossoverCholeskyEndpointLeftTranslate_assoc k)
    (crossoverCholeskyEndpointLeftTranslate_zero_left k) (crossoverCholeskyEndpointInv_mul k)

instance (k : ℕ) : IsTopologicalGroup G[k] where
  continuous_mul := continuous_crossoverCholeskyEndpointLeftTranslate k
  continuous_inv := continuous_crossoverCholeskyEndpointInv k

def crossoverCholeskyEndpointHaar (k : ℕ) : Measure G[k] := crossoverCholeskySequentialHaarMeasure k

instance (k : ℕ) : (crossoverCholeskyEndpointHaar k).IsHaarMeasure where
  lt_top_of_isCompact := by
    change ∀ s : Set Y[k], IsCompact s → crossoverCholeskySequentialHaarMeasure k s < ∞
    intro s hs
    exact hs.measure_lt_top
  map_mul_left_eq_self := map_crossoverCholeskyEndpointLeftTranslate_haar k
  open_pos := by
    change ∀ s : Set Y[k], IsOpen s → s.Nonempty → crossoverCholeskySequentialHaarMeasure k s≠0
    intro s hs hne
    exact (hs.measure_pos _ hne).ne'

theorem crossoverCholeskyEndpointHaar_unique (k : ℕ) (μ : Measure G[k])
    [IsLocallyFiniteMeasure μ] [μ.IsMulLeftInvariant] :
    ∃ c : ℝ≥0∞, μ=c • crossoverCholeskyEndpointHaar k := by
  refine ⟨Measure.haarScalarFactor μ (crossoverCholeskyEndpointHaar k),?_⟩
  exact Measure.isMulLeftInvariant_eq_smul_of_innerRegular μ (crossoverCholeskyEndpointHaar k)

end NHBandPoisson
