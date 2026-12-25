module

public import NHBandPoisson.CrossoverCompactBridgeDyadicModulus
public import NHBandPoisson.CrossoverLatticeInterpolation

/-! The compact bridge lattice has a canonical polygonal realization in
the Hilbert–Schmidt space of matrices. Its grid distances are the
chordal lengths of the corresponding increment products. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped BigOperators

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "E[" k "]" => EuclideanSpace ℂ (Fin k×Fin k)

def crossoverCompactUnitaryEmbedding {k : ℕ} (u : G[k]) : E[k] :=
  WithLp.toLp 2 (fun p : Fin k×Fin k ↦ u.val p.1 p.2)

theorem continuous_crossoverCompactUnitaryEmbedding (k : ℕ) :
    Continuous (crossoverCompactUnitaryEmbedding (k:=k)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin k×Fin k ↦ ℂ)).comp
    (continuous_pi fun p ↦ (continuous_apply p.2).comp
      ((continuous_apply p.1).comp continuous_subtype_val))

private theorem norm_crossoverCompactMatrixEmbedding {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) :
    ‖(WithLp.toLp 2 (fun p : Fin k×Fin k ↦ A p.1 p.2):E[k])‖=
      Real.sqrt (ginibreHilbertSchmidtSq A) := by
  rw [PiLp.norm_eq_of_L2,ginibreHilbertSchmidtSq_eq_sum]
  change Real.sqrt (∑ p : Fin k×Fin k,‖A p.1 p.2‖^2)=_
  rw [← Finset.univ_product_univ,Finset.sum_product]

theorem dist_crossoverCompactUnitaryEmbedding {k : ℕ} (u v : G[k]) :
    dist (crossoverCompactUnitaryEmbedding v) (crossoverCompactUnitaryEmbedding u)=
      ginibreUnitaryChordalLength (u⁻¹*v) := by
  rw [ginibreUnitaryChordalLength_inv_mul,dist_eq_norm]
  exact norm_crossoverCompactMatrixEmbedding (v.val-u.val)

def crossoverCompactBridgeGrid {k : ℕ} (l : ℕ)
    (x : Fin (l+1)→G[k]) (i : Fin (l+2)) : E[k] :=
  crossoverCompactUnitaryEmbedding (ginibreGroupIntervalProduct x 0 i.val)

theorem measurable_crossoverCompactBridgeGrid {k : ℕ} (l : ℕ) :
    Measurable (crossoverCompactBridgeGrid (k:=k) l) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (continuous_crossoverCompactUnitaryEmbedding k).measurable.comp
    (measurable_ginibreGroupIntervalProduct (l+1) 0 i.val)

theorem dist_crossoverCompactBridgeGrid {k l : ℕ} (x : Fin (l+1)→G[k])
    {i j : Fin (l+2)} (hij : i≤j) :
    dist (crossoverCompactBridgeGrid l x j) (crossoverCompactBridgeGrid l x i)=
      ginibreUnitaryChordalLength (ginibreGroupIntervalProduct x i.val j.val) := by
  let A := ginibreGroupIntervalProduct x 0 i.val
  let B := ginibreGroupIntervalProduct x i.val j.val
  let C := ginibreGroupIntervalProduct x 0 j.val
  have h := ginibreGroupIntervalProduct_add_adjacent x (Nat.zero_le i.val) hij
    (Nat.le_of_lt_succ j.isLt)
  have hBC : A⁻¹*C=B := by
    change A*B=C at h
    rw [← h,inv_mul_cancel_left]
  unfold crossoverCompactBridgeGrid
  rw [dist_crossoverCompactUnitaryEmbedding]
  exact congrArg ginibreUnitaryChordalLength hBC

def crossoverCompactBridgeInterpolatedPath {k : ℕ} (l : ℕ)
    (x : Fin (l+1)→G[k]) : C(unitInterval,E[k]) :=
  crossoverLatticeInterpolatedPath l (crossoverCompactBridgeGrid l x)

theorem measurable_crossoverCompactBridgeInterpolatedPath {k : ℕ} (l : ℕ) :
    Measurable (crossoverCompactBridgeInterpolatedPath (k:=k) l) :=
  (continuous_crossoverLatticeInterpolatedPath l).measurable.comp
    (measurable_crossoverCompactBridgeGrid l)

theorem crossoverCompactBridgeInterpolatedPath_at_grid {k : ℕ} (l : ℕ)
    (x : Fin (l+1)→G[k]) (i : Fin (l+2)) :
    crossoverCompactBridgeInterpolatedPath l x (crossoverGridEndpoint l i)=
      crossoverCompactBridgeGrid l x i :=
  crossoverLatticeInterpolatedPath_at_grid l (crossoverCompactBridgeGrid l x) i

def crossoverCompactBridgeInterpolatedLaw (k l : ℕ) {τ : ℝ} (hτ : 0<τ) :
    ProbabilityMeasure C(unitInterval,E[k]) :=
  let μ := ginibreSpectralHeatBridge k τ l
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_ginibreSpectralHeatBridge k hτ l
  observationLaw μ (measurable_crossoverCompactBridgeInterpolatedPath l)

attribute [local irreducible] crossoverCompactBridgeGrid ginibreUnitaryChordalLength

set_option maxHeartbeats 2800000 in
theorem dist_crossoverCompactBridgeGrid_le {k l : ℕ}
    (x : Fin (l+1)→G[k]) (i j : Fin (l+2)) (r : ℕ) (hij : i≤j)
    (hLen : j.val-i.val≤2^r) :
    dist (crossoverCompactBridgeGrid l x j) (crossoverCompactBridgeGrid l x i)≤
      crossoverCompactGridModulus r x := by
  have hPair : (i,j)∈crossoverCompactGridPairs (l+1) r :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij,hLen⟩
  let f (p : Fin (l+2)×Fin (l+2)) :=
    ginibreUnitaryChordalLength (ginibreGroupIntervalProduct x p.1.val p.2.val)
  have hBound : f (i,j)≤(crossoverCompactGridPairs (l+1) r).sup'
      (crossoverCompactGridPairs_nonempty (l+1) r) f :=
    Finset.le_sup' f hPair
  have hDist : dist (crossoverCompactBridgeGrid l x j) (crossoverCompactBridgeGrid l x i)=f (i,j) :=
    dist_crossoverCompactBridgeGrid x hij
  exact hDist.trans_le hBound

end NHBandPoisson
