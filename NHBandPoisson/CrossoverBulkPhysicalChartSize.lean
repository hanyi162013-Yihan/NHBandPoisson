module

public import NHBandPoisson.CrossoverBulkNormalizedScalarFactor

/-! A local maximum controls the bulk determinant chart and bounds
its total energy by the separate energies of the reference fields. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)

def crossoverBulkPhysicalChartSize (x : J→X) (S Y : J→M) (i : J) : ℝ :=
  let p := finRotate (l+1)
  let angle := max ‖Y i‖ ‖Y (p.symm i)‖
  let frame := max (ginibreFrameCoordinateSize (x (p.symm i)))
    (max (ginibreFrameCoordinateSize (x i)) (ginibreFrameCoordinateSize (x (p i))))
  max ‖S i-1‖ (max angle frame)

theorem crossoverBulkPhysicalChartSize_bounds (x : J→X) (S Y : J→M) (i : J) :
    let r := crossoverBulkPhysicalChartSize x S Y i
    0≤r ∧ ‖S i-1‖≤r ∧ (‖Y i‖≤r ∧ ‖Y ((finRotate (l+1)).symm i)‖≤r) ∧
      ginibreFrameCoordinateSize (x ((finRotate (l+1)).symm i))≤r ∧
      ginibreFrameCoordinateSize (x i)≤r ∧ ginibreFrameCoordinateSize (x (finRotate (l+1) i))≤r := by
  intro r
  have hRad : ‖S i-1‖≤r := le_max_left _ _
  have hAngle : max ‖Y i‖ ‖Y ((finRotate (l+1)).symm i)‖≤r :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hFrame : max (ginibreFrameCoordinateSize (x ((finRotate (l+1)).symm i)))
      (max (ginibreFrameCoordinateSize (x i)) (ginibreFrameCoordinateSize (x (finRotate (l+1) i))))≤r :=
    (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨(norm_nonneg _).trans hRad,hRad,
    ⟨(le_max_left _ _).trans hAngle,(le_max_right _ _).trans hAngle⟩,
    (le_max_left _ _).trans hFrame,
    (le_max_left _ _).trans ((le_max_right _ _).trans hFrame),
    (le_max_right _ _).trans ((le_max_right _ _).trans hFrame)⟩

private theorem max_pow_le_pow_add_pow (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (p : ℕ) :
    (max a b)^p≤a^p+b^p := by
  rcases le_total a b with h|h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (pow_nonneg ha _)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (pow_nonneg hb _)

theorem sum_pow_crossoverBulkPhysicalChartSize_le (x : J→X) (S Y : J→M) (p : ℕ) :
    (∑ i,(crossoverBulkPhysicalChartSize x S Y i)^p)≤
      (∑ i,‖S i-1‖^p)+2*(∑ i,‖Y i‖^p)+3*(∑ i,(ginibreFrameCoordinateSize (x i))^p) := by
  let t := finRotate (l+1)
  let v (i : J) := ‖Y i‖
  let f (i : J) := ginibreFrameCoordinateSize (x i)
  have hv i : 0≤v i := norm_nonneg _
  have hf i : 0≤f i := ginibreFrameCoordinateSize_nonneg _
  let A i := max (v i) (v (t.symm i))
  let B i := max (f (t.symm i)) (max (f i) (f (t i)))
  have hA i : 0≤A i := (hv i).trans (le_max_left _ _)
  have hB i : 0≤B i := (hf (t.symm i)).trans (le_max_left _ _)
  have hBound (i : J) : (crossoverBulkPhysicalChartSize x S Y i)^p≤
      ‖S i-1‖^p+((v i)^p+(v (t.symm i))^p)+((f (t.symm i))^p+((f i)^p+(f (t i))^p)) := by
    change (max ‖S i-1‖ (max (A i) (B i)))^p≤_
    have hLeft := max_pow_le_pow_add_pow (v i) (v (t.symm i)) (hv i) (hv _) p
    have hRight := (max_pow_le_pow_add_pow (f (t.symm i)) (max (f i) (f (t i)))
      (hf _) ((hf i).trans (le_max_left _ _)) p).trans
      (add_le_add le_rfl (max_pow_le_pow_add_pow (f i) (f (t i)) (hf i) (hf _) p))
    refine (max_pow_le_pow_add_pow _ _ (norm_nonneg _) ((hA i).trans (le_max_left _ _)) p).trans ?_
    have h := (max_pow_le_pow_add_pow (A i) (B i) (hA i) (hB i) p).trans (add_le_add hLeft hRight)
    linarith only [h]
  refine (Finset.sum_le_sum fun i _ ↦ hBound i).trans_eq ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  rw [Equiv.sum_comp t.symm (fun i ↦ (v i)^p),
    Equiv.sum_comp t.symm (fun i ↦ (f i)^p),Equiv.sum_comp t (fun i ↦ (f i)^p)]
  unfold v f
  ring

end NHBandPoisson
