module

public import NHBandPoisson.CrossoverBulkPositiveClippedDensity
public import NHBandPoisson.CrossoverTrueFrameHeightTight
public import NHBandPoisson.CrossoverCenterPhysicalDeterminantMeasurable

/-! The exact clipped positive density in hierarchical coordinates
keeps the physical frames and their inverses bounded outside a small mass. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

variable {k l : ℕ}
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "U[" k "," l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ

def crossoverPhysicalFrameHeightExit (B : ℝ) : Set U[k,l] :=
  {x | ∃ i,B<max ‖ginibreFramePhysicalPrefix x i‖ ‖(ginibreFramePhysicalPrefix x i)⁻¹‖}

theorem measurableSet_crossoverPhysicalFrameHeightExit (B : ℝ) :
    MeasurableSet (crossoverPhysicalFrameHeightExit (k:=k) (l:=l) B) := by
  rw [show crossoverPhysicalFrameHeightExit (k:=k) (l:=l) B=
      ⋃ i : Fin (l+1),{x | B<max ‖ginibreFramePhysicalPrefix x i‖ ‖(ginibreFramePhysicalPrefix x i)⁻¹‖} by
    ext x; simp only [crossoverPhysicalFrameHeightExit,mem_ofPred_eq,mem_iUnion]]
  apply MeasurableSet.iUnion
  intro i
  have hH := measurable_ginibreFramePhysicalPrefix (k:=k+1) (n:=l) i
  have hInv : Measurable (fun A : M ↦ A⁻¹) := measurable_crossoverPhysicalMatrixInv measurable_id
  exact measurableSet_lt measurable_const (hH.norm.max (hInv.comp hH).norm)

set_option maxHeartbeats 6000000 in
theorem exists_crossoverBulkPositiveClipped_physicalFrameHeight_tube
    (k : ℕ) (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hδ : 0<δ) (hδ₁ : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQ : Tendsto q atTop (𝓝 q₀))
    (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (hW : ∀ n,0<W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (q n) (W n:ℝ)).PosDef)
    (ε : ℝ) {e : ℝ} (he : 0<e) :
    let κ n := (ginibreFrameHierarchicalLaw (l n) (q n) (W n) (hK n) (k+1)).withDensity
      (crossoverBulkPositiveClippedReferenceDensity ε (q n) (W n))
    let read n := (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm
    ∃ B>0,∀ᶠ n in atTop,κ n ((read n) ⁻¹' crossoverPhysicalFrameHeightExit B)≤ENNReal.ofReal e := by
  intro κ read
  let T n := ginibreFrameTrueTangentMeasure k (l n) (W n) (q n)
  let N n := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) (q n)
  obtain ⟨m,hm,hMass⟩ := exists_tendsto_ginibreFrameTrueTangentMeasure_univ k q hq₀ hδ hδ₁
    hq hBulk hQ l W hl hW hWide hτ hRatio
  let p := e/(m+1)
  have hp : 0<p := by unfold p; positivity
  obtain ⟨B,hB,hTail⟩ := exists_trueFrame_physicalPrefix_and_inverse_height_tube k q hq₀ hδ
    hδ₁ hq hBulk hQ l W hl hW hWide hτ hRatio hp
  refine ⟨B,hB,?_⟩
  have hM' : ENNReal.ofReal m<ENNReal.ofReal (m+1) := ENNReal.ofReal_lt_ofReal_iff
    (by positivity : 0<m+1) |>.mpr (lt_add_one m)
  filter_upwards [hTail,hMass.eventually_le_const hM',
    hMass.eventually_const_lt (ENNReal.ofReal_pos.mpr hm)] with n hn hMn hPos
  let S : Set U[k,l n] := crossoverPhysicalFrameHeightExit B
  let A := ginibreFrameQuadraticReadoutEquiv (k+1) (l n)
  have hS : MeasurableSet S := measurableSet_crossoverPhysicalFrameHeightExit B
  have hMap : ((T n).restrict (ginibreFrameClippingBox ε)).map A=κ n :=
    map_crossoverBulkPositiveClippedReferenceDensity (k:=k) hδ hδ₁ (hq n) (hBulk n)
      (W n) (hW n) ε (hK n)
  change κ n (A.symm ⁻¹' S)≤_
  rw [← hMap,Measure.map_apply A.measurable (A.symm.measurable hS)]
  have hPre : A ⁻¹' (A.symm ⁻¹' S)=S := by
    ext x
    simp only [mem_preimage,MeasurableEquiv.symm_apply_apply]
  rw [hPre]
  have hNeTop : T n univ≠⊤ := (hMn.trans_lt ENNReal.ofReal_lt_top).ne
  have hNorm : T n S=T n univ*N n S := by
    change (T n) S=(T n) univ*(((T n) univ)⁻¹ • T n) S
    rw [Measure.smul_apply,smul_eq_mul,← mul_assoc,ENNReal.mul_inv_cancel hPos.ne' hNeTop,one_mul]
  calc
    ((T n).restrict (ginibreFrameClippingBox ε)) S ≤ T n S := Measure.restrict_le_self S
    _ = T n univ*N n S := hNorm
    _ ≤ ENNReal.ofReal (m+1)*ENNReal.ofReal p := mul_le_mul' hMn hn
    _ = ENNReal.ofReal e := by
      rw [← ENNReal.ofReal_mul (by positivity : 0≤m+1)]
      congr 1
      unfold p
      field_simp [(by positivity : 0<m+1).ne']

end NHBandPoisson
