module

public import NHBandPoisson.CrossoverCompactHaarLocalBlock
public import NHBandPoisson.CrossoverCyclicJacobianFeedback

/-! Product Haar volume gives one local power-map density ratio per
site and one determinant from closing the cyclic derivative. -/

@[expose] public noncomputable section

open Matrix Set
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => Fin k × Fin k
local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem exists_crossoverCompactHaarCyclicFactor (_hk : 0<k) {qMax : ℝ} (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1) :
    ∃ δ>0,∀ (l : ℕ) (q : ℝ),q∈Icc (0:ℝ) qMax → ∀ x : Fin (l+1)×I→ℝ,
      (∀ i,‖ginibreCyclicCoordinateMatrix x i‖≤δ) →
      let p := (finRotate (l+1)).symm
      let a := ginibreAngularIncrementWeight q
      let b := 1-a
      let ξ := ginibreCyclicCoordinateMatrix x
      let y := ginibreCyclicCoordinateTransfer p a b x
      let A (i : Fin (l+1)) := ginibreAngularLocalRightBlock a b (ξ (p i)) (ξ i)
      let B (i : Fin (l+1)) := ginibreAngularLocalLeftBlock a b (ξ (p i)) (ξ i)
      let C (i : Fin (l+1)) := -((A i)⁻¹*B i)
      |(ginibreCyclicCoordinateJacobianMatrix p a b x).det| *
        (ginibreAngularProductChartDensity y/ginibreAngularProductChartDensity x) =
      |(1-C 0*crossoverRecursionColumn C (Fin.last l)).det| *
        (∏ i, b^(k*k)*(ginibreExponentialChartDensity (b • ginibreAngularCoordinateSlice k i x)/
            ginibreExponentialChartDensity (ginibreAngularCoordinateSlice k i x))) := by
  obtain ⟨r,hr,hLocal⟩ := exists_ginibreExponentialChartDensity_mul_abs_det_angularRightBlock k
  obtain ⟨_,s,_,hs,hPos⟩ := exists_abs_log_ginibreExponentialChartDensity_sub_le_sq k
  obtain ⟨e,he,hDiff⟩ := exists_ginibreHermitianLogProduct_differentiableAt_real (k:=k)
  obtain ⟨D,hD,hWeights⟩ := exists_ginibreAngularIncrementWeight_abs_bound hqMax₀ hqMax₁
  have hD₀ : 0<D := zero_lt_one.trans_le hD
  let δ := min r (min s e)/(2*D)
  refine ⟨δ,div_pos (lt_min hr (lt_min hs he)) (by positivity),?_⟩
  intro l q hq x hx p a b ξ y A B C
  let H := @ginibreExponentialChartDensity k
  let read := ginibreHermitianCoordinateReadout k
  let X (i : Fin (l+1)) := ginibreAngularCoordinateSlice k i x
  let Y (i : Fin (l+1)) := ginibreAngularCoordinateSlice k i y
  let Z := ginibreCyclicIncrementTransfer p a b ξ
  have hb : 0<b := (by norm_num : (0:ℝ)<1/2).trans_le
    (ginibreAngularIncrementWeight_contracts q hq.1 (hq.2.trans_lt hqMax₁)).1
  obtain ⟨haW,hbW⟩ := hWeights q hq
  have hδ : D*δ=min r (min s e)/2 := by dsimp only [δ]; field_simp
  have hMin : D*δ<min r (min s e) := by rw [hδ]; exact half_lt_self (lt_min hr (lt_min hs he))
  have hξ (i : Fin (l+1)) : (ξ i).IsHermitian := by
    dsimp only [ξ,ginibreCyclicCoordinateMatrix]
    rw [ginibreHermitianCoordinateMap_apply]
    exact isHermitian_ginibreHermitianRealCoordinates _
  have hX (i : Fin (l+1)) : X i=read (ξ i) :=
    (ginibreHermitianCoordinateReadout_leftInverse k _).symm
  have hY (i : Fin (l+1)) : Y i=read (Z i) := by funext j; rfl
  have hNorm (w : ℝ) (hw : |w|≤D) (i : Fin (l+1)) : ‖w • ξ i‖≤D*δ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hw (hx i) (norm_nonneg _) hD₀.le
  have hA (i : Fin (l+1)) : ‖a • ξ (p i)‖≤D*δ := hNorm a haW _
  have hB (i : Fin (l+1)) : ‖b • ξ i‖≤D*δ := hNorm b hbW _
  have hHB (i : Fin (l+1)) : 0<H (b • X i) := by
    have hBound : ‖b • X i‖≤D*δ := by
      rw [hX i,← map_smul]
      exact (norm_ginibreHermitianCoordinateReadout_le_operator (b • ξ i)).trans (hB i)
    exact (hPos _ (hBound.trans_lt ((hMin.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)))).1
  have hJ (i : Fin (l+1)) : H (Y i) * |(A i).det| = b^(k*k)*H (b • X i) := by
    rw [hX i,hY i]
    change ginibreExponentialChartDensity (read (ginibreHermitianLogProduct (a • ξ (p i)) (b • ξ i))) *
      |(ginibreAngularLocalRightBlock a b (ξ (p i)) (ξ i)).det|=
      b^(k*k)*ginibreExponentialChartDensity (b • read (ξ i))
    have h := hLocal a b (ξ (p i)) (ξ i) (hξ _) (hξ _)
      ((hA i).trans_lt (hMin.trans_le (min_le_left _ _))) ((hB i).trans_lt (hMin.trans_le (min_le_left _ _)))
    simpa only [abs_of_pos hb] using h
  have hAunit (i : Fin (l+1)) : IsUnit (A i).det := by
    rw [isUnit_iff_ne_zero]
    intro hz
    have h := hJ i
    rw [hz,abs_zero,mul_zero] at h
    exact (mul_pos (pow_pos hb _) (hHB i)).ne' h.symm
  have hDLoc (i : Fin (l+1)) : DifferentiableAt ℝ (fun p : M×M ↦ ginibreHermitianLogProduct p.1 p.2)
      (a • ξ (p i),b • ξ i) := by
    apply hDiff
    rw [Prod.norm_def]
    exact (max_le (hA i) (hB i)).trans_lt ((hMin.trans_le (min_le_right _ _)).trans_le (min_le_right _ _))
  have hDet : (ginibreCyclicCoordinateJacobianMatrix p a b x).det =
      (∏ i,(A i).det)*(1-C 0*crossoverRecursionColumn C (Fin.last l)).det := by
    rw [ginibreCyclicCoordinateJacobianMatrix_eq_blocks p a b x hDLoc]
    exact det_crossoverCyclicJacobianBlocks A B hAunit
  have hProduct : (∏ i,H (Y i)*|(A i).det|)=∏ i,b^(k*k)*H (b • X i) :=
    Finset.prod_congr rfl fun i _ ↦ hJ i
  let R := |(1-C 0*crossoverRecursionColumn C (Fin.last l)).det|
  change |(ginibreCyclicCoordinateJacobianMatrix p a b x).det| * ((∏ i,H (Y i))/(∏ i,H (X i))) =
    R*(∏ i,b^(k*k)*(H (b • X i)/H (X i)))
  rw [hDet,abs_mul,Finset.abs_prod]
  calc
    _ = R*((∏ i,H (Y i) * |(A i).det|)/(∏ i,H (X i))) := by
      rw [Finset.prod_mul_distrib]
      dsimp only [R]
      ring
    _ = _ := by
      rw [hProduct,← Finset.prod_div_distrib]
      apply congrArg (fun z : ℝ ↦ R*z)
      apply Finset.prod_congr rfl
      intro i _
      ring

end NHBandPoisson
