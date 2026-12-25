module

public import NHBandPoisson.CrossoverCenterPhysicalTensorTerms
public import NHBandPoisson.GinibreMatrixExponentialQuadraticControl
public import NHBandPoisson.GinibreShiftedTensorQuadraticDeterminant

/-! The actual center edge determinant on the triangular and compact
charts has one extensive second-order expansion with a uniform cubic error. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "P[" k "]" => Matrix (F[k]×F[k]) (F[k]×F[k]) ℂ
local notation "X[" k "]" => HermitianMatrixCoordinates (k+1)

set_option maxHeartbeats 20000000 in
theorem exists_crossoverCenterPhysicalDeterminant_quadratic_error_withEnergyBound (k : ℕ) :
    ∃ C H ε : ℝ, 0≤C ∧ 0≤H ∧ 0<ε ∧ ∀ (l : ℕ), 3≤l+1 →
      ∀ (x : J[l]→X[k]) (Y : J[l]→M[k]) (r : J[l]→ℝ) {ρ : ℝ}, 0≤ρ → ρ≤ε →
      (∀ i, 0≤r i ∧ r i≤ρ) → (∀ i, ‖Y i‖≤r i) →
      (∀ i, ginibreFrameCoordinateSize (x ((finRotate (l+1)).symm i))≤r i) →
      (∀ i, ginibreFrameCoordinateSize (x i)≤r i) →
      (∀ i, ginibreFrameCoordinateSize (x (finRotate (l+1) i))≤r i) →
      let T := crossoverCenterPhysicalTensorTerms x Y
      let B := ∑ j, (T j).linear
      let Q := ∑ j, (T j).quadratic (crossoverCenterPhysicalTensorLeftQuadratic x j)
        (crossoverCenterPhysicalTensorRightQuadratic Y j)
      let A := ginibreFlatAugmentedSiteEdge (l+1) 0 ⊗ₖ (1:P[k])
      let D := crossoverLocalGaugedAugmented (crossoverCenterPhysicalBackward x) (crossoverCenterPhysicalForward x)
        (fun _ ↦ 1) (crossoverCenterPhysicalAngular Y) 0
      ∃ z : ℂ, D.det=A.det*Complex.exp z ∧
        ‖z-((A⁻¹*B).trace+crossoverEdgeTraceLogCoefficient A B Q)‖≤C*ρ*∑ i,(r i)^2 ∧
      ∃ u : ℂ, D.det=A.det*Complex.exp u ∧ ‖u-(A⁻¹*B).trace‖ ≤ H*∑ i,(r i)^2 := by
  obtain ⟨K₀,δ,hK₀,hδ,hFrame⟩ := exists_crossoverCenterPhysicalPositiveCovariance_control k
  let K := K₀+1
  let L : ℝ := 40
  let q : ℝ := Fintype.card (Bool×(F[k]×F[k]))
  let b := 600*K
  let η := L*(3*q*b)
  let ε := min δ (min 1 (2*η)⁻¹)
  let C := 18*q^3*(L*b)^3+3*q^2*(L*b)+4*q^2*(L*b)^2
  let H := 3*q^2*(L*b+2*(L*b)^2)
  have hK : 0<K := by unfold K; positivity
  have hL : 0<L := by unfold L; norm_num
  have hq : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have hb : 0<b := by unfold b; positivity
  have hη : 0<η := by unfold η; positivity
  refine ⟨C,H,ε,by unfold C; positivity,by unfold H; positivity,lt_min hδ (lt_min zero_lt_one (inv_pos.mpr (by positivity))),?_⟩
  intro l hl x Y r ρ hρ hρε hr hY hxPrev hx hxNext T B Q A D
  have hρ₁ : ρ≤1 := hρε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρδ : ρ≤δ := hρε.trans (min_le_left _ _)
  have hAngle (i : J[l]) : GinibreQuadraticMatrixControl (r i) 4 (crossoverCenterPhysicalAngular Y i) 1
      ((-Complex.I) • Y i) ((1/2:ℂ) • ((-Complex.I) • Y i)^2) := by
    have hZ : ‖(-Complex.I) • Y i‖≤r i := by simpa only [norm_smul,norm_neg,Complex.norm_I,one_mul] using hY i
    exact ginibreMatrixExponential_quadratic_control (Nat.succ_pos k) _ (hr i).1 ((hr i).2.trans hρ₁) hZ
  have hId (i : J[l]) : GinibreQuadraticMatrixControl (r i) 1 (1:M[k]) 1 0 0 := by
    simpa only [norm_one] using GinibreQuadraticMatrixControl.const (r i) (hr i).1 (1:M[k])
  have hLft (j : Fin 5) (i : J[l]) : GinibreQuadraticMatrixControl (r i) K ((T j).left i) (T j).flatLeft
      ((T j).linearLeft i) (crossoverCenterPhysicalTensorLeftQuadratic x j i) := by
    have hBack := hFrame (x ((finRotate (l+1)).symm i)) (x i) (hr i).1 ((hr i).2.trans hρδ) (hxPrev i) (hx i)
    have hFront := hFrame (x i) (x (finRotate (l+1) i)) (hr i).1 ((hr i).2.trans hρδ) (hx i) (hxNext i)
    have hKC : K₀≤K := le_add_of_nonneg_right zero_le_one
    have h1K : 1≤K := le_add_of_nonneg_left hK₀.le
    have hNext : (finRotate (l+1)).symm (finRotate (l+1) i)=i := (finRotate (l+1)).symm_apply_apply i
    let n := finRotate (l+1) i
    let A₁ := ginibreLocalSpecialEdgeCovariance (crossoverCenterPhysicalBackward x i) (crossoverCenterPhysicalForward x i)
    let A₂ := ginibreLocalSpecialEdgeCovariance (crossoverCenterPhysicalBackward x n) (crossoverCenterPhysicalForward x n)
    let L₁ := crossoverCenterPhysicalPositiveLocalLinear (x ((finRotate (l+1)).symm i)) (x i)
    let Q₁ := crossoverCenterPhysicalPositiveLocalQuadratic (x ((finRotate (l+1)).symm i)) (x i)
    have hA₂ : A₂=ginibreLocalSpecialEdgeCovariance (ginibreFrameTriangular (x i))⁻¹ (ginibreFrameTriangular (x n)) := by
      unfold A₂ crossoverCenterPhysicalBackward crossoverCenterPhysicalForward n
      rw [hNext]
    fin_cases j
    · change GinibreQuadraticMatrixControl (r i) K (1:M[k]) 1 0 0
      exact (hId i).weaken (hr i).1 h1K
    · change GinibreQuadraticMatrixControl (r i) K A₂.toBlocks₁₁ ((2/9:ℂ) • (1:M[k]))
        (crossoverCenterPhysicalPositiveLocalLinear (x ((finRotate (l+1)).symm n)) (x n)).toBlocks₁₁
        (crossoverCenterPhysicalPositiveLocalQuadratic (x ((finRotate (l+1)).symm n)) (x n)).toBlocks₁₁
      rw [hA₂,show (finRotate (l+1)).symm n=i from hNext]
      exact hFront.1.weaken (hr i).1 hKC
    · change GinibreQuadraticMatrixControl (r i) K A₁.toBlocks₂₂ ((2/9:ℂ) • (1:M[k])) L₁.toBlocks₂₂ Q₁.toBlocks₂₂
      exact hBack.2.2.2.weaken (hr i).1 hKC
    · change GinibreQuadraticMatrixControl (r i) K A₂.toBlocks₁₂ ((1/9:ℂ) • (1:M[k]))
        (crossoverCenterPhysicalPositiveLocalLinear (x ((finRotate (l+1)).symm n)) (x n)).toBlocks₁₂
        (crossoverCenterPhysicalPositiveLocalQuadratic (x ((finRotate (l+1)).symm n)) (x n)).toBlocks₁₂
      rw [hA₂,show (finRotate (l+1)).symm n=i from hNext]
      exact hFront.2.1.weaken (hr i).1 hKC
    · change GinibreQuadraticMatrixControl (r i) K A₁.toBlocks₂₁ ((1/9:ℂ) • (1:M[k])) L₁.toBlocks₂₁ Q₁.toBlocks₂₁
      exact hBack.2.2.1.weaken (hr i).1 hKC
  have hRgt (j : Fin 5) (i : J[l]) : GinibreQuadraticMatrixControl (r i) 4 ((T j).right i) (T j).flatRight
      ((T j).linearRight i) (crossoverCenterPhysicalTensorRightQuadratic Y j i) := by
    fin_cases j
    · exact (hId i).weaken (hr i).1 (by norm_num)
    · exact hAngle i
    · exact (hId i).weaken (hr i).1 (by norm_num)
    · exact hAngle i
    · exact (hId i).weaken (hr i).1 (by norm_num)
  have hScalar (j : Fin 5) : ‖(T j).scalar‖=1 := by fin_cases j <;> exact norm_one
  have hCast : (∑ j : Fin 5, (30:ℝ)*‖(T j).scalar‖*K*4)=b := by
    simp only [hScalar,mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold b
    push_cast
    ring
  have hSmall : L*(3*q*b*ρ)≤1/2 := by
    calc
      _ = η*ρ := by unfold η; ring
      _ ≤ η*(2*η)⁻¹ := mul_le_mul_of_nonneg_left
        (hρε.trans ((min_le_right _ _).trans (min_le_right _ _))) hη.le
      _ = _ := by field_simp [hη.ne']
  have hFlat := isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l 0
    (by norm_num : (0:ℝ)<1) (by simp)
  obtain ⟨z,hDet,hError,u,hu,hEnergy⟩ := exists_ginibreShiftedTensorQuadraticDeterminant_withEnergyBound T
    (crossoverCenterPhysicalTensorLeftQuadratic x) (crossoverCenterPhysicalTensorRightQuadratic Y) 0 hFlat.1
    (crossoverCenterPhysicalTensorTerms_offset x Y) r hρ hρ₁ hr hL.le (fun _ ↦ K) (fun _ ↦ 4)
    hLft hRgt (hFlat.2.trans (by unfold L; norm_num)) (sum_flat_crossoverCenterPhysicalTensorTerms hl x Y)
    (by rw [hCast]; exact hSmall)
  have hActual : (∑ j,(T j).actual)=D.submatrix (ginibreRingAugmentedTensorEquiv l (k+1))
      (ginibreRingAugmentedTensorEquiv l (k+1)) := sum_actual_crossoverCenterPhysicalTensorTerms hl x Y
  rw [hActual,Matrix.det_submatrix_equiv_self] at hDet hu
  rw [hCast] at hError hEnergy
  exact ⟨z,hDet,hError,u,hu,hEnergy⟩

theorem exists_crossoverCenterPhysicalDeterminant_quadratic_error (k : ℕ) :
    ∃ C ε : ℝ, 0≤C ∧ 0<ε ∧ ∀ (l : ℕ), 3≤l+1 →
      ∀ (x : J[l]→X[k]) (Y : J[l]→M[k]) (r : J[l]→ℝ) {ρ : ℝ}, 0≤ρ → ρ≤ε →
      (∀ i, 0≤r i ∧ r i≤ρ) → (∀ i, ‖Y i‖≤r i) →
      (∀ i, ginibreFrameCoordinateSize (x ((finRotate (l+1)).symm i))≤r i) →
      (∀ i, ginibreFrameCoordinateSize (x i)≤r i) →
      (∀ i, ginibreFrameCoordinateSize (x (finRotate (l+1) i))≤r i) →
      let T := crossoverCenterPhysicalTensorTerms x Y
      let B := ∑ j, (T j).linear
      let Q := ∑ j, (T j).quadratic (crossoverCenterPhysicalTensorLeftQuadratic x j)
        (crossoverCenterPhysicalTensorRightQuadratic Y j)
      let A := ginibreFlatAugmentedSiteEdge (l+1) 0 ⊗ₖ (1:P[k])
      let D := crossoverLocalGaugedAugmented (crossoverCenterPhysicalBackward x) (crossoverCenterPhysicalForward x)
        (fun _ ↦ 1) (crossoverCenterPhysicalAngular Y) 0
      ∃ z : ℂ, D.det=A.det*Complex.exp z ∧
        ‖z-((A⁻¹*B).trace+crossoverEdgeTraceLogCoefficient A B Q)‖≤C*ρ*∑ i,(r i)^2 := by
  obtain ⟨C,H,ε,hC,_,hε,hs⟩ := exists_crossoverCenterPhysicalDeterminant_quadratic_error_withEnergyBound k
  refine ⟨C,ε,hC,hε,?_⟩
  intro l hl x Y r ρ hρ hr hR hY hPrev hHere hNext T B Q A D
  obtain ⟨z,hz,hErr,_⟩ := hs l hl x Y r hρ hr hR hY hPrev hHere hNext
  exact ⟨z,hz,hErr⟩

end NHBandPoisson
