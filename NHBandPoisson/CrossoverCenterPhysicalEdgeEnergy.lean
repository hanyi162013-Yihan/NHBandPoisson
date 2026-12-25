module

public import NHBandPoisson.CrossoverCenterExactRegularPin
public import NHBandPoisson.CrossoverCenterPhysicalDeterminantEnergy
public import NHBandPoisson.GinibreMatrixHeatEnergy

/-! On the regular chart the centered left edge is bounded by the
positive and physical angular energies of the absolute tail estimate. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)
local notation "V[" k "," l "]" => (J[l]×(F[k]×F[k])→ℝ)

theorem norm_crossoverCenterPhysicalAngularLog (k l : ℕ) (a : G[k]) (Z : V[k,l]) (i : J[l]) :
    ‖crossoverCenterPhysicalAngularLog a Z i‖=‖ginibreCyclicCoordinateMatrix Z i‖ := by
  let u := ginibreClosedHeightReadout a (crossoverCompactDecodedChartIncrements Z) i
  change ‖u.val * ginibreCyclicCoordinateMatrix Z i * u.valᴴ‖=_
  change ‖u.val * ginibreCyclicCoordinateMatrix Z i * (u⁻¹).val‖=_
  rw [CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]

set_option maxHeartbeats 6300000 in
theorem exists_norm_crossoverCenterPhysicalEdgeRatioPhaseRemoved_le_physicalEnergy (k : ℕ) :
    ∃ r C : ℝ, 0<r ∧ 0≤C ∧ ∀ {l : ℕ}, 3≤l+1 →
    ∀ (x : X[k,l]) (a : G[k]) (Z : V[k,l]),
      (∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤r) →
      (∀ i, ‖ginibreCyclicCoordinateMatrix Z i‖≤r) →
      let γ := crossoverCompactDecodedChartIncrements Z
      let P := ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x)
      let A := ∑ i, ginibreAngularStepEnergy (γ i)
      ‖crossoverCenterPhysicalEdgeRatioPhaseRemoved (ginibreFrameClosedTangentField x)
        (crossoverCenterPhysicalAngularLog a Z)‖≤Real.exp (C*(P+A)) := by
  obtain ⟨C,d,hC,hd,H⟩ := exists_norm_crossoverCenterPhysicalEdgeRatioPhaseRemoved_le_energy k
  let m := (k+1:ℝ)
  let r := min (d/4) (Real.pi/m)
  have hm : 0<m := by unfold m; positivity
  have hr : 0<r := lt_min (by positivity) (by positivity)
  let p := (Real.pi/2)^2
  let K := 4*(3+p)
  have hp : 0≤p := sq_nonneg _
  have hK : 0≤K := by unfold K; positivity
  refine ⟨r,C*K,hr,mul_nonneg hC hK,?_⟩
  intro l hL x a Z hX hZ γ P A
  let y := ginibreFrameClosedTangentField x
  let U := crossoverCenterPhysicalAngularLog a Z
  let s (i : J[l]) := ginibreFrameCoordinateSize (y i)
  let prev := (finRotate (l+1)).symm
  let next := finRotate (l+1)
  let t (i : J[l]) := ‖U i‖+s (prev i)+s i+s (next i)
  have hs (i : J[l]) : 0≤s i := Real.sqrt_nonneg _
  have hU (i : J[l]) : ‖U i‖≤r := by rw [norm_crossoverCenterPhysicalAngularLog]; exact hZ i
  have ht (i : J[l]) : 0≤t i ∧ t i≤d := by
    refine ⟨add_nonneg (add_nonneg (add_nonneg (norm_nonneg _) (hs _)) (hs _)) (hs _),?_⟩
    have hd' (j : J[l]) : s j≤d/4 := (hX j).trans (min_le_left _ _)
    have hUd := (hU i).trans (min_le_left _ _ : r≤d/4)
    unfold t
    linarith only [hd' (prev i),hd' i,hd' (next i),hUd]
  have hY (i : J[l]) : ‖U i‖^2≤p*ginibreAngularStepEnergy (γ i) := by
    rw [norm_crossoverCenterPhysicalAngularLog]
    let X := ginibreCyclicCoordinateMatrix Z i
    have hR : m * r ≤ Real.pi := by
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hm.le).trans_eq ?_
      field_simp
    have hHS : ginibreHilbertSchmidtSq X ≤ Real.pi^2 := calc
      _ ≤ m^2*‖X‖^2 := by
        rw [ginibreHilbertSchmidtSq_eq_sum]
        calc
          _ ≤ ∑ _i : F[k], ∑ _j : F[k], ‖X‖^2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              pow_le_pow_left₀ (norm_nonneg _) (norm_entry_le_ginibreL2OperatorNorm X i j) 2
          _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,m,Nat.cast_succ]; ring
      _ ≤ m^2*r^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hZ i) 2) (sq_nonneg m)
      _ = (m*r)^2 := by rw [mul_pow]
      _ ≤ Real.pi^2 := pow_le_pow_left₀ (mul_nonneg hm.le hr.le) hR 2
    refine (pow_le_pow_left₀ (norm_nonneg _) (l2_norm_le_sqrt_ginibreHilbertSchmidtSq X) 2).trans ?_
    rw [Real.sq_sqrt (ginibreHilbertSchmidtSq_nonneg' _)]
    exact ginibreHilbertSchmidtSq_le_angularStepEnergy X (isHermitian_ginibreCyclicCoordinateMatrix Z i) (γ i) rfl hHS
  have hPoint (i : J[l]) : (t i)^2 ≤ 4*(‖U i‖^2+s (prev i)^2+s i^2+s (next i)^2) := by
    unfold t
    nlinarith only [sq_nonneg (‖U i‖-s (prev i)),sq_nonneg (‖U i‖-s i),
      sq_nonneg (‖U i‖-s (next i)),sq_nonneg (s (prev i)-s i),
      sq_nonneg (s (prev i)-s (next i)),sq_nonneg (s i-s (next i))]
  have hP : (∑ i, s i^2)=P := Finset.sum_congr rfl fun i _ ↦ ginibreFrameCoordinateSize_sq _
  have hSumA : (∑ i, ‖U i‖^2)≤p*A := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hY i
  have hTotal : (∑ i,(t i)^2)≤K*(P+A) := by
    refine (Finset.sum_le_sum fun i _ ↦ hPoint i).trans ?_
    rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
      Equiv.sum_comp prev (fun i ↦ s i^2),Equiv.sum_comp next (fun i ↦ s i^2),hP]
    unfold K
    have hP₀ : 0≤P := ginibreFrameFieldEnergy_nonneg y
    have hA₀ : 0≤A := Finset.sum_nonneg fun i _ ↦ ginibreAngularStepEnergy_nonneg _
    nlinarith only [hSumA,mul_nonneg hp hP₀,hA₀]
  have hClosed : ginibreOrderedFinProduct (ginibreFrameTriangularUnit ∘ y)=1 :=
    ginibreFrameCloseCoordinates_product_eq_one (ginibreFrameQuadraticReadout x)
  refine (H l hL y U hClosed t ht ?_ ?_ ?_ ?_).trans ?_
  · intro i
    unfold t
    linarith only [hs (prev i),hs i,hs (next i)]
  · intro i
    change s (prev i)≤t i
    unfold t
    linarith only [norm_nonneg (U i),hs i,hs (next i)]
  · intro i
    change s i≤t i
    unfold t
    linarith only [norm_nonneg (U i),hs (prev i),hs (next i)]
  · intro i
    change s (next i)≤t i
    unfold t
    linarith only [norm_nonneg (U i),hs (prev i),hs i]
  rw [mul_assoc]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hTotal hC)

end NHBandPoisson
