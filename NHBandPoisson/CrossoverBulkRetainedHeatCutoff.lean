module

public import NHBandPoisson.CrossoverBulkCompactChartData
public import NHBandPoisson.CrossoverBulkPhysicalRetainedSteps
public import NHBandPoisson.GinibrePhysicalAngularCutoff

/-! The vanishing retained radius forces the original heat increments
into any fixed smaller angular chart. -/

@[expose] public noncomputable section

open Filter Matrix Set
open scoped Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "G" => ComplexUnitary F
local notation "M" => Matrix F F ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "V[" l "]" => (J[l]×(F×F)→ℝ)

open scoped Matrix.Norms.L2Operator in
theorem ginibreMatrixOperatorNorm_le_rank_mul_l2Operator {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ginibreMatrixOperatorNorm A≤(d:ℝ)*‖A‖ := by
  have h₀ : 0≤‖A‖ := norm_nonneg _
  refine (ginibreMatrixOperatorNorm_le A).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact (Matrix.norm_le_iff h₀).mpr (fun i j ↦ norm_entry_le_ginibreL2OperatorNorm A i j)

open scoped Matrix.Norms.Operator

set_option maxHeartbeats 6500000 in
theorem eventually_crossoverBulkRetained_heatSteps_lt
    (l : ℕ→ℕ) {qMax ε e : ℝ} (hq₀ : 0≤qMax) (hq₁ : qMax<1) (he : 0<e)
    (q : ℕ→ℝ) (hq : ∀ n,q n∈Icc (0:ℝ) qMax)
    (ζ : G→M) (Z : ∀ n,(J[l n]→G)→V[l n]) (hChart : CrossoverBulkCompactChartData (k+1) l q ε ζ Z)
    (b : ℕ→ℝ) (hb : Tendsto b atTop (𝓝 0)) :
    ∀ᶠ n in atTop,∀ (u₀ : G) (z : (J[l n]→M)×((J[l n]→G)×(Fin (l n)→X))),
      z∈crossoverBulkRetainedNormalizedChart (fun _ ↦ u₀) (Z n) (b n) →
      (∀ i,ginibreAngularStepEnergy (z.2.1 i)<ε) →
        ∀ i,ginibreAngularStepEnergy (z.2.1 i)<e := by
  obtain ⟨e₀,hε,hHerm,hExp,_,_⟩ := hChart.reference_log
  obtain ⟨R,hR,hSteps⟩ := exists_ginibreProductExponential_cyclicTransfer_stepEnergy_lt
    (k+1) (Nat.succ_pos _) he
  obtain ⟨B,hB,hWeight⟩ := exists_ginibreAngularIncrementWeight_abs_bound hq₀ hq₁
  obtain ⟨K,δ,hK,hδ,hLin⟩ :=
    exists_norm_ginibreCyclicIncrementTransfer_sub_linear_le (k:=k+1) (Nat.succ_pos _) hq₀ hq₁
  obtain ⟨a,ha,_hExp,hLocalHerm,_⟩ := exists_ginibreHermitianLogProduct_chart (k:=k+1)
  let N := ((k+1:ℕ):ℝ)
  let C := 2*(B+K)
  have hN : 0<N := by unfold N; positivity
  have hC : 0<C := by unfold C; linarith only [hB,hK]
  let t := min δ (min 1 (min (a/(2*B)) (R/C)))
  have hB₀ : 0<B := zero_lt_one.trans_le hB
  have ht : 0<t := lt_min hδ (lt_min zero_lt_one (lt_min (by positivity) (by positivity)))
  filter_upwards [(hb.const_mul N).eventually_le_const (show N*0<t by rw [mul_zero]; exact ht)]
    with n hn u₀ z hz hIn
  let u := z.2.1
  let X₀ := Z n u
  let Ξ := ginibreCyclicCoordinateMatrix X₀
  let p := (finRotate (l n+1)).symm
  let β := ginibreAngularIncrementWeight (q n)
  let T := ginibreCyclicCoordinateTransfer p β (1-β) X₀
  let Ψ := ginibreCyclicIncrementTransfer p β (1-β) Ξ
  have hΞ' (i : J[l n]) : ginibreMatrixOperatorNorm (Ξ i)≤t := by
    have h := crossoverBulkPhysicalChartSize_bounds (ginibreFrameCloseCoordinates z.2.2) z.1
      (crossoverCenterPhysicalAngularLog u₀ X₀) i
    have hLocal := (norm_crossoverCenterPhysicalAngularLog_eq u₀ X₀ i) ▸ (h.2.2.1.1.trans (hz.2 i))
    exact (ginibreMatrixOperatorNorm_le_rank_mul_l2Operator (Ξ i)).trans
      ((mul_le_mul_of_nonneg_left hLocal hN.le).trans hn)
  have hN₁ (s : ℝ) (hs : |s|≤B) (i : J[l n]) :
      ginibreMatrixOperatorNorm (s • Ξ i)≤B*t := by
    change ‖s • Ξ i‖≤B*t
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hs (hΞ' i) (norm_nonneg _) hB₀.le
  have hBa : B*t<a := by
    have h := mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _) ) :
        t≤a/(2*B)) hB₀.le
    have heq : B*(a/(2*B))=a/2 := by field_simp
    rw [heq] at h
    exact h.trans_lt (half_lt_self ha)
  obtain ⟨hβ,hβ₁⟩ := hWeight _ (hq n)
  have hΨH (i : J[l n]) : (Ψ i).IsHermitian := hLocalHerm _ _
    ((isHermitian_ginibreCyclicCoordinateMatrix X₀ _).smul (IsSelfAdjoint.all _))
    ((isHermitian_ginibreCyclicCoordinateMatrix X₀ i).smul (IsSelfAdjoint.all _))
    ((hN₁ β hβ _).trans_lt hBa) ((hN₁ (1-β) hβ₁ _).trans_lt hBa)
  have hΨ (i : J[l n]) : ginibreMatrixOperatorNorm (Ψ i)≤C*t := by
    let V₀ := β • Ξ (p i)+(1-β) • Ξ i
    have htδ : t≤δ := min_le_left _ _
    have ht₁ : t≤1 := (min_le_right _ _).trans (min_le_left _ _)
    have hErr := hLin (q n) (hq n) (Ξ (p i)) (Ξ i) ((hΞ' _).trans htδ) ((hΞ' _).trans htδ)
    have hSquare (s : J[l n]) : ginibreMatrixOperatorNorm (Ξ s)^2≤t := by
      refine (pow_le_pow_left₀ (by exact NNReal.coe_nonneg _) (hΞ' s) 2).trans ?_
      rw [sq]
      exact mul_le_of_le_one_right ht.le ht₁
    have hV : ginibreMatrixOperatorNorm V₀≤B*t+B*t := by
      change ‖β • Ξ (p i)+(1-β) • Ξ i‖≤_
      exact (norm_add_le _ _).trans (add_le_add (hN₁ β hβ _) (hN₁ (1-β) hβ₁ _))
    calc
      _ = ginibreMatrixOperatorNorm (Ψ i-V₀+V₀) := by rw [sub_add_cancel]
      _ ≤ ginibreMatrixOperatorNorm (Ψ i-V₀)+ginibreMatrixOperatorNorm V₀ :=
        norm_add_le _ _
      _ ≤ K*(t+t)+(B*t+B*t) :=
        add_le_add (hErr.trans (mul_le_mul_of_nonneg_left (add_le_add (hSquare _) (hSquare _)) hK.le)) hV
      _ = C*t := by unfold C; ring
  have hEncode : ginibreCyclicCoordinateEncode Ξ=X₀ := by
    funext i
    exact congrFun (ginibreHermitianCoordinateReadout_leftInverse (k+1)
      (ginibreAngularCoordinateSlice (k+1) i.1 X₀)) i.2
  have hT : T=ginibreCyclicCoordinateEncode Ψ := by
    unfold T
    rw [← hEncode,ginibreCyclicCoordinateTransfer_encode _ _ _ _ (isHermitian_ginibreCyclicCoordinateMatrix X₀)]
  have hTr : T=ginibreCyclicCoordinateEncode (ζ ∘ u) := hChart.coordinate_transfer n u
  have hTU : ginibreProductExponential T=u := by
    rw [hTr]
    exact ginibreProductExponential_encode_of_exp (ζ ∘ u) (fun _ ↦ hHerm _)
      u (fun i ↦ (hExp (u i) ((hIn i).trans_le hε)).symm)
  have hR₀ : T∈ginibreCyclicTransferDomain R := by
    intro i
    rw [hT,ginibreCyclicCoordinateMatrix_encode _ hΨH]
    have hCt : C*t≤R := by
      rw [mul_comm]
      exact (le_div_iff₀ hC).mp ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)) : t≤R/C)
    exact (hΨ i).trans hCt
  intro i
  change ginibreAngularStepEnergy (u i)<e
  rw [← hTU]
  exact hSteps le_rfl T hR₀ i

end NHBandPoisson
