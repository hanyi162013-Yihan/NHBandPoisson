module

public import NHBandPoisson.CrossoverCenterCompactChartAgreement

/-! The nonlinear compact decoder used by the bulk determinant agrees
with any sufficiently small regular decoder on a fixed step cutoff. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "," l "]" => (J[l]×(Fin k×Fin k)→ℝ)

structure CrossoverBulkCompactChartData (k : ℕ) (l : ℕ→ℕ) (q : ℕ→ℝ) (ε : ℝ)
    (ζ : G[k]→M[k]) (Z : ∀ n,(J[l n]→G[k])→V[k,l n]) : Prop where
  log_near : ∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val
  coordinate_transfer : ∀ n (u : J[l n]→G[k]), let p := (finRotate (l n+1)).symm
    let b := ginibreAngularIncrementWeight (q n)
    ginibreCyclicCoordinateTransfer p b (1-b) (Z n u)=ginibreCyclicCoordinateEncode (ζ ∘ u)
  memory_bound : ∃ m C : ℝ,0≤m ∧ m<1 ∧ 0<C ∧ ∀ n (u : J[l n]→G[k]) i,
    ‖ginibreCyclicCoordinateMatrix (Z n u) i‖≤C*ginibreGeometricMemory (finRotate (l n+1)).symm m
      (fun j ↦ ‖ζ (u j)‖) i

  reference_log : ∃ e : ℝ, ε≤e ∧ (∀ u,(ζ u).IsHermitian) ∧
    (∀ u,ginibreAngularStepEnergy u<e → ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
    (∀ u,e≤ginibreAngularStepEnergy u → ζ u=0) ∧
    (∀ u,ginibreMatrixOperatorNorm (ζ u)≤Real.pi/((k:ℝ)+1))

set_option maxHeartbeats 3000000 in
theorem CrossoverBulkCompactChartData.exists_eq_on_small_steps_of_regular
    {k : ℕ} {qMax ε : ℝ} (hk : 0<k) (hMax : 0≤qMax) (hMax₁ : qMax<1)
    (l : ℕ→ℕ) (q : ℕ→ℝ) (hq : ∀ n,q n∈Icc (0:ℝ) qMax)
    (ζ : G[k]→M[k]) (Z : ∀ n,(J[l n]→G[k])→V[k,l n])
    (hChart : CrossoverBulkCompactChartData k l q ε ζ Z) (hε : 0<ε) :
    ∃ R>0,∀ (ζ' : G[k]→M[k]) (Z' : ∀ n,(J[l n]→G[k])→V[k,l n]) {ε' : ℝ},0<ε' →
      (∀ u,ginibreAngularStepEnergy u<ε' → ζ' u=ginibreHermitianLogNear u.val) →
      (∀ n (u : J[l n]→G[k]), let p := (finRotate (l n+1)).symm
        let b := ginibreAngularIncrementWeight (q n)
        ginibreCyclicCoordinateTransfer p b (1-b) (Z' n u)=ginibreCyclicCoordinateEncode (ζ' ∘ u)) →
      (∀ n u i,‖ginibreCyclicCoordinateMatrix (Z' n u) i‖≤R) →
      ∃ e>0,e≤ε ∧ e≤ε' ∧ ∀ n (u : J[l n]→G[k]),
        (∀ i,ginibreAngularStepEnergy (u i)<e) → ζ ∘ u=ζ' ∘ u ∧ Z n u=Z' n u := by
  obtain ⟨R,hR,hInjective⟩ := exists_ginibreCyclicCoordinateTransfer_regular (k:=k) hk hMax hMax₁ zero_lt_one
  obtain ⟨m,C,hm,hm',hC,hMem⟩ := hChart.memory_bound
  obtain ⟨b,hb,hbε,hSmall⟩ := exists_crossoverCenterCompactChart_radius_on_small_steps k l ζ Z
    hε hR hm hm' hC hChart.log_near hMem
  refine ⟨R,hR,fun ζ' Z' ε' hε' hLog' hTr' hBound' ↦ ?_⟩
  refine ⟨min b ε',lt_min hb hε',(min_le_left _ _).trans hbε,min_le_right _ _,fun n u hu ↦ ?_⟩
  have hCut i : ginibreAngularStepEnergy (u i)<b := (hu i).trans_le (min_le_left _ _)
  have hLog : ζ ∘ u=ζ' ∘ u := funext fun i ↦
    (hChart.log_near (u i) ((hCut i).trans_le hbε)).trans
      (hLog' (u i) ((hu i).trans_le (min_le_right _ _))).symm
  exact ⟨hLog,(hInjective (l n) (q n) (hq n)).1 (hSmall n u hCut) (hBound' n u)
    ((hChart.coordinate_transfer n u).trans
      ((congrArg ginibreCyclicCoordinateEncode hLog).trans (hTr' n u).symm))⟩

end NHBandPoisson
