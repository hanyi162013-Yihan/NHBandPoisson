module

public import NHBandPoisson.CrossoverBulkNormalizedReference

/-! Every point in the shrinking retained chart satisfies the scalar
determinant envelope, uniformly in the initial unitary. -/

@[expose] public noncomputable section

open Filter Matrix Set
open scoped Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "G" => ComplexUnitary F
local notation "M" => Matrix F F ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "V[" l "]" => J[l]×(F×F)→ℝ

set_option maxHeartbeats 5300000 in
theorem exists_crossoverBulkRetainedScalar_eventually_envelope
    {δ : ℝ} (hδ : 0<δ) (l : ℕ→ℕ) (hL : ∀ᶠ n in atTop,3≤l n+1)
    (a : ℕ→ℂ) (ha : ∀ n,δ≤1-‖a n‖^2)
    {Ω : ℕ→Type*} (Z : ∀ n,Ω n→V[l n]) (b : ℕ→ℝ)
    (hb₀ : ∀ n,0≤b n) (hb : Tendsto b atTop (𝓝 0)) :
    ∃ H≥0,∀ᶠ n in atTop, b n≤1 ∧
      ∀ (u : G) (z : (J[l n]→M)×(Ω n×(Fin (l n)→X))),
      z∈crossoverBulkRetainedNormalizedChart (fun _ ↦ u) (Z n) (b n) →
      let x := ginibreFrameCloseCoordinates z.2.2
      let y := crossoverCenterPhysicalAngularLog u (Z n z.2.1)
      ‖crossoverBulkNormalizedScalarFactor (a n) x u (Z n z.2.1) z.1‖≤
        Real.exp (H*∑ i,(crossoverBulkPhysicalChartSize (k:=k) x z.1 y i)^2) := by
  obtain ⟨_,H,ε,_,hH,hε,hLog⟩ := exists_crossoverBulkNormalizedScalarFactor_log_control (k:=k) hδ
  refine ⟨H,hH,?_⟩
  filter_upwards [hb.eventually_le_const (lt_min hε zero_lt_one),hL] with n hs hn
  refine ⟨hs.trans (min_le_right _ _),?_⟩
  intro u z hz x y
  let r := crossoverBulkPhysicalChartSize (k:=k) x z.1 y
  have hR i := crossoverBulkPhysicalChartSize_bounds (k:=k) x z.1 y i
  have hX : ginibreOrderedFinProduct (ginibreFrameTriangularUnit (k:=k+1) ∘ x)=1 :=
    ginibreFrameCloseCoordinates_product_eq_one (k:=k+1) z.2.2
  exact (hLog (l n) hn (a n) (ha n) x u (Z n z.2.1) z.1 r (hb₀ n)
    (hs.trans (min_le_left _ _)) (fun i ↦ ⟨(hR i).1,hz.2 i⟩) hz.1 hX
    (fun i ↦ (hR i).2.1) (fun i ↦ (hR i).2.2.1) (fun i ↦ (hR i).2.2.2.1)
    (fun i ↦ (hR i).2.2.2.2.1) (fun i ↦ (hR i).2.2.2.2.2)).choose_spec.2.2

end NHBandPoisson
