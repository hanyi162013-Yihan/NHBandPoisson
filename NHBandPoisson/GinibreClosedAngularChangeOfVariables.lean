module

public import NHBandPoisson.GinibreCyclicChartClosure
public import NHBandPoisson.GinibreCyclicHaarChangeOfVariables
public import NHBandPoisson.GinibreCentralApproximateIdentity

/-! The product-Haar angular change of variables descends to the
product-closed fiber for continuous tests supported inside the chart. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Matrix.Norms.Operator Topology

namespace NHBandPoisson

local notation "G[" j "]" => ComplexUnitary (Fin j)
local notation "H[" j "]" => complexUnitaryHaar (Fin j)

set_option maxHeartbeats 1800000 in
theorem exists_ginibreClosedAngularChangeOfVariables (k : ℕ) (hk : 0<k)
    {qMax : ℝ} (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1) :
    ∃ δ : ℝ, 0<δ ∧ ∀ l : ℕ, ∀ q ∈ Icc (0:ℝ) qMax,
      let prev := (finRotate (l+1)).symm
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      let T := ginibreCyclicCoordinateTransfer (k:=k) prev β₀ β₁
      let J := ginibreCyclicHaarJacobian (k:=k) prev β₀ β₁
      let E := @ginibreProductExponential k (Fin (l+1)) _
      let S := ginibreCyclicTransferDomain (k:=k) (J:=Fin (l+1)) δ
      ∀ (s : Set (Fin (l+1) × (Fin k × Fin k) → ℝ)), MeasurableSet s → s⊆S →
      ∀ F G : (Fin (l+1) → G[k]) → ℝ≥0∞, Continuous F → Continuous G →
      (∃ C : ℝ≥0∞, C≠⊤ ∧ ∀ x, F x≤C ∧ G x≤C) →
      F.support⊆E '' s → G.support⊆E '' (T '' s) →
      (∀ x∈s, F (E x)=ENNReal.ofReal (J x)*G (E (T x))) →
      (∫⁻ x : Fin l → G[k], F (ginibreClosedIncrements x) ∂Measure.pi (fun _ : Fin l ↦ H[k])) =
      ∫⁻ x : Fin l → G[k], G (ginibreClosedIncrements x) ∂Measure.pi (fun _ : Fin l ↦ H[k]) := by
  obtain ⟨_,D,r,_,hD,hr,hCov⟩ := exists_ginibreCyclicHaarChangeOfVariables_both hk hqMax₀ hqMax₁
  obtain ⟨d,hd,hClosure⟩ := exists_ginibreCyclicCoordinateTransfer_central_closure k hqMax₀ hqMax₁
  refine ⟨min D d,lt_min hD hd,?_⟩
  intro l q hq prev β₀ β₁ T J E S s hs hSub F G hF hG hBound hSF hSG hRelation
  obtain ⟨C,hC,hDom⟩ := hBound
  let μ := Measure.pi (fun _ : Fin (l+1) ↦ H[k])
  let ρ := ginibreLocalProductExponentialDensity (k:=k) (J:=Fin (l+1)) r
  let K (j : ℕ) (v : Fin (l+1) → G[k]) := ginibreUnitaryCentralKernel j (ginibreOrderedFinProduct v)
  have hK (j : ℕ) : Measurable (K j) :=
    (measurable_ginibreUnitaryCentralKernel j).comp (measurable_ginibreOrderedFinProduct _)
  have hD' : s⊆ginibreCyclicTransferDomain (k:=k) D :=
    fun x hx i ↦ (hSub hx i).trans (min_le_left D d)
  have hd' : s⊆ginibreCyclicTransferDomain (k:=k) d :=
    fun x hx i ↦ (hSub hx i).trans (min_le_right D d)
  have hEq (j : ℕ) : (∫⁻ u, F u*K j u ∂μ)=∫⁻ u, G u*K j u ∂μ := by
    have hF' : (fun u ↦ F u*K j u).support⊆E '' s := by
      intro x hx
      by_contra h
      have h0 := Function.support_subset_iff'.mp hSF x h
      exact hx (by dsimp only; rw [h0,zero_mul])
    have hG' : (fun u ↦ G u*K j u).support⊆E '' (T '' s) := by
      intro x hx
      by_contra h
      have h0 := Function.support_subset_iff'.mp hSG x h
      exact hx (by dsimp only; rw [h0,zero_mul])
    calc
      _ = ∫⁻ u in E '' s, F u*K j u ∂μ := (setLIntegral_eq_of_support_subset hF').symm
      _ = ∫⁻ x in s, F (E x)*K j (E x) ∂volume.withDensity ρ :=
        (hCov l q hq).2.1 s hs hD' _ (hF.measurable.mul (hK j))
      _ = ∫⁻ x in s, ENNReal.ofReal (J x)*(G (E (T x))*K j (E (T x))) ∂volume.withDensity ρ := by
        apply setLIntegral_congr_fun hs
        intro x hx
        have he : K j (E (T x))=K j (E x) :=
          hClosure l q hq x (hd' hx) (ginibreUnitaryCentralKernel j) (ginibreUnitaryCentralKernel_conj j)
        dsimp only
        rw [hRelation x hx,he,mul_assoc]
      _ = ∫⁻ u in E '' (T '' s), G u*K j u ∂μ :=
        ((hCov l q hq).2.2 s hs hD' _ (hG.measurable.mul (hK j))).symm
      _ = _ := setLIntegral_eq_of_support_subset hG'
  have hLimF := tendsto_lintegral_ginibreUnitaryClosedConstraint l F hF hC (fun x ↦ (hDom x).1)
  have hLimG := tendsto_lintegral_ginibreUnitaryClosedConstraint l G hG hC (fun x ↦ (hDom x).2)
  exact tendsto_nhds_unique (hLimF.congr' (Eventually.of_forall hEq)) hLimG

end NHBandPoisson
