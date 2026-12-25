module

public import NHBandPoisson.CrossoverCenterCompactChartAgreement
public import NHBandPoisson.CrossoverCenterAngularCompactLikelihood
public import NHBandPoisson.CrossoverSourceCompactChartClosure
public import NHBandPoisson.GinibreSpectralBridgeClosedSupport

/-! The weighted heat configurations decode to closed physical
increments on the common center chart. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "G" => ComplexUnitary (Fin k)
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" l "]" => (J[l]×(Fin k×Fin k)→ℝ)

theorem CrossoverCenterAngularChart.exists_ae_decoded_closed
    {l : ℕ→ℕ} {δ : ℝ} {ζ : G→M} {Z : ∀ n,(J[l n]→G)→V[l n]}
    (h : CrossoverCenterAngularChart k l δ ζ Z) (hδ : 0<δ)
    (hζ : Measurable ζ) (hZ : ∀ n,Measurable (Z n)) :
    ∃ e>0,e≤δ ∧ ∀ {b : ℝ}, b≤e → ∀ n (t : ℝ),
      let ν := (ginibreSpectralHeatBridge k t (l n)).withDensity
        (fun u ↦ ENNReal.ofReal (crossoverCenterAngularCompactLikelihood b t ζ (Z n) u))
      ∀ᵐ u ∂ν, ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (Z n u))=1 := by
  obtain ⟨R,hR,H⟩ := exists_crossoverSourceCompactChart_closure k (qMax:=0) le_rfl zero_lt_one
  obtain ⟨e,ζ₀,Z₀,he,heδ,_,_,hHerm,hLog,hAgree,hSize,hTr,_⟩ :=
    h.exists_small_extension hδ hζ hZ hR zero_lt_one
  refine ⟨e,he,heδ,?_⟩
  intro b hbe n t ν
  let A : Set (J[l n]→G) := {u | ∀ i,ginibreAngularStepEnergy (u i)<b}
  have hA : MeasurableSet A := by
    rw [show A=⋂ i : J[l n],{u : J[l n]→G | ginibreAngularStepEnergy (u i)<b} by ext; simp [A]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt
      (measurable_ginibreAngularStepEnergy.comp (measurable_pi_apply i)) measurable_const
  have hCut : ν Aᶜ=0 := by
    unfold ν
    rw [withDensity_apply _ hA.compl]
    refine setLIntegral_eq_zero hA.compl (fun u hu ↦ ?_)
    unfold crossoverCenterAngularCompactLikelihood
    rw [indicator_of_notMem (show u∉A from hu),ENNReal.ofReal_zero]
    rfl
  have hClosed : ∀ᵐ u ∂ν, ginibreOrderedFinProduct u=1 :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_ginibreSpectralHeatBridge_product_one k t (l n))
  filter_upwards [ae_iff.mpr hCut,hClosed] with u hu hU
  have heu (i : J[l n]) : ginibreAngularStepEnergy (u i)<e := (show u∈A from hu) i |>.trans_le hbe
  rw [← hAgree n u heu]
  exact H (l n) 0 ⟨le_rfl,le_rfl⟩ (Z₀ n u) (hSize n u) ζ₀ u (fun i ↦ (hHerm (u i)).1)
    (fun i ↦ (hLog (u i) (heu i)).2) (hTr n u) hU

end NHBandPoisson
