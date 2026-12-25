module

public import NHBandPoisson.CrossoverBulkAngularDecodedFourthEnergy
public import NHBandPoisson.CrossoverBulkAngularDecodedMean

/-! The fourth energy of the physical left logs vanishes on the same
decoded chart as the angular trace. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped BigOperators Topology ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "G" => ComplexUnitary (Fin (k+1))
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "V[" l "]" => (J[l]×(Fin (k+1)×Fin (k+1))→ℝ)

theorem eventually_integrable_and_tendsto_integral_crossoverBulkDecodedAngularFourthEnergy
    {T b C : ℝ} (hT : 0<T) (hb : 0≤b) (hb' : b<1) (hC : 0≤C)
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T))
    (ζ : G→M) {D : ℝ} (hD : 0≤D)
    (hMom : open scoped Matrix.Norms.Operator in
      ∀ v : ℝ,0<v → v≤1 →
        let η := (complexUnitaryHaar (Fin (k+1))).withDensity (ginibreSpectralHeatKernel (k+1) v)
        MemLp ζ 4 η ∧ eLpNorm ζ 4 η≤ENNReal.ofReal (D*Real.sqrt v))
    (Z : ∀ n,(J[l n]→G)→V[l n]) (hZ : ∀ n,Measurable (Z n))
    (anchor : ∀ n,(J[l n]→G)→G)
    (hMem : ∀ n x i,ginibreMatrixOperatorNorm (ginibreCyclicCoordinateMatrix (Z n x) i)≤
      C*ginibreGeometricMemory (finRotate (l n+1)).symm b (fun j ↦ ginibreMatrixOperatorNorm (ζ (x j))) i) :
    let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
    let E n (x : J[l n]→G) := ∑ i,‖crossoverCenterPhysicalAngularLog (anchor n x) (Z n x) i‖^4
    (∀ᶠ n in atTop,Integrable (E n) (ν n)) ∧
      Tendsto (fun n ↦ ∫ x,E n x ∂ν n) atTop (𝓝 0) := by
  intro ν E
  let X n (x : J[l n]→G) := ginibreCyclicCoordinateMatrix (Z n x)
  have hX n : Measurable (X n) := measurable_crossoverCenterAngularChartMatrix (hZ n)
  obtain ⟨B,_,hEnergy⟩ := exists_eventually_integral_crossoverBulkAngularDecodedFourthEnergy_le
    hT hb hb' hC l hl t ht ht₀ hTime ζ hD hMom X hX (.of_forall hMem)
  have hE n (x : J[l n]→G) : E n x=∑ i,‖X n x i‖^4 := by
    simp only [E,X,norm_crossoverCenterPhysicalAngularLog_eq]
  have hB : ∀ᶠ n in atTop,Integrable (E n) (ν n) ∧
      (∫ x,E n x ∂ν n)≤B*((l n+1:ℝ)*t n)*t n := by
    filter_upwards [hEnergy] with n hn
    change Integrable (fun x ↦ ∑ i,‖X n x i‖^4) (ν n) ∧
      (∫ x,∑ i,‖X n x i‖^4 ∂ν n)≤B*(l n+1:ℝ)*(t n)^2 at hn
    change Integrable (E n) (ν n) ∧ (∫ x,E n x ∂ν n)≤_
    rw [show E n=(fun x ↦ ∑ i,‖X n x i‖^4) from funext (hE n)]
    exact ⟨hn.1,hn.2.trans_eq (by ring)⟩
  refine ⟨hB.mono fun _ h ↦ h.1,?_⟩
  have hRate : Tendsto (fun n ↦ B*((l n+1:ℝ)*t n)*t n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hTime.const_mul B).mul ht₀
  exact squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦
    pow_nonneg (norm_nonneg _) _) (hB.mono fun _ h ↦ h.2) hRate

end NHBandPoisson
