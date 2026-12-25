module

public import NHBandPoisson.CrossoverCenterWishartTiltedTube

/-! The independent radial determinant factor is a scalar mass times
the corresponding probability tilt, even with joint marks. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 3500000 in
theorem integral_crossoverCenterWishartFieldDetPower_eq_scaled_tilt
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (ν : Measure Ω) (Q : Measure X) [SFinite ν] [SFinite Q]
    (k l W : ℕ) :
    let R := Fin (l+1) → Matrix (Fin (k+1)) (Fin (k+1)) ℂ
    let ρ := Measure.pi (fun _ : Fin (l+1) ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))
    let d := crossoverCenterWishartFieldDetPower (J:=Fin (l+1)) (k:=k+1) (k+1)
    let a := ∫⁻ u,d u ∂ρ
    0 < a → a < ⊤ → ∀ f : (Ω × R) × X → ℂ,
      (∫ z,(d z.1.2).toReal • f z ∂(ν.prod ρ).prod Q) =
        a.toReal • (∫ z,f z ∂(ν.prod (crossoverCenterWishartRadialTilt k l W)).prod Q) := by
  intro R ρ d a ha ha' f
  let ρ' := crossoverCenterWishartRadialTilt k l W
  let σ := (ν.prod ρ').prod Q
  let μ := (ν.prod ρ).prod Q
  let h (z : (Ω × R) × X) := d z.1.2
  let : IsProbabilityMeasure (ginibreScaledWishartLaw (W:ℝ) W (k+1)) :=
    isProbabilityMeasure_ginibreScaledWishartLaw_self (k+1) W
  let : IsProbabilityMeasure ρ := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  let : IsProbabilityMeasure ρ' := isProbabilityMeasure_crossoverCenterWishartRadialTilt k l W
  have hd : Measurable d := measurable_crossoverCenterWishartFieldDetPower _
  have hh : Measurable h := hd.comp (measurable_snd.comp measurable_fst)
  have hFin (z : (Ω × R) × X) : h z < ⊤ := by
    refine (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top).lt_top
  have hρ : a • ρ' = ρ.withDensity d := by
    change a • (if 0 < a ∧ a < ⊤ then a⁻¹ • ρ.withDensity d else ρ) = _
    rw [ite_eq_left ⟨ha,ha'⟩,smul_smul,ENNReal.mul_inv_cancel ha.ne' ha'.ne,one_smul]
  have hMeasure : a • σ = μ.withDensity h := by
    unfold σ μ h
    rw [← Measure.prod_smul_left,← Measure.prod_smul_right,hρ,prod_withDensity_right hd]
    exact prod_withDensity_left (hd.comp (measurable_snd : Measurable (Prod.snd : Ω × R → R)))
  change (∫ z,(h z).toReal • f z ∂μ) = _
  rw [← integral_withDensity_eq_integral_toReal_smul hh (.of_forall hFin),← hMeasure,integral_smul_measure]

end NHBandPoisson
