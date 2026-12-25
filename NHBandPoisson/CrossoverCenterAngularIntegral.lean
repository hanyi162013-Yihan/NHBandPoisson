module

public import NHBandPoisson.CrossoverCenterAngularCompactLikelihood
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The compact chart likelihood is the real density in the
center marked integral, including its regularity cutoff. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "," l "]" => (Fin (l+1)×(Fin k×Fin k)→ℝ)

theorem integral_crossoverCenterAngularCompactLikelihood_prod
    {k l : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure (Fin (l+1)→G[k])) (Q : Measure Ω) [SFinite ν] [SFinite Q]
    (b W : ℝ) (hW : 0<W) (ζ : G[k]→M[k]) (Z : (Fin (l+1)→G[k])→V[k,l])
    (p : (Fin (l+1)→G[k])→ℂ)
    (F : (Fin (l+1)→G[k])×Ω→ℂ) :
    let t := 3/(2*W)
    let A : Set (Fin (l+1)→G[k]) := {u | ∀ i, ginibreAngularStepEnergy (u i)<b}
    let H u := crossoverCompactChartLogAmplitude t W 0 (Z u) (ζ ∘ u) u
    let w := A.indicator (Real.exp ∘ H)
    let μ := (ν.withDensity (fun u ↦ ENNReal.ofReal (crossoverCenterAngularCompactLikelihood b t ζ Z u))).prod Q
    Measurable w →
    (∫ z,p z.1*F z ∂μ)=
      ∫ z,A.indicator (fun u ↦ (Real.exp (H u):ℂ)*p u) z.1*F z
        ∂ν.prod Q := by
  intro t A H w μ hw
  have hW' : 3/(2*t)=W := by
    change (3:ℝ)/(2*(3/(2*W)))=W
    field_simp [hW.ne']
  have hWeight : crossoverCenterAngularCompactLikelihood b t ζ Z=w := by
    unfold crossoverCenterAngularCompactLikelihood
    rw [hW']
    rfl
  let ρ (z : (Fin (l+1)→G[k])×Ω) := ENNReal.ofReal (w z.1)
  have hρ : Measurable ρ := hw.ennreal_ofReal.comp measurable_fst
  have hρ₀ : ∀ᵐ z ∂ν.prod Q,ρ z<⊤ := .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hμ : μ=(ν.prod Q).withDensity ρ := by
    change (ν.withDensity (fun u ↦ ENNReal.ofReal (crossoverCenterAngularCompactLikelihood b t ζ Z u))).prod Q=_
    rw [hWeight,prod_withDensity_left hw.ennreal_ofReal]
  rw [hμ,integral_withDensity_eq_integral_toReal_smul hρ hρ₀]
  apply integral_congr_ae
  exact .of_forall fun z ↦ by
    by_cases hz : z.1∈A
    · have h : w z.1=Real.exp (H z.1) := Set.indicator_of_mem hz _
      simp only [ρ,h,Set.indicator_of_mem hz,ENNReal.toReal_ofReal (Real.exp_nonneg _),
        Complex.real_smul,mul_assoc]
    · have h : w z.1=0 := Set.indicator_of_notMem hz _
      simp only [ρ,h,Set.indicator_of_notMem hz,ENNReal.ofReal_zero,ENNReal.toReal_zero,
        zero_smul,zero_mul]

end NHBandPoisson
