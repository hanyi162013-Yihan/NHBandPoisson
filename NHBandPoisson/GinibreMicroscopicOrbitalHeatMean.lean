module

public import NHBandPoisson.GinibreMicroscopicSourceOrbitalAverage
public import NHBandPoisson.GinibreHeatChartOriginalPrefixes

/-! The bounded orbital source freezes at the first Haar height in
mean square under the retained heat-reference law. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "G[" j "]" => ComplexUnitary (Fin j)
local notation "M[" j "]" => Matrix (Fin j) (Fin j) ℂ

set_option maxHeartbeats 1800000 in
theorem lintegral_sq_ginibreOrbitalHeightAverage_sub_le {k l : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (S : Set Ω)
    (γ : Ω → Fin (l+1) → G[k]) (hγ : Measurable γ) {C t : ℝ}
    (hC : 0≤C) (ht : 0≤t)
    (hPref : ∀ m : ℕ, 0<m → ∀ hm : m≤l,
      (∫⁻ x in S, ENNReal.ofReal (ginibreAngularStepEnergy
        (ginibreOrderedFinProduct (γ x ∘ Fin.castLE (show m≤l+1 by omega)))) ∂ν)≤ENNReal.ofReal (C*t))
    (D : M[k]) (u : G[k]) :
    (∫⁻ x in S, ENNReal.ofReal (‖ginibreOrbitalHeightAverage D u (γ x)-ginibreOrbitalTrace D u‖^2) ∂ν)≤
      ENNReal.ofReal ((2*(k:ℝ)^4*‖D‖^2)^2*C*t) := by
  let A := 2*(k:ℝ)^4*‖D‖^2
  let L := (l+1:ℝ)
  let E (i : Fin (l+1)) (x : Ω) :=
    ginibreAngularStepEnergy (ginibreOrderedFinProduct (γ x ∘ Fin.castLE i.isLt.le))
  let f (i : Fin (l+1)) (x : Ω) := ENNReal.ofReal (E i x)
  let K := A^2*L⁻¹
  have hL : 0<L := by unfold L; positivity
  have hK : 0≤K := by unfold K; positivity
  have hf (i : Fin (l+1)) : Measurable (f i) :=
    ENNReal.measurable_ofReal.comp (measurable_ginibreAngularStepEnergy.comp
      ((measurable_ginibreOrderedFinProduct i.val).comp (measurable_pi_iff.mpr
        (fun j ↦ (measurable_pi_apply (Fin.castLE i.isLt.le j)).comp hγ))))
  have hOne (i : Fin (l+1)) : (∫⁻ x in S, f i x ∂ν)≤ENNReal.ofReal (C*t) := by
    by_cases hi : i.val=0
    · have hi' : i=0 := Fin.ext hi
      subst i
      have hf₀ (x : Ω) : f 0 x=0 := by
        unfold f E
        change ENNReal.ofReal (ginibreAngularStepEnergy
          (ginibreOrderedFinProduct (γ x ∘ (Fin.castLE (Nat.zero_le (l+1)) : Fin 0 → Fin (l+1)))))=0
        rw [ginibreOrderedFinProduct_zero]
        simp [ginibreAngularStepEnergy,ginibreHilbertSchmidtSq_eq_sum]
      simp_rw [hf₀,lintegral_zero]
      exact zero_le
    · exact hPref i.val (Nat.pos_of_ne_zero hi) (Nat.le_of_lt_succ i.isLt)
  have hPt (x : Ω) :
      ENNReal.ofReal (‖ginibreOrbitalHeightAverage D u (γ x)-ginibreOrbitalTrace D u‖^2)≤
        ENNReal.ofReal K*∑ i, f i x := by
    have h := sq_norm_ginibreOrbitalHeightAverage_sub_le D u (γ x)
    change _≤K*∑ i, E i x at h
    apply (ENNReal.ofReal_le_ofReal h).trans_eq
    rw [ENNReal.ofReal_mul hK,ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ginibreAngularStepEnergy_nonneg _)]
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum Finset.univ (fun i _ ↦ hf i)]
  calc
    _ ≤ ENNReal.ofReal K*∑ _ : Fin (l+1), ENNReal.ofReal (C*t) :=
      mul_le_mul' le_rfl (Finset.sum_le_sum (fun i _ ↦ hOne i))
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg hC ht),← ENNReal.ofReal_mul hK,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      congr 1
      change A^2*L⁻¹*(L*(C*t))=A^2*C*t
      rw [mul_assoc (A^2),← mul_assoc L⁻¹,inv_mul_cancel₀ hL.ne',one_mul,mul_assoc]

end NHBandPoisson
