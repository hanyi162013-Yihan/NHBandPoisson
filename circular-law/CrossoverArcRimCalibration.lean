module

public import CrossoverArcMarkedSeparationCalibration
public import NHBandPoisson.CrossoverArcPalmNearRim

/-! The mixed cofactor bound near the rims is uniform over bounded
microscopic profiles and allows the moving lattice marks. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

local notation "A" => AddCircle (1:ℝ)

theorem exists_eventually_crossoverArcCenterMarkedBorderProduct_rim_le :
    ∃ c C : ℝ, 0<c ∧ 0≤C ∧
      ∀ {τ : ℝ} (hτ : 0<τ) (hT : 2≤3*τ/2) (l k : ℕ→ℕ)
        (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
        (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
        (g b : ℝ→ℂ) (hg : Measurable g) (hb : Measurable b)
        (hg₁ : ∀ t,‖g t‖≤1) (hb₁ : ∀ t,‖b t‖≤1)
        (hgc : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt g t)
        (hbc : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt b t)
        (gₙ bₙ : ℕ→ℝ→ℂ) (hgₙ : ∀ n t,‖gₙ n t‖≤1) (hbₙ : ∀ n t,‖bₙ n t‖≤1)
        (hDg : Tendsto (fun n ↦ crossoverArcMarkedMeshDiscrepancy (l n) (gₙ n) g) atTop (𝓝 0))
        (hDb : Tendsto (fun n ↦ crossoverArcMarkedMeshDiscrepancy (l n) (bₙ n) b) atTop (𝓝 0))
        {r : ℝ}, 0<r → r≤1/2 → ∀ (p q : A),
        (∀ x∉closedBall p (2*r) ∪ closedBall q (2*r),b (crossoverRankOneMarkTime x)=0) →
        ∀ {B δ : ℝ}, 0≤B → 0<δ → ∀ᶠ n in atTop,∀ a : Fin (l n+1)→ℂ,(∀ i,‖a i‖≤B) →
          crossoverArcCenterMarkedBorderProduct (k n) (bₙ n) (gₙ n) a≤
            ENNReal.ofReal (Real.pi⁻¹*(16*r+C*Real.exp (-c*(3*τ/2)*r))+δ) := by
  obtain ⟨c,C,hc,hC,hRim⟩ := exists_crossoverArcPalmLocationMoment_product_rim_le
  refine ⟨c,C,hc,hC,?_⟩
  intro τ hτ hT l k hl hk hLen hRatio g b hg hb hg₁ hb₁ hgc hbc gₙ bₙ hgₙ hbₙ hDg hDb
    r hr hr₁ p q hSupp B δ hB hδ
  let T : ℝ≥0 := ⟨3*τ/2,by positivity⟩
  obtain ⟨f,hf,hf₁,hBound⟩ := hRim (T:=T) hT hr hr₁ p q
    (fun x ↦ hg₁ (crossoverRankOneMarkTime x)) (fun x ↦ hb₁ (crossoverRankOneMarkTime x)) hSupp
  apply eventually_crossoverArcCenterMarkedBorderProduct_le_location_of_discrepancy hτ l k hl hk hLen hRatio
    b g hb hg hb₁ hg₁ hbc hgc bₙ gₙ hbₙ hgₙ hDb hDg f hf hf₁ hB
  let Υ (g : ℝ→ℂ) (f : C(unitInterval,ℝ)) :=
    crossoverArcPalmLocationMoment T (fun x : A ↦ g (crossoverRankOneMarkTime x)) f
  change ENNReal.ofReal Real.pi⁻¹*((Υ b f)^(1/2:ℝ)*(Υ g f)^(1/2:ℝ)+
    (Υ b (1-f))^(1/2:ℝ)*(Υ g (1-f))^(1/2:ℝ)) < _
  rw [mul_comm ((Υ b f)^(1/2:ℝ)),mul_comm ((Υ b (1-f))^(1/2:ℝ))]
  refine (mul_le_mul' le_rfl hBound).trans_lt ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_of_pos_right _ hδ)

end NHBandPoisson
