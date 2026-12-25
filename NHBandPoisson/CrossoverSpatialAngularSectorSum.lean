module

public import NHBandPoisson.CrossoverCompactAngularCutMass
public import NHBandPoisson.CrossoverSpatialIntactDefectEnvelope

/-! With the radial set fixed, the angular envelope costs one
constant per radial site and one exponentially small factor per
genuine angular failure. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "U[" k "]" => ComplexUnitary (Fin (k+1))
local notation "K[" k "]" => GinibreHermitianComponent (k+1)

def crossoverSpatialAngularSectorEnvelope {l k : ℕ} (R A : Finset J[l])
    (W : ℕ) (c q G : ℝ) (Y : J[l] → U[k]) : ℝ≥0∞ :=
  crossoverCompactAngularCutEnvelope (crossoverSpatialRemovedAngularSteps R A) W c q G
    (crossoverSpatialAngularFailureThreshold A q) (ginibreRingAngularIncrement Y)

theorem measurable_crossoverSpatialAngularSectorEnvelope {l k : ℕ} (R A : Finset J[l])
    (W : ℕ) (c q G : ℝ) :
    Measurable (crossoverSpatialAngularSectorEnvelope (k := k) R A W c q G) :=
  (measurable_crossoverCompactAngularCutEnvelope _ _ _ _ _ _).comp
    (measurable_ginibreCyclicHeightIncrements (l := l) (G := U[k]))

set_option maxHeartbeats 4200000 in
theorem exists_crossoverSpatialAngularSectorEnvelope_le (k : ℕ) {c G H : ℝ}
    (hc : 0 < c) (hG : 0 ≤ G) (hH : 0 < H) :
    ∃ q₀ A B β W₀ : ℝ, 0 < q₀ ∧ 0 < A ∧ 1 ≤ B ∧ 0 < β ∧ 1 ≤ W₀ ∧
      ∀ (l W : ℕ), 3 ≤ l+1 → W₀ ≤ (W:ℝ) → (l+1:ℝ) ≤ H*W →
      ∀ (q : ℝ), 0 ≤ q → q ≤ q₀ → ∀ (R : Finset J[l]) (Γ : Finset (Finset J[l])),
      (∫⁻ Y : J[l] → U[k], ∑ S ∈ Γ, crossoverSpatialAngularSectorEnvelope R S W c q G Y
        ∂Measure.pi (fun _ => complexUnitaryHaar (Fin (k+1)))) ≤
      ENNReal.ofReal (A*(W:ℝ)^Fintype.card K[k]*B^(1+R.card)*
        ∑ S ∈ Γ, (B*Real.exp (-β*(W:ℝ)*q))^S.card) *
        crossoverCompactAngularTangentVolume k l W := by
  obtain ⟨q₀,A,B,β,W₀,hq₀,hA,hB,hβ,hW₀,hAngular⟩ :=
    exists_crossoverCompactAngularCutEnvelope_height_le k hc hG hH
  refine ⟨q₀,A,B,β,W₀,hq₀,hA,hB,hβ,hW₀,?_⟩
  intro l W hL hW hAspect q hq hq₀' R Γ
  let d := Fintype.card K[k]
  let X := A*(W:ℝ)^d*B^(1+R.card)
  let P := B*Real.exp (-β*(W:ℝ)*q)
  let Z := crossoverCompactAngularTangentVolume k l W
  let μ := Measure.pi (fun _ : J[l] => complexUnitaryHaar (Fin (k+1)))
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hX : 0 ≤ X := by unfold X; positivity
  have hP : 0 ≤ P := by unfold P; positivity
  have hSector (S : Finset J[l]) :
      (∫⁻ Y : J[l] → U[k], crossoverSpatialAngularSectorEnvelope R S W c q G Y ∂μ) ≤
      ENNReal.ofReal (X*P^S.card)*Z := by
    let D := crossoverSpatialRemovedAngularSteps R S
    let δ := crossoverSpatialAngularFailureThreshold S q
    have hD : Fin.last l ∈ D := Finset.mem_insert_self _ _
    have hb := hAngular l W hL hW hAspect D hD q hq₀' δ
      (crossoverSpatialAngularFailureThreshold_nonneg S hq _)
    change _ ≤ ENNReal.ofReal (A*(W:ℝ)^d*B^D.card*
      Real.exp (-β*(W:ℝ)*∑ i ∈ D, δ i))*Z at hb
    rw [show (∑ i ∈ D, δ i) = q*(S.card:ℝ) from crossoverSpatialAngularFailureThreshold_sum R S q] at hb
    refine hb.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    have hCard := crossoverSpatialRemovedAngularSteps_card_le R S
    calc
      _ ≤ A*(W:ℝ)^d*B^(1+R.card+S.card)*Real.exp (-β*(W:ℝ)*(q*(S.card:ℝ))) := by gcongr
      _ = _ := by
        unfold X P
        rw [pow_add B (1+R.card), mul_pow, ← Real.exp_nat_mul]
        ring_nf
  rw [lintegral_finsetSum Γ (fun S _ => measurable_crossoverSpatialAngularSectorEnvelope R S W c q G)]
  refine (Finset.sum_le_sum fun S _ => hSector S).trans_eq ?_
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg hX (pow_nonneg hP _)),
    ← Finset.mul_sum]

end NHBandPoisson
