module

public import NHBandPoisson.CrossoverSpatialAngularSectorSum

/-! With radial variables fixed, the mixed angular envelope splits
according to whether the angular defect set is empty. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "U[" k "]" => ComplexUnitary (Fin (k+1))
local notation "K[" k "]" => GinibreHermitianComponent (k+1)

def crossoverSpatialAngularDefectEnvelope {l k : ℕ} (R : Finset J[l])
    (W : ℕ) (c q G : ℝ) (Y : J[l] → U[k]) : ℝ≥0∞ := by
  classical
  let S := crossoverCompactAngularDefectSet q (ginibreRingAngularIncrement Y)
  exact if R.Nonempty ∨ S.Nonempty then crossoverSpatialAngularSectorEnvelope R S W c q G Y else 0

theorem crossoverSpatialAngularDefectEnvelope_le {l k : ℕ} (R : Finset J[l]) (W : ℕ)
    (c q G : ℝ) (Y : J[l] → U[k]) :
    crossoverSpatialAngularDefectEnvelope R W c q G Y ≤
      (if R.Nonempty then crossoverSpatialAngularSectorEnvelope R ∅ W c q G Y else 0) +
      ∑ S ∈ (Finset.univ : Finset J[l]).powerset.erase ∅,
        crossoverSpatialAngularSectorEnvelope R S W c q G Y := by
  classical
  let Γ := (Finset.univ : Finset J[l]).powerset.erase ∅
  let S := crossoverCompactAngularDefectSet q (ginibreRingAngularIncrement Y)
  change (if R.Nonempty ∨ S.Nonempty then crossoverSpatialAngularSectorEnvelope R S W c q G Y else 0) ≤ _
  by_cases hs : S.Nonempty
  · have hΓ : S ∈ Γ := Finset.mem_erase.mpr
      ⟨Finset.nonempty_iff_ne_empty.mp hs, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
    rw [ite_eq_left (Or.inr hs)]
    exact (Finset.single_le_sum (f := fun A => crossoverSpatialAngularSectorEnvelope R A W c q G Y)
      (fun _ _ => bot_le) hΓ).trans (le_add_left (le_refl _))
  · have hs' : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    by_cases hr : R.Nonempty
    · rw [ite_eq_left (Or.inl hr), ite_eq_left hr, hs']
      exact le_add_right le_rfl
    · rw [ite_eq_right (not_or_intro hr hs)]
      exact bot_le

set_option maxHeartbeats 4200000 in
theorem exists_crossoverSpatialAngularDefectEnvelope_conditional_le (k : ℕ) {c G H : ℝ}
    (hc : 0 < c) (hG : 0 ≤ G) (hH : 0 < H) :
    ∃ q₀ A B β W₀ : ℝ, 0 < q₀ ∧ 0 < A ∧ 1 ≤ B ∧ 0 < β ∧ 1 ≤ W₀ ∧
      ∀ (l W : ℕ), 3 ≤ l+1 → W₀ ≤ (W:ℝ) → (l+1:ℝ) ≤ H*W →
      ∀ (q : ℝ), 0 ≤ q → q ≤ q₀ → ∀ R : Finset J[l],
      (∫⁻ Y : J[l] → U[k], crossoverSpatialAngularDefectEnvelope R W c q G Y
        ∂Measure.pi (fun _ => complexUnitaryHaar (Fin (k+1)))) /
          crossoverCompactAngularTangentVolume k l W ≤
      ENNReal.ofReal (A*B) * (ENNReal.ofReal B)^R.card *
        ((if R.Nonempty then ENNReal.ofReal ((W:ℝ)^Fintype.card K[k]) else 0) +
          ENNReal.ofReal ((W:ℝ)^Fintype.card K[k] *
            crossoverDefectSetSum (l+1) (B*Real.exp (-β*(W:ℝ)*q)))) := by
  obtain ⟨q₀,A,B,β,W₀,hq₀,hA,hB,hβ,hW₀,HSector⟩ :=
    exists_crossoverSpatialAngularSectorEnvelope_le k hc hG hH
  refine ⟨q₀,A,B,β,W₀,hq₀,hA,hB,hβ,hW₀,?_⟩
  intro l W hL hW hAspect q hq hq₀' R
  classical
  let Γ := (Finset.univ : Finset J[l]).powerset.erase ∅
  let μ := Measure.pi (fun _ : J[l] => complexUnitaryHaar (Fin (k+1)))
  let Z := crossoverCompactAngularTangentVolume k l W
  let d := Fintype.card K[k]
  let X := (W:ℝ)^d
  let s := crossoverDefectSetSum (l+1) (B*Real.exp (-β*(W:ℝ)*q))
  let P := ENNReal.ofReal (A*B)*(ENNReal.ofReal B)^R.card
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hX : 0 ≤ X := by unfold X; positivity
  have hs : 0 ≤ s := crossoverDefectSetSum_nonneg _ (by positivity)
  have hFactor : ENNReal.ofReal (A*X*B^(1+R.card)) = P*ENNReal.ofReal X := by
    unfold P
    rw [← ENNReal.ofReal_pow hB₀,
      ← ENNReal.ofReal_mul (mul_nonneg hA.le hB₀), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [pow_add B 1, pow_one]
    ring
  let f (Y : J[l] → U[k]) := if R.Nonempty then crossoverSpatialAngularSectorEnvelope R ∅ W c q G Y else 0
  let g (Y : J[l] → U[k]) := ∑ S ∈ Γ, crossoverSpatialAngularSectorEnvelope R S W c q G Y
  have hf : Measurable f := by
    by_cases h : R.Nonempty
    · simpa only [f, ite_eq_left h] using
        (measurable_crossoverSpatialAngularSectorEnvelope (k := k) R ∅ W c q G)
    · simp only [f, ite_eq_right h, measurable_const]
  have hI₀ : (∫⁻ Y, f Y ∂μ) ≤ P*(if R.Nonempty then ENNReal.ofReal X else 0)*Z := by
    by_cases h : R.Nonempty
    · have ht := HSector l W hL hW hAspect q hq hq₀' R {∅}
      simpa only [f, ite_eq_left h, Finset.sum_singleton, Finset.card_empty, pow_zero, mul_one, ← hFactor]
        using ht
    · simp only [f, ite_eq_right h, lintegral_zero, mul_zero, zero_mul, le_rfl]
  have hI₁ : (∫⁻ Y, g Y ∂μ) ≤ P*ENNReal.ofReal (X*s)*Z := by
    have ht := HSector l W hL hW hAspect q hq hq₀' R Γ
    change _ ≤ ENNReal.ofReal (A*X*B^(1+R.card)*s)*Z at ht
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ A*X*B^(1+R.card)), hFactor,
      mul_assoc P, ← ENNReal.ofReal_mul hX] at ht
    exact ht
  apply ENNReal.div_le_of_le_mul
  refine (lintegral_mono (crossoverSpatialAngularDefectEnvelope_le R W c q G)).trans ?_
  change (∫⁻ Y, f Y + g Y ∂μ) ≤ _
  rw [lintegral_add_left hf]
  refine (add_le_add hI₀ hI₁).trans_eq ?_
  rw [← add_mul, ← mul_add]

end NHBandPoisson
