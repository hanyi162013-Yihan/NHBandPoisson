module

public import NHBandPoisson.CrossoverCompactDefectReducedMoment
public import NHBandPoisson.CrossoverCompactDefectHaarTail
public import NHBandPoisson.CrossoverPositiveDefectCardinality

/-! Open Haar masses at removed steps cancel the independent
Gaussian volumes in the retained angular estimate. -/

@[expose] public noncomputable section

open MeasureTheory Matrix WithLp
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent (k + 1)

set_option maxHeartbeats 4700000 in
theorem exists_crossoverCompactDefect_sitewiseRelativeVolume_le (k : ℕ)
    {c a B T : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) (ha : 0 < a) (hB : 0 ≤ B) (hT : 0 ≤ T) :
    ∃ ε₀ C C₀ W₀ : ℝ, 0 < ε₀ ∧ 0 < C ∧ 0 < C₀ ∧ 0 < W₀ ∧
      ∀ (n : ℕ) {W ε : ℝ}, W₀ ≤ W → 0 < ε → ε ≤ ε₀ → ∀ (D : Finset (Fin (n+1))) (δ : Fin (n+1) → ℝ),
      let S := insert (Fin.last n) D
      let d := Fintype.card K[k]
      let g := Fintype.card {i : Fin (n+1) // i ∉ S}
      let A := crossoverPositiveDefectPrecision k 0 c S
      let Q := crossoverSourcePositiveDefectClippedQuartic ε
      let u := crossoverPositiveDefectZeroExtend (k := k) S
      let V := ENNReal.ofReal (Real.sqrt (Real.pi/W))^d
      let M := ∫⁻ y, ENNReal.ofReal (Real.exp
        (-W * (u y ⬝ᵥ A *ᵥ u y) + B * (∑ p, ((u y) p)^2) + T * W * Q (toLp 2 (u y))))
      let N := ∫⁻ x : (D.erase (Fin.last n)) → ComplexUnitary (Fin (k+1)),
        ∏ i, crossoverCompactDamagedStep (k+1) (a*W) (δ i.val) (x i)
        ∂Measure.pi (fun _ => complexUnitaryHaar (Fin (k+1)))
      let θ := ENNReal.ofReal (ginibreFlatCompactVolumeConstant (k+1))
      let Z := (∫⁻ y : Fin n → ℝ, ginibreScalarTangentFreeWeight 0 W y)^d
      let R := ENNReal.ofReal (Real.sqrt (3 * Real.pi * (n+1 : ℝ)/W))^d
      let P := ENNReal.ofReal (Real.sqrt ((min ((1 : ℝ)/9) c)⁻¹ ^ (3*S.card)))^d
      N * θ^g * M ≤ V⁻¹ * (∏ i : D.erase (Fin.last n), ENNReal.ofReal (C₀ * Real.exp (-(a/2)*W*δ i.val)) * θ⁻¹) *
        ENNReal.ofReal (Real.exp (C * ((n+1 : ℝ)/W))) * P * R * (θ^n * Z) := by
  obtain ⟨ε₀,C,W₀,hε₀,hC,hW₀,H⟩ := exists_lintegral_crossoverCompactDefectReducedMoment_le k hc hc₁ hB hT
  obtain ⟨C₀,hC₀,H₀⟩ := exists_lintegral_crossoverCompactDamagedStep_le_gaussianVolume (k+1) (Nat.succ_pos k) ha
  refine ⟨ε₀,C,C₀,W₀,hε₀,hC,hC₀,hW₀,?_⟩
  intro n W ε hW₁ hε hCut D δ S d g A Q u V M N θ Z R P
  let b := (D.erase (Fin.last n)).card
  let K (i : D.erase (Fin.last n)) := ENNReal.ofReal (C₀ * Real.exp (-(a/2)*W*δ i.val))
  let Y := ENNReal.ofReal (Real.exp (C * ((n+1 : ℝ)/W)))
  have hW := hW₀.trans_le hW₁
  have hV₀ : V ≠ 0 := pow_ne_zero _ ((ENNReal.ofReal_pos.mpr (by positivity)).ne')
  have hV₁ : V ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hθ₀ : θ ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hθ₁ : θ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hS : S.card = b+1 := card_crossoverPositiveDeleted_eq n D
  have hSum : b+g=n := card_crossoverPositiveDefect_free n D
  have hN : N ≤ (∏ i, K i) * V^b := by
    have h := lintegral_pi_product_of_measurable (J := D.erase (Fin.last n)) (complexUnitaryHaar (Fin (k+1)))
      (fun i => crossoverCompactDamagedStep (k+1) (a*W) (δ i.val))
      (fun _ => measurable_crossoverCompactDamagedStep _ _ _)
    unfold N
    rw [h, show V^b = ∏ _ : D.erase (Fin.last n), V by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe,b], ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    intro i _
    simpa only [K, V, d, card_ginibreHermitianComponent] using H₀ hW (δ i.val)
  have hMom : V^S.card * M ≤ Y * P * R * Z := by
    have h := H n hW₁ hε hCut S
    change (ENNReal.ofReal (Real.sqrt (Real.pi/W)))^(S.card * d) * M ≤ Y * P * R * Z at h
    rw [Nat.mul_comm S.card d, pow_mul] at h
    exact h
  have hReduced : V^b * M ≤ V⁻¹ * (Y * P * R * Z) := by
    rw [hS, pow_succ'] at hMom
    have h := mul_le_mul' (a := V⁻¹) le_rfl hMom
    simpa only [← mul_assoc, ENNReal.inv_mul_cancel hV₀ hV₁, one_mul] using h
  have hDensity : θ^g = (θ⁻¹)^b * θ^n := by
    rw [← hSum, pow_add, ← mul_assoc, ← mul_pow,
      ENNReal.inv_mul_cancel hθ₀ hθ₁, one_pow, one_mul]
  calc
    _ ≤ ((∏ i, K i) * V^b) * θ^g * M := mul_le_mul' (mul_le_mul' hN le_rfl) le_rfl
    _ = (∏ i, K i) * θ^g * (V^b * M) := by ac_rfl
    _ ≤ (∏ i, K i) * θ^g * (V⁻¹ * (Y * P * R * Z)) := mul_le_mul' le_rfl hReduced
    _ = _ := by
      change _ = V⁻¹ * (∏ i, K i * θ⁻¹) * Y * P * R * (θ^n * Z)
      rw [hDensity, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      dsimp only [b]
      generalize (θ⁻¹)^((D.erase (Fin.last n)).card) = t₁
      generalize θ^n = t₂
      ac_rfl

set_option maxHeartbeats 4700000 in
theorem exists_crossoverCompactDefect_relativeVolume_le (k : ℕ)
    {c a B T : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) (ha : 0 < a) (hB : 0 ≤ B) (hT : 0 ≤ T) :
    ∃ ε₀ C C₀ W₀ : ℝ, 0 < ε₀ ∧ 0 < C ∧ 0 < C₀ ∧ 0 < W₀ ∧
      ∀ (n : ℕ) {W ε : ℝ}, W₀ ≤ W → 0 < ε → ε ≤ ε₀ → ∀ (D : Finset (Fin (n+1))) (δ : ℝ),
      let S := insert (Fin.last n) D
      let d := Fintype.card K[k]
      let b := (D.erase (Fin.last n)).card
      let g := Fintype.card {i : Fin (n+1) // i ∉ S}
      let A := crossoverPositiveDefectPrecision k 0 c S
      let Q := crossoverSourcePositiveDefectClippedQuartic ε
      let u := crossoverPositiveDefectZeroExtend (k := k) S
      let V := ENNReal.ofReal (Real.sqrt (Real.pi/W))^d
      let M := ∫⁻ y, ENNReal.ofReal (Real.exp
        (-W * (u y ⬝ᵥ A *ᵥ u y) + B * (∑ p, ((u y) p)^2) + T * W * Q (toLp 2 (u y))))
      let N := ∫⁻ x : (D.erase (Fin.last n)) → ComplexUnitary (Fin (k+1)),
        ∏ i, crossoverCompactDamagedStep (k+1) (a*W) δ (x i)
        ∂Measure.pi (fun _ => complexUnitaryHaar (Fin (k+1)))
      let θ := ENNReal.ofReal (ginibreFlatCompactVolumeConstant (k+1))
      let Z := (∫⁻ y : Fin n → ℝ, ginibreScalarTangentFreeWeight 0 W y)^d
      let R := ENNReal.ofReal (Real.sqrt (3 * Real.pi * (n+1 : ℝ)/W))^d
      let P := ENNReal.ofReal (Real.sqrt ((min ((1 : ℝ)/9) c)⁻¹ ^ (3*S.card)))^d
      N * θ^g * M ≤ V⁻¹ * (ENNReal.ofReal (C₀ * Real.exp (-(a/2)*W*δ)) * θ⁻¹)^b *
        ENNReal.ofReal (Real.exp (C * ((n+1 : ℝ)/W))) * P * R * (θ^n * Z) := by
  obtain ⟨ε₀,C,C₀,W₀,hε₀,hC,hC₀,hW₀,H⟩ :=
    exists_crossoverCompactDefect_sitewiseRelativeVolume_le k hc hc₁ ha hB hT
  refine ⟨ε₀,C,C₀,W₀,hε₀,hC,hC₀,hW₀,?_⟩
  intro n W ε hW₁ hε hCut D δ
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_coe] using
    H n hW₁ hε hCut D (fun _ => δ)

end NHBandPoisson
