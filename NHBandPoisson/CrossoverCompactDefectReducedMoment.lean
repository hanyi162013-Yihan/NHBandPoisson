module

public import NHBandPoisson.CrossoverCompactDefectQuarticMoment
public import NHBandPoisson.CrossoverSourcePositiveDefectRetainedVolume
public import NHBandPoisson.CrossoverPositiveDefectVolume

/-! The angular integral on surviving coordinates has a Gaussian
volume bound with the omitted Gaussian factors made explicit. -/

@[expose] public noncomputable section

open Matrix WithLp MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent (k + 1)

set_option maxHeartbeats 4200000 in
theorem exists_lintegral_crossoverCompactDefectReducedMoment_le (k : ℕ)
    {c B T : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) (hB : 0 ≤ B) (hT : 0 ≤ T) :
    ∃ ε₀ C W₀ : ℝ, 0 < ε₀ ∧ 0 < C ∧ 0 < W₀ ∧
      ∀ (n : ℕ) {W ε : ℝ}, W₀ ≤ W → 0 < ε → ε ≤ ε₀ → ∀ (D : Finset (Fin (n + 1))),
      let A := crossoverPositiveDefectPrecision k 0 c D
      let Q := crossoverSourcePositiveDefectClippedQuartic ε
      let d := Fintype.card K[k]
      let u := crossoverPositiveDefectZeroExtend (k := k) D
      let V := ENNReal.ofReal (Real.sqrt (Real.pi/W))
      let M := ∫⁻ y, ENNReal.ofReal (Real.exp
        (-W * (u y ⬝ᵥ A *ᵥ u y) + B * (∑ p, ((u y) p)^2) + T * W * Q (toLp 2 (u y))))
      V^(D.card*d) * M ≤
        ENNReal.ofReal (Real.exp (C * ((n + 1 : ℝ)/W))) *
          (ENNReal.ofReal (Real.sqrt ((min ((1 : ℝ)/9) c)⁻¹ ^ (3*D.card))))^d *
          (ENNReal.ofReal (Real.sqrt (3 * Real.pi * (n + 1 : ℝ) / W)))^d *
          (∫⁻ y : Fin n → ℝ, ginibreScalarTangentFreeWeight 0 W y)^d := by
  obtain ⟨ε₀,C,W₀,hε₀,hC,hW₀,H⟩ :=
    exists_lintegral_crossoverCompactDefectGaussianQuadraticQuartic_le k hc hc₁ hB hT
  refine ⟨ε₀,C,W₀,hε₀,hC,hW₀,?_⟩
  intro n W ε hW' hε hCut D A Q d u V M
  have hW := hW₀.trans_le hW'
  let f (y : {i : Fin (n+1) // i ∉ D} → K[k] → ℝ) :=
    ENNReal.ofReal (Real.exp (B * (∑ p, ((u y) p)^2) + T * W * Q (toLp 2 (u y))))
  have hu : Measurable u := measurable_crossoverPositiveDefectZeroExtend D
  have hq : Measurable (fun y => Q (toLp 2 (u y))) :=
    (continuous_crossoverSourcePositiveDefectClippedQuartic ε).measurable.comp
      ((PiLp.continuous_toLp 2 (fun _ : Fin (n+1) × K[k] => ℝ)).measurable.comp hu)
  have hf : Measurable f := by
    unfold f
    exact ((Finset.measurable_fun_sum _ (fun p _ => ((measurable_pi_apply p).comp hu).pow_const 2)).const_mul B
      |>.add (hq.const_mul (T*W))).exp.ennreal_ofReal
  have hComplete := lintegral_crossoverPositiveDefectPrecision_completed_marked D 0 c hW f hf
  have hEq : V^(D.card*d) * M =
      ∫⁻ x : Fin (n+1) × K[k] → ℝ,
        ENNReal.ofReal (Real.exp (-W * (x ⬝ᵥ A *ᵥ x))) * f (fun i p => x (i.val,p)) := by
    rw [hComplete]
    congr 1
    apply lintegral_congr
    intro y
    change _ = ENNReal.ofReal (Real.exp (-W * (u y ⬝ᵥ A *ᵥ u y))) *
      ENNReal.ofReal (Real.exp _)
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring
  rw [hEq]
  refine ((lintegral_mono fun x => ?_).trans (H hW' hε hCut D)).trans ?_
  · let y := u (fun i p => x (i.val,p))
    have hQuad : (∑ p, (y p)^2) ≤ ∑ p, (x p)^2 := by
      apply Finset.sum_le_sum
      rintro ⟨i,p⟩ _
      unfold y u crossoverPositiveDefectZeroExtend
      split_ifs <;> simp [sq_nonneg]
    have hQuartic : Q (toLp 2 y) ≤ Q (toLp 2 x) := crossoverSourcePositiveDefectClippedQuartic_mask_le D ε x
    change _ * ENNReal.ofReal (Real.exp (B * (∑ p, (y p)^2) + T * W * Q (toLp 2 y))) ≤ _
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_left hQuad hB
    have h2 := mul_le_mul_of_nonneg_left hQuartic (mul_nonneg hT hW.le)
    linarith only [h1,h2]
  · have h := lintegral_crossoverPositiveDefectPrecision_le_pinned k n (q := 0) (δ := 1)
      le_rfl zero_lt_one le_rfl (by norm_num) hc hc₁ hW D
    dsimp only at h
    rw [sub_zero, mul_one] at h
    simpa only [d, Nat.cast_add, Nat.cast_one, mul_assoc] using
      (mul_le_mul' (a := ENNReal.ofReal (Real.exp (C * (((n+1:ℕ):ℝ)/W)))) le_rfl h)

end NHBandPoisson
