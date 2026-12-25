module

public import NHBandPoisson.CrossoverCompactDefectRelativeVolume

/-! The open angular runs retain the bulk quadratic precision and are
compared to the pinned Gaussian normalization at the same parameter. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set WithLp ProbabilityTheory
open scoped ENNReal BigOperators NNReal

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent (k+1)

set_option maxHeartbeats 5000000 in
theorem exists_lintegral_crossoverBulkCompactDefectGaussianQuadraticQuartic_le (k : ℕ)
    {δ c B T : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hc : 0 < c) (hc₁ : c ≤ 1) (hB : 0 ≤ B) (hT : 0 ≤ T) :
    ∃ ε₀ C W₀ : ℝ, 0 < ε₀ ∧ 0 < C ∧ 0 < W₀ ∧
      ∀ {n : ℕ} {q W ε : ℝ},0≤q → q≤1-δ → W₀ ≤ W → 0 < ε → ε ≤ ε₀ → ∀ (D : Finset (Fin n)),
      let A := crossoverPositiveDefectPrecision k q c D
      let Q := crossoverSourcePositiveDefectClippedQuartic ε
      (∫⁻ x : Fin n × K[k] → ℝ, ENNReal.ofReal (Real.exp
        (-W * (x ⬝ᵥ A *ᵥ x) + B * (∑ p, (x p)^2) + T * W * Q (toLp 2 x)))) ≤
      ENNReal.ofReal (Real.exp (C * ((n : ℝ) / W))) *
        ∫⁻ x : Fin n × K[k] → ℝ, ENNReal.ofReal (Real.exp (-W * (x ⬝ᵥ A *ᵥ x))) := by
  let a := min (δ/9) c
  let b := B / a
  let W₀ := max 1 (2 * b)
  have ha : 0 < a := lt_min (by positivity) hc
  have hb : 0 ≤ b := div_nonneg hB ha.le
  have hW₀ : 0 < W₀ := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨ε₀, C₀, hε₀, hC₀, HQ⟩ := exists_integral_exp_crossoverSourcePositiveDefectQuartic_le k
    hδ hδ₁ hc hc₁ (show 0 ≤ 2 * T by positivity)
  let C := 1 + 4 * C₀ * T + (Fintype.card K[k] : ℝ) * b
  refine ⟨ε₀, C, W₀, hε₀, by unfold C; positivity, hW₀, ?_⟩
  intro n q W ε hq hBulk hW' hε hCut D A Q
  have hW : 0 < W := hW₀.trans_le hW'
  have h2b : 2 * b ≤ W := (le_max_right _ _).trans hW'
  let w := W - b
  have hw : 0 < w := by unfold w; linarith only [hW, h2b]
  let t := T * W / w
  have ht : 0 ≤ t := div_nonneg (mul_nonneg hT hW.le) hw.le
  have ht₂ : t ≤ 2 * T := by
    apply (div_le_iff₀ hw).mpr
    change T * W ≤ 2 * T * (W - b)
    nlinarith only [mul_le_mul_of_nonneg_left h2b hT]
  let G (x : EuclideanSpace ℝ (Fin n × K[k])) := ENNReal.ofReal (Real.exp (T * W * Q x))
  have hG : Measurable G := ((continuous_crossoverSourcePositiveDefectClippedQuartic ε).measurable.const_mul _).exp.ennreal_ofReal
  have hA := posDef_crossoverPositiveDefectPrecision k hq hδ hδ₁ hBulk hc hc₁ D
  have hLower := crossoverPositiveDefectPrecision_lower k hq hδ hδ₁ hBulk hc₁ D
  let f (u : ℝ) (x : Fin n × K[k] → ℝ) := ENNReal.ofReal (Real.exp (-u * (x ⬝ᵥ A *ᵥ x)))
  have hPoint (x : Fin n × K[k] → ℝ) :
      ENNReal.ofReal (Real.exp (-W * (x ⬝ᵥ A *ᵥ x) + B * (∑ p, (x p)^2) + T * W * Q (toLp 2 x))) ≤
        G (toLp 2 x) * f w x := by
    rw [show G (toLp 2 x) = ENNReal.ofReal (Real.exp (T * W * Q (toLp 2 x))) from rfl,
      show f w x = ENNReal.ofReal (Real.exp (-w * (x ⬝ᵥ A *ᵥ x))) from rfl,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (hLower x) hb
    have hba : b * a = B := div_mul_cancel₀ _ ha.ne'
    change b * (a * ∑ p, (x p)^2) ≤ b * (x ⬝ᵥ A *ᵥ x) at h
    rw [← mul_assoc, hba] at h
    unfold w
    nlinarith only [h]
  have hMom := HQ (W := w) (t := t) hq hBulk hw hε hCut ht ht₂ D
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n × K[k])) ((2*w)⁻¹ • A⁻¹)
  have htw : t * w = T * W := div_mul_cancel₀ _ hw.ne'
  have hBound : (∫⁻ x, G x ∂μ) ≤ ENNReal.ofReal (Real.exp (4*C₀*T * ((n : ℝ) / W))) := by
    dsimp only at hMom
    rw [htw] at hMom
    refine ((ofReal_integral_eq_lintegral_ofReal hMom.1 (ae_of_all _ fun _ => Real.exp_nonneg _)).symm.le.trans
      (ENNReal.ofReal_le_ofReal (hMom.2.trans (Real.exp_le_exp.mpr ?_))))
    have hInv : w⁻¹ ≤ 2 / W := by
      rw [← one_div w, div_le_div_iff₀ hw hW]
      unfold w
      linarith only [h2b]
    calc
      C₀ * t * (n : ℝ) / w ≤ (C₀ * (2*T) * (n : ℝ)) * (2/W) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht₂ hC₀.le) (Nat.cast_nonneg n))
          hInv (inv_nonneg.mpr hw.le) (by positivity)
      _ = _ := by ring
  have hScale : (∫⁻ x, f w x) ≤ ENNReal.ofReal (Real.exp ((Fintype.card K[k] : ℝ) * b * ((n : ℝ)/W))) *
      ∫⁻ x, f W x := by
    have h : b/W ≤ 1/2 := (div_le_iff₀ hW).mpr (by linarith only [h2b])
    have hRescale := lintegral_crossoverGaussianQuadratic_rescale_le hA hW (div_nonneg hb hW.le) h
    dsimp only at hRescale
    rw [show (1-b/W)*W = w by unfold w; field_simp] at hRescale
    change _ ≤ _ * ∫⁻ x, f W x at hRescale
    have hExponent : (Fintype.card (Fin n × K[k]) : ℝ) * (b / W) =
        (Fintype.card K[k] : ℝ) * b * ((n : ℝ) / W) := by
      rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      ring
    rw [hExponent] at hRescale
    exact hRescale
  calc
    _ ≤ ∫⁻ x, G (toLp 2 x) * f w x := lintegral_mono hPoint
    _ = (∫⁻ x, G x ∂μ) * ∫⁻ x, f w x := lintegral_crossoverGaussianQuadratic_weighted hA hw G hG
    _ ≤ ENNReal.ofReal (Real.exp (4*C₀*T*((n : ℝ)/W))) *
        (ENNReal.ofReal (Real.exp ((Fintype.card K[k] : ℝ)*b*((n : ℝ)/W))) * ∫⁻ x, f W x) :=
      mul_le_mul' hBound hScale
    _ ≤ _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      apply mul_le_mul' _ le_rfl
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      unfold C
      nlinarith only [show 0 ≤ (n : ℝ)/W by positivity]

set_option maxHeartbeats 4500000 in
theorem exists_lintegral_crossoverBulkCompactDefectReducedMoment_le (k : ℕ)
    {δ c B T : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hc : 0 < c) (hc₁ : c ≤ 1) (hB : 0 ≤ B) (hT : 0 ≤ T) :
    ∃ ε₀ C W₀ : ℝ, 0 < ε₀ ∧ 0 < C ∧ 0 < W₀ ∧
      ∀ (n : ℕ) {q W ε : ℝ},0≤q → q≤1-δ → W₀ ≤ W → 0 < ε → ε ≤ ε₀ → ∀ (D : Finset (Fin (n + 1))),
      let A := crossoverPositiveDefectPrecision k q c D
      let Q := crossoverSourcePositiveDefectClippedQuartic ε
      let d := Fintype.card K[k]
      let u := crossoverPositiveDefectZeroExtend (k := k) D
      let V := ENNReal.ofReal (Real.sqrt (Real.pi/W))
      let M := ∫⁻ y, ENNReal.ofReal (Real.exp
        (-W * (u y ⬝ᵥ A *ᵥ u y) + B * (∑ p, ((u y) p)^2) + T * W * Q (toLp 2 (u y))))
      V^(D.card*d) * M ≤
        ENNReal.ofReal (Real.exp (C * ((n + 1 : ℝ)/W))) *
          (ENNReal.ofReal (Real.sqrt ((min (δ/9) c)⁻¹ ^ (3*D.card))))^d *
          (ENNReal.ofReal (Real.sqrt (3*Real.pi*(n+1:ℝ)/(W*(1-q)))))^d *
          (∫⁻ y : Fin n → ℝ, ginibreScalarTangentFreeWeight q W y)^d := by
  obtain ⟨ε₀,C,W₀,hε₀,hC,hW₀,H⟩ :=
    exists_lintegral_crossoverBulkCompactDefectGaussianQuadraticQuartic_le k hδ hδ₁ hc hc₁ hB hT
  refine ⟨ε₀,C,W₀,hε₀,hC,hW₀,?_⟩
  intro n q W ε hq hBulk hW' hε hCut D A Q d u V M
  have hW := hW₀.trans_le hW'
  let f (y : {i : Fin (n+1) // i ∉ D} → K[k] → ℝ) :=
    ENNReal.ofReal (Real.exp (B * (∑ p, ((u y) p)^2) + T * W * Q (toLp 2 (u y))))
  have hu : Measurable u := measurable_crossoverPositiveDefectZeroExtend D
  have hQMeas : Measurable (fun y => Q (toLp 2 (u y))) :=
    (continuous_crossoverSourcePositiveDefectClippedQuartic ε).measurable.comp
      ((PiLp.continuous_toLp 2 (fun _ : Fin (n+1) × K[k] => ℝ)).measurable.comp hu)
  have hf : Measurable f := by
    unfold f
    exact ((Finset.measurable_fun_sum _ (fun p _ => ((measurable_pi_apply p).comp hu).pow_const 2)).const_mul B
      |>.add (hQMeas.const_mul (T*W))).exp.ennreal_ofReal
  have hComplete := lintegral_crossoverPositiveDefectPrecision_completed_marked D q c hW f hf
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
  refine ((lintegral_mono fun x => ?_).trans (H hq hBulk hW' hε hCut D)).trans ?_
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
  · have h := lintegral_crossoverPositiveDefectPrecision_le_pinned k n hq hδ hδ₁ hBulk hc hc₁ hW D
    dsimp only at h
    simpa only [d, Nat.cast_add, Nat.cast_one, mul_assoc] using
      (mul_le_mul' (a := ENNReal.ofReal (Real.exp (C * (((n+1:ℕ):ℝ)/W)))) le_rfl h)

set_option maxHeartbeats 5000000 in
theorem exists_crossoverBulkCompactDefect_sitewiseRelativeVolume_le (k : ℕ)
    {δ₀ c a B T : ℝ} (hδ₀ : 0<δ₀) (hδ₁ : δ₀≤1) (hc : 0 < c) (hc₁ : c ≤ 1) (ha : 0 < a) (hB : 0 ≤ B) (hT : 0 ≤ T) :
    ∃ ε₀ C C₀ W₀ : ℝ, 0 < ε₀ ∧ 0 < C ∧ 0 < C₀ ∧ 0 < W₀ ∧
      ∀ (n : ℕ) {q W ε : ℝ},0≤q → q≤1-δ₀ → W₀ ≤ W → 0 < ε → ε ≤ ε₀ → ∀ (D : Finset (Fin (n+1))) (δ : Fin (n+1) → ℝ),
      let S := insert (Fin.last n) D
      let d := Fintype.card K[k]
      let g := Fintype.card {i : Fin (n+1) // i ∉ S}
      let A := crossoverPositiveDefectPrecision k q c S
      let Q := crossoverSourcePositiveDefectClippedQuartic ε
      let u := crossoverPositiveDefectZeroExtend (k := k) S
      let V := ENNReal.ofReal (Real.sqrt (Real.pi/W))^d
      let M := ∫⁻ y, ENNReal.ofReal (Real.exp
        (-W * (u y ⬝ᵥ A *ᵥ u y) + B * (∑ p, ((u y) p)^2) + T * W * Q (toLp 2 (u y))))
      let N := ∫⁻ x : (D.erase (Fin.last n)) → ComplexUnitary (Fin (k+1)),
        ∏ i, crossoverCompactDamagedStep (k+1) (a*W) (δ i.val) (x i)
        ∂Measure.pi (fun _ => complexUnitaryHaar (Fin (k+1)))
      let θ := ENNReal.ofReal (ginibreFlatCompactVolumeConstant (k+1))
      let Z := (∫⁻ y : Fin n → ℝ, ginibreScalarTangentFreeWeight q W y)^d
      let R := ENNReal.ofReal (Real.sqrt (3*Real.pi*(n+1:ℝ)/(W*(1-q))))^d
      let P := ENNReal.ofReal (Real.sqrt ((min (δ₀/9) c)⁻¹ ^ (3*S.card)))^d
      N * θ^g * M ≤ V⁻¹ * (∏ i : D.erase (Fin.last n), ENNReal.ofReal (C₀ * Real.exp (-(a/2)*W*δ i.val)) * θ⁻¹) *
        ENNReal.ofReal (Real.exp (C * ((n+1 : ℝ)/W))) * P * R * (θ^n * Z) := by
  obtain ⟨ε₀,C,W₀,hε₀,hC,hW₀,H⟩ := exists_lintegral_crossoverBulkCompactDefectReducedMoment_le k hδ₀ hδ₁ hc hc₁ hB hT
  obtain ⟨C₀,hC₀,H₀⟩ := exists_lintegral_crossoverCompactDamagedStep_le_gaussianVolume (k+1) (Nat.succ_pos k) ha
  refine ⟨ε₀,C,C₀,W₀,hε₀,hC,hC₀,hW₀,?_⟩
  intro n q W ε hq hBulk hW₁ hε hCut D δ S d g A Q u V M N θ Z R P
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
    have h := H n hq hBulk hW₁ hε hCut S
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


end NHBandPoisson
