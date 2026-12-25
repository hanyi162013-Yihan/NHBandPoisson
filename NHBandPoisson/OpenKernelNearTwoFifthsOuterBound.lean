module

public import NHBandPoisson.OpenKernelNearTwoFifthsLocalComparison

/-! Outside a fixed near-flat cube the actual kernel density still has an
exponentially small integral under a bounded scaled boundary tilt. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators Matrix

namespace NHBandPoisson

private theorem mul_abs_le_scaledHuber_add {C B s : ℝ} (hC : 0 < C)
    (hs : 16 * B / C ≤ s) (x : ℝ) :
    B * |x| ≤ (C / 16) * min (x ^ 2) (s * |x|) + 4 * B ^ 2 / C := by
  rw [mul_min_of_nonneg _ _ (by positivity)]
  rw [← min_add_add_right]
  apply le_min
  · have h := mul_nonneg hC.le (sq_nonneg (|x| - 8 * B / C))
    have h' : 0 ≤ (C / 16) * (|x| - 8 * B / C) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have he : (C / 16) * (|x| - 8 * B / C) ^ 2 =
        (C / 16) * x ^ 2 - B * |x| + 4 * B ^ 2 / C := by
      rw [← sq_abs x]
      field_simp [hC.ne']
      ring
    rw [he] at h'
    linarith only [h']
  · have h := (div_le_iff₀ hC).mp hs
    have h' : B ≤ (C / 16) * s := by linarith only [h]
    exact (mul_le_mul_of_nonneg_right h' (abs_nonneg x)).trans_eq (by ring)
      |>.trans (le_add_of_nonneg_right (by positivity))

theorem exists_scaledOpenKernelHomogeneousDensity_mul_exp_absSum_outerIntegral_le :
    ∃ K ≥ (0 : ℝ), ∀ {k n : ℕ}, 100 ≤ k → ∀ (z : ℂ) {B ρ t : ℝ},
      let W : ℝ := (k + 2 : ℕ)
      let C := openPathCoercivityConstant (2 / 5)
      let q := ‖z‖ ^ 2
      |q - 2 / 5| ≤ 1 / 16 → 0 ≤ B → Real.sqrt W * |q - 2 / 5| ≤ B →
      16 * B / C ≤ Real.sqrt W → 0 ≤ ρ → ρ ≤ 1 →
      0 ≤ t → 76516 + t ≤ (C / 4) * Real.sqrt (W / 8) →
      let f (x : Fin (n + 1) → ℝ) := scaledOpenKernelHomogeneousDensity k z x *
        Real.exp (t * ((Real.sqrt W)⁻¹ * ∑ i, |x i|))
      Integrable f ∧
      (∫ x in (openPathIncrementCube n (Real.sqrt W * ρ))ᶜ, f x) /
        (∫ x : Fin (n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x) ≤
        Real.exp (K * ((n + 1 : ℕ) : ℝ) - (C / 16) * W * ρ ^ 2 +
          3 * W * |q - 2 / 5| + 8 * B ^ 2 / C) := by
  let r : ℝ := 2 / 5
  have hr₀ : 0 ≤ r := by norm_num [r]
  have hr₁ : r < 1 := by norm_num [r]
  have hr₂ : r < 2 / 3 := by norm_num [r]
  obtain ⟨K, hK, hOuter⟩ := exists_integral_openPathOuterLaplaceEnvelope_div_le hr₀ hr₂
  refine ⟨K + Real.log 4, add_nonneg hK (Real.log_nonneg (by norm_num)), ?_⟩
  intro k n hk z B ρ α W C q hq hB hBq hGapB hρ hρ₁ hα hGap f
  let s := Real.sqrt W
  let b := Real.sqrt (1 / 8)
  let w := W / 8
  let t := Real.sqrt w * ρ
  let H := openKernelClippedLogPrefactor (n := n) k z
  let H' (y : Fin (n + 1) → ℝ) := H y + α * ∑ i, |y i|
  let D := scaledOpenPathCompensatedDensity r r w H'
  let E := openPathOuterLaplaceEnvelope (n := n) C t
  let Z := ∫ x : Fin (n + 1) → ℝ, openPathFlatGaussianWeight r x
  let U := (openPathIncrementCube n (s * ρ))ᶜ
  let η := 3 * W * |q - r| + 8 * B ^ 2 / C
  have hC : 0 < C := openPathCoercivityConstant_pos hr₂
  have hW : 0 < W := by unfold W; positivity
  have hw : 1 ≤ w := by
    unfold w W
    push_cast
    have hk' : (100 : ℝ) ≤ k := by exact_mod_cast hk
    linarith only [hk']
  have hs : 0 < s := Real.sqrt_pos.mpr hW
  have hb : 0 < b := by unfold b; positivity
  have hbs : b * s = Real.sqrt w := by
    unfold b s w
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    congr 1
    ring
  have ht : 0 ≤ t := mul_nonneg (Real.sqrt_nonneg _) hρ
  have hZ : 0 < Z := integral_pos_of_measurable_pos volume (measurable_openPathFlatGaussianWeight r n)
    (integrable_openPathFlatGaussianWeight hr₀ hr₁ n) (fun _ ↦ Real.exp_pos _)
  have hLip (y : Fin (n + 1) → ℝ) : |H y - H 0| ≤ 76516 * ∑ i, |y i| := by
    simpa only [H, Pi.zero_apply, sub_zero] using abs_openKernelClippedLogPrefactor_sub_le hk z y 0
  have hH' : Measurable H' := by
    unfold H'
    exact (continuous_openKernelClippedLogPrefactor hk z).measurable.add (by fun_prop)
  have hLip' (y : Fin (n + 1) → ℝ) : |H' y - H' 0| ≤ (76516 + α) * ∑ i, |y i| := by
    unfold H'
    simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, mul_zero, add_zero]
    rw [show H y + α * ∑ i, |y i| - H 0 = (H y - H 0) + α * ∑ i, |y i| by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg hα (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)), add_mul]
    exact add_le_add (hLip y) le_rfl
  have hfM : Measurable f := (measurable_scaledOpenKernelHomogeneousDensity k z).mul (by fun_prop)
  have hf₀ (x : Fin (n + 1) → ℝ) : 0 ≤ f x :=
    mul_nonneg (scaledOpenKernelHomogeneousDensity_pos k z x).le (Real.exp_pos _).le
  have hDom (x : Fin (n + 1) → ℝ) : f x ≤ Real.exp η * D (b • x) := by
    let y (i : Fin (n + 1)) := s⁻¹ * x i
    let u := kernelTerminalAngularRate q (y (Fin.last n))
    let v := kernelTerminalAngularRate r (y (Fin.last n))
    let A (a : ℝ) := kernelReferenceAngularAverage k z y a
    let F := kernelReferenceAngularAverage k z (0 : Fin (n + 1) → ℝ) (openKernelClippedAngularRate 0)
    let Q := openPathCompensatedEnergy r r y
    let Q' := openPathCompensatedEnergy q q y
    let U := openKernelBoundaryTiltVector n W q ⬝ᵥ x
    have hF : 0 < F := kernelReferenceAngularAverage_pos _ _ _
      (le_min (kernelTerminalAngularRate_nonneg (by norm_num [r]) _) (by norm_num))
    have hAv : 0 < A v := kernelReferenceAngularAverage_pos _ _ _ (kernelTerminalAngularRate_nonneg hr₀ _)
    have hA : A u ≤ Real.exp (3 * W * |q - r|) * A v :=
      (kernelReferenceAngularAverage_rate_le k z y u v).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          ((mul_le_mul_of_nonneg_left (abs_kernelTerminalAngularRate_radius_sub_le q r _) hW.le).trans_eq
            (by ring))) hAv.le)
    have hE : (3 / 4) * Q ≤ Q' := openPathCompensatedEnergy_near_twoFifths_lower hq y
    have hTilt : -W * (((2 - 5 * q) / 12) * (y 0 - y (Fin.last n))) = U := by
      unfold U
      rw [openKernelBoundaryTiltVector_dotProduct]
      have hsSq : s ^ 2 = W := Real.sq_sqrt hW.le
      rw [← hsSq]
      change -s ^ 2 * (((2 - 5 * q) / 12) * (s⁻¹ * x 0 - s⁻¹ * x (Fin.last n))) = _
      rw [Real.sqrt_sq hs.le]
      field_simp [hs.ne']
      ring
    have hFq : scaledOpenKernelHomogeneousDensity k z x = Real.exp (-W * Q' + U) * (A u / F) := by
      unfold scaledOpenKernelHomogeneousDensity openKernelHomogeneousDensity
      change Real.exp (-W * (openPathPotential (fun _ ↦ q) y -
        openPathPotential (fun _ ↦ q) 0)) * (A u / F) = _
      rw [openPathPotential_sub_zero_eq_compensated_add_boundary]
      congr 2
      rw [mul_add, hTilt]
    have hEnergy : C * (∑ i, min (x i ^ 2) (s * |x i|)) ≤ W * Q := by
      have hh := mul_le_mul_of_nonneg_left (openPathCompensatedEnergy_coercive hr₀ hr₂.le hr₀ hr₂.le y) hW.le
      have he : W * (∑ i, min (y i ^ 2) |y i|) = ∑ i, min (x i ^ 2) (s * |x i|) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ scaled_huber_eq hW (x i)
      change W * (C * ∑ i, min (y i ^ 2) |y i|) ≤ _ at hh
      rwa [← mul_assoc, mul_comm W C, mul_assoc, he] at hh
    have hCoeff : |((5 * q - 2) / 12) * s| ≤ B := by
      rw [show (5 * q - 2) / 12 = (5 / 12) * (q - r) by unfold r; ring,
        abs_mul, abs_mul, abs_of_nonneg hs.le, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 12)]
      calc
        _ = (5 / 12) * (s * |q - r|) := by ring
        _ ≤ (5 / 12) * B := mul_le_mul_of_nonneg_left hBq (by norm_num)
        _ ≤ _ := by linarith only [hB]
    have hEpt (i : Fin (n + 1)) : B * |x i| ≤ (C / 16) * (∑ j, min (x j ^ 2) (s * |x j|)) + 4 * B ^ 2 / C := by
      refine (mul_abs_le_scaledHuber_add hC hGapB (x i)).trans ?_
      exact add_le_add (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ ↦ le_min (sq_nonneg _) (mul_nonneg hs.le (abs_nonneg _))) (Finset.mem_univ i))
        (by positivity)) le_rfl
    have hUT : U ≤ (W / 8) * Q + 8 * B ^ 2 / C := by
      have h := (le_abs_self U).trans (by
        unfold U
        rw [openKernelBoundaryTiltVector_dotProduct, abs_mul]
        exact (mul_le_mul hCoeff (abs_sub _ _) (abs_nonneg _) hB).trans_eq (by ring) :
        |U| ≤ B * |x 0| + B * |x (Fin.last n)|)
      calc
        U ≤ B * |x 0| + B * |x (Fin.last n)| := h
        _ ≤ _ + _ := add_le_add (hEpt 0) (hEpt (Fin.last n))
        _ = (C * (∑ i, min (x i ^ 2) (s * |x i|))) / 8 + 8 * B ^ 2 / C := by ring
        _ ≤ _ := (add_le_add (div_le_div_of_nonneg_right hEnergy (by norm_num : (0 : ℝ) ≤ 8)) le_rfl).trans_eq
          (by ring)
    have hD : D (b • x) = Real.exp (-w * Q + (H' y - H' 0)) := by
      unfold D scaledOpenPathCompensatedDensity
      have he (i : Fin (n + 1)) : (Real.sqrt w)⁻¹ * (b • x) i = y i := by
        rw [Pi.smul_apply, smul_eq_mul, ← hbs]
        unfold y
        field_simp [hs.ne', hb.ne']
      simp_rw [he]
      rfl
    have hF0 : Real.exp (-W * Q) * (A v / F) ≤ Real.exp (-(W / 2) * Q + (H y - H 0)) :=
      openKernelTwoFifthsDensity_le_half_energy k z y
    have hWeight : α * (s⁻¹ * ∑ i, |x i|) = α * ∑ i, |y i| := by
      unfold y
      simp_rw [abs_mul, abs_of_pos (inv_pos.mpr hs), Finset.mul_sum]
    change scaledOpenKernelHomogeneousDensity k z x * Real.exp (α * (s⁻¹ * ∑ i, |x i|)) ≤ _
    rw [hFq, hD, hWeight]
    have hFinal : H' y - H' 0 = (H y - H 0) + α * ∑ i, |y i| := by
      unfold H'
      simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, mul_zero, add_zero]
      ring
    rw [hFinal]
    have hAQ : A u / F ≤ Real.exp (3 * W * |q - r|) * (A v / F) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hA hF.le
    calc
      _ ≤ (Real.exp (3 * W * |q - r| + (W * Q - W * Q' + U)) *
          (Real.exp (-W * Q) * (A v / F))) * Real.exp (α * ∑ i, |y i|) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        refine (mul_le_mul_of_nonneg_left hAQ (Real.exp_pos _).le).trans_eq ?_
        rw [← mul_assoc (Real.exp (3 * W * |q - r| + _)), ← Real.exp_add,
          ← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ (Real.exp (3 * W * |q - r| + (W * Q - W * Q' + U)) *
          Real.exp (-(W / 2) * Q + (H y - H 0))) * Real.exp (α * ∑ i, |y i|) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF0 (Real.exp_pos _).le) (Real.exp_pos _).le
      _ ≤ _ := by
        simp only [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_left hE hW.le
        unfold η w
        linarith only [h, hUT]
  have hDInt : Integrable D := integrable_scaledOpenPathCompensatedDensity hr₀ hr₂ hr₀ hr₂.le hw
    (hGap.trans (mul_le_mul_of_nonneg_right (by linarith only [hC] : C / 4 ≤ C / 2) (Real.sqrt_nonneg _))) hH' hLip'
  have hfI : Integrable f := ((hDInt.comp_smul hb.ne').const_mul (Real.exp η)).mono'
    hfM.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (hf₀ x)]
      exact hDom x)
  refine ⟨hfI, ?_⟩
  have hE (x : Fin (n + 1) → ℝ) (hx : x ∈ U) : D (b • x) ≤ E (b • x) := by
    have hx' : b • x ∉ openPathIncrementCube n t := by
      intro hy
      apply hx
      apply mem_openPathIncrementCube.mpr
      intro i
      have h := mem_openPathIncrementCube.mp hy i
      change |b * x i| ≤ t at h
      rw [abs_mul, abs_of_pos hb] at h
      apply le_of_mul_le_mul_left _ hb
      rw [← mul_assoc, hbs]
      exact h
    exact scaledOpenPathCompensatedDensity_le_outerEnvelope hr₀ hr₂ hr₀ hr₂.le hw hGap ht
      (mul_le_of_le_one_right (Real.sqrt_nonneg _) hρ₁) hLip' hx'
  have hEnvI := (hOuter n t).1.comp_smul hb.ne'
  have hI : (∫ x in U, f x) ≤ Real.exp η * ∫ x, E (b • x) := by
    have h := setIntegral_mono_on hfI.integrableOn
      (hEnvI.const_mul (Real.exp η)).integrableOn (measurableSet_openPathIncrementCube _ _).compl
      (fun x hx ↦ (hDom x).trans (mul_le_mul_of_nonneg_left (hE x hx) (Real.exp_pos _).le))
    change _ ≤ ∫ x in U, Real.exp η * E (b • x) at h
    rw [integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hEnvI (ae_of_all _ fun _ ↦ by unfold E openPathOuterLaplaceEnvelope; positivity))
      (Real.exp_pos _).le)
  have hbI : (b ^ (n + 1))⁻¹ ≤ Real.exp (Real.log 4 * ((n + 1 : ℕ) : ℝ)) := by
    have hb' : 1 / 4 ≤ b := by unfold b; apply le_of_sq_le_sq _ (Real.sqrt_nonneg _); norm_num
    calc
      _ = b⁻¹ ^ (n + 1) := (inv_pow _ _).symm
      _ ≤ (4 : ℝ) ^ (n + 1) := pow_le_pow_left₀ (inv_nonneg.mpr hb.le)
        (((inv_le_inv₀ hb (by norm_num : (0 : ℝ) < 1 / 4)).mpr hb').trans_eq (by norm_num)) _
      _ = _ := by rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hJ : (∫ x, E (b • x)) = (b ^ (n + 1))⁻¹ * ∫ x, E x := by
    rw [Measure.integral_comp_smul_of_nonneg volume _ _ (hR := hb.le), Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin, smul_eq_mul]
  calc
    _ ≤ (Real.exp η * ∫ x, E (b • x)) / Z := div_le_div_of_nonneg_right hI hZ.le
    _ = (Real.exp η * (b ^ (n + 1))⁻¹) * ((∫ x, E x) / Z) := by rw [hJ]; ring
    _ ≤ (Real.exp η * Real.exp (Real.log 4 * ((n + 1 : ℕ) : ℝ))) *
      Real.exp (K * ((n + 1 : ℕ) : ℝ) - (C / 2) * t ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hbI (Real.exp_pos _).le) (hOuter n t).2
          (div_nonneg (integral_nonneg fun _ ↦ by unfold E openPathOuterLaplaceEnvelope; positivity) hZ.le)
          (by positivity)
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      unfold η t
      rw [mul_pow, Real.sq_sqrt (zero_le_one.trans hw)]
      unfold w
      ring

theorem exists_scaledOpenKernelHomogeneousDensity_outerIntegral_le :
    ∃ K ≥ (0 : ℝ), ∀ {k n : ℕ}, 100 ≤ k → ∀ (z : ℂ) {B ρ : ℝ},
      let W : ℝ := (k + 2 : ℕ)
      let C := openPathCoercivityConstant (2 / 5)
      let q := ‖z‖ ^ 2
      |q - 2 / 5| ≤ 1 / 16 → 0 ≤ B → Real.sqrt W * |q - 2 / 5| ≤ B →
      16 * B / C ≤ Real.sqrt W → 0 ≤ ρ → ρ ≤ 1 →
      76516 ≤ (C / 4) * Real.sqrt (W / 8) →
      (∫ x in (openPathIncrementCube n (Real.sqrt W * ρ))ᶜ, scaledOpenKernelHomogeneousDensity k z x) /
        (∫ x : Fin (n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x) ≤
        Real.exp (K * ((n + 1 : ℕ) : ℝ) - (C / 16) * W * ρ ^ 2 +
          3 * W * |q - 2 / 5| + 8 * B ^ 2 / C) := by
  obtain ⟨K, hK, hOuter⟩ := exists_scaledOpenKernelHomogeneousDensity_mul_exp_absSum_outerIntegral_le
  refine ⟨K, hK, ?_⟩
  intro k n hk z B ρ W C q hq hB hRad hGapB hρ hρ₁ hGap
  simpa only [zero_mul, Real.exp_zero, mul_one] using
    (hOuter (n := n) hk z hq hB hRad hGapB hρ hρ₁ (t := 0) le_rfl (by simpa only [add_zero] using hGap)).2

end NHBandPoisson
