module

public import NHBandPoisson.CrossoverSourceAngularLocal
public import NHBandPoisson.CrossoverSourceDeterminantLimit
public import NHBandPoisson.CrossoverMeshIntegral

/-! The ordinary angular source multiplier at the spectral center
converges to the orbital path factor at every fixed rank. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory Set
open scoped Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

theorem tendsto_crossoverGrid_complex_leftAverage_integral (f : C(unitInterval, ℂ)) :
    Tendsto (fun m : ℕ ↦ (∑ i : Fin (m + 1), f (crossoverGridEndpoint m i.castSucc)) / (m + 1 : ℂ))
      atTop (𝓝 (∫ s : ℝ in (0 : ℝ)..1, f (projIcc 0 1 zero_le_one s))) := by
  let p : ℝ → unitInterval := projIcc 0 1 zero_le_one
  let re : C(unitInterval, ℝ) := ⟨fun s ↦ (f s).re, Complex.continuous_re.comp f.continuous⟩
  let im : C(unitInterval, ℝ) := ⟨fun s ↦ (f s).im, Complex.continuous_im.comp f.continuous⟩
  have hF : Continuous (f ∘ p) := f.continuous.comp continuous_projIcc
  have hI : IntervalIntegrable (f ∘ p) volume 0 1 := hF.intervalIntegrable _ _
  have hRe := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_crossoverGrid_leftAverage_integral re)
  have hIm := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_crossoverGrid_leftAverage_integral im)
  have h := hRe.add (hIm.mul_const Complex.I)
  change Tendsto _ (atTop : Filter ℕ)
    (𝓝 ((↑(∫ s : ℝ in (0 : ℝ)..1, (f (p s)).re) : ℂ) +
      (↑(∫ s : ℝ in (0 : ℝ)..1, (f (p s)).im) : ℂ) * Complex.I)) at h
  rw [show (∫ s : ℝ in (0 : ℝ)..1, (f (p s)).re) =
      (∫ s : ℝ in (0 : ℝ)..1, f (p s)).re from intervalIntegral.intervalIntegral_re hI,
    show (∫ s : ℝ in (0 : ℝ)..1, (f (p s)).im) =
      (∫ s : ℝ in (0 : ℝ)..1, f (p s)).im from intervalIntegral.intervalIntegral_im hI,
    Complex.re_add_im] at h
  apply h.congr'
  filter_upwards with m
  let S := ∑ i : Fin (m + 1), f (crossoverGridEndpoint m i.castSucc)
  have hReSum : (∑ i : Fin (m + 1), re (crossoverGridEndpoint m i.castSucc)) = S.re :=
    (map_sum Complex.reAddGroupHom _ _).symm
  have hImSum : (∑ i : Fin (m + 1), im (crossoverGridEndpoint m i.castSucc)) = S.im :=
    (map_sum Complex.imAddGroupHom _ _).symm
  change ((↑((∑ i : Fin (m + 1), re (crossoverGridEndpoint m i.castSucc)) / (m + 1 : ℝ)) : ℂ) +
    (↑((∑ i : Fin (m + 1), im (crossoverGridEndpoint m i.castSucc)) / (m + 1 : ℝ)) : ℂ) * Complex.I) =
      S / (m + 1 : ℂ)
  rw [hReSum, hImSum, ← Complex.div_ofReal_re, ← Complex.div_ofReal_im,
    Complex.re_add_im, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => ComplexUnitary (Fin k)

private theorem norm_crossoverSourceOrbital_sub_le (D : M) (u v : U) :
    ‖D * u.val * Dᴴ * u.valᴴ - D * v.val * Dᴴ * v.valᴴ‖ ≤
      2 * (k : ℝ)^3 * ‖D‖^2 * ‖u.val - v.val‖ := by
  have hu : ‖u.val‖ ≤ 1 :=
    (Matrix.norm_le_iff zero_le_one).mpr (norm_complexUnitary_entry_le_one u)
  have hv : ‖v.val‖ ≤ 1 :=
    (Matrix.norm_le_iff zero_le_one).mpr (norm_complexUnitary_entry_le_one v)
  rw [show D * u.val * Dᴴ * u.valᴴ - D * v.val * Dᴴ * v.valᴴ =
    D * (u.val - v.val) * Dᴴ * u.valᴴ +
    D * v.val * Dᴴ * (u.val - v.val)ᴴ by rw [Matrix.conjTranspose_sub]; noncomm_ring]
  refine (norm_add_le _ _).trans ?_
  have h₁ := (norm_mul_four_ginibre D (u.val - v.val) Dᴴ u.valᴴ)
  have h₂ := (norm_mul_four_ginibre D v.val Dᴴ (u.val - v.val)ᴴ)
  rw [Matrix.norm_conjTranspose, Matrix.norm_conjTranspose] at h₁ h₂
  have hu' : (k : ℝ)^3 * ‖D‖ * ‖u.val - v.val‖ * ‖D‖ * ‖u.val‖ ≤
      (k : ℝ)^3 * ‖D‖ * ‖u.val - v.val‖ * ‖D‖ * 1 := by gcongr
  have hv' : (k : ℝ)^3 * ‖D‖ * ‖v.val‖ * ‖D‖ * ‖u.val - v.val‖ ≤
      (k : ℝ)^3 * ‖D‖ * 1 * ‖D‖ * ‖u.val - v.val‖ := by gcongr
  exact (add_le_add (h₁.trans hu') (h₂.trans hv')).trans_eq (by ring)

set_option maxHeartbeats 1250000 in
theorem tendsto_crossoverRingOrdinaryAngularSource
    {l n : ℕ → ℕ} {N : ℕ → ℝ} (d : Fin k → ℂ)
    (Y : ∀ j, Fin (l j + 1) → U) (R : ∀ j, Fin (l j + 1) → M) (u : C(unitInterval, U))
    (hL : Tendsto l atTop atTop) (hN : Tendsto N atTop atTop)
    (hScale : Tendsto (fun j ↦ (n j : ℝ) * ((l j + 1 : ℕ) : ℝ) / N j) atTop (𝓝 1))
    (hStep : ∀ η > 0, ∀ᶠ j in atTop, ∀ i,
      ‖(Y j (finRotate (l j + 1) i)).val - (Y j i).val‖ ≤ η)
    (hRad : ∀ η > 0, ∀ᶠ j in atTop, ∀ i, ‖R j i - (1 : M)‖ ≤ η)
    (hGrid : ∀ η > 0, ∀ᶠ j in atTop, ∀ i,
      ‖(Y j i).val - (u (crossoverGridEndpoint (l j) i.castSucc)).val‖ ≤ η) :
    Tendsto (fun j ↦ ∏ i, (ginibreRingOrdinaryRedistributedFactor
        (fun a ↦ ((Real.sqrt (N j))⁻¹ : ℂ) * d a) (R j) (Y j) i /
      ginibreRingOrdinaryRedistributedFactor (fun _ ↦ 0) (R j) (Y j) i) ^ n j)
      atTop (𝓝 (Complex.exp (∫ s : ℝ in (0 : ℝ)..1,
        ((u (projIcc 0 1 zero_le_one s)).valᴴ * Matrix.diagonal d *
          (u (projIcc 0 1 zero_le_one s)).val * (Matrix.diagonal d)ᴴ).trace))) := by
  let D := Matrix.diagonal d
  let orbital (v : U) := D * v.val * Dᴴ * v.valᴴ
  let B (j : ℕ) (i : Fin (l j + 1)) :=
    (R j i)⁻¹ * ginibreRingRadialShift d (Y j) i
  let Γ (j : ℕ) (i : Fin (l j + 1)) := ginibreRingRadialAngularFactor (Y j) i
  let C := (2 * (k : ℝ)^5 + (k : ℝ)^4) * ‖D‖^2
  let C' := 2 * (k : ℝ)^3 * ‖D‖^2
  have hC : 0 ≤ C := by unfold C; positivity
  have hC' : 0 ≤ C' := by unfold C'; positivity
  have hOne : ‖(1 : M)‖ ≤ 1 := (Matrix.norm_le_iff zero_le_one).mpr (fun i j ↦ by
    by_cases h : i = j <;> simp [Matrix.one_apply, h])
  have hInv (η : ℝ) (hη : 0 < η) : ∀ᶠ j in atTop, ∀ i,
      IsUnit (Γ j i).det ∧ IsUnit (R j i).det ∧ ‖(Γ j i)⁻¹‖ ≤ 2 ∧
      ‖(Γ j i)⁻¹ - (1 : M)‖ ≤ η ∧ ‖(R j i)⁻¹ - (1 : M)‖ ≤ η := by
    obtain ⟨δ, hδ, hNear⟩ := exists_ginibreInverse_near_one (k := k) (lt_min hη zero_lt_one)
    let e := δ / ((k : ℝ) + 1)
    have he : 0 < e := by unfold e; positivity
    have hLengths : ∀ᶠ j in atTop, 2 ≤ l j := hL.eventually_ge_atTop 2
    filter_upwards [hLengths, hStep e he, hRad δ hδ] with j hj hS hR
    intro i
    have hΓ := norm_ginibreRingRadialAngularFactor_sub_one_le (by omega : 3 ≤ l j + 1)
      (Y j) he.le hS i
    have hΓ' : ‖Γ j i - (1 : M)‖ ≤ δ := hΓ.trans (by
      calc
        (2 * (k : ℝ) / 3) * e ≤ ((k : ℝ) + 1) * e :=
          mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ (k : ℝ) from Nat.cast_nonneg k]) he.le
        _ = δ := by unfold e; field_simp)
    have hG := hNear _ hΓ'
    have hR' := hNear _ (hR i)
    have hBound : ‖(Γ j i)⁻¹‖ ≤ 2 := by
      rw [show (Γ j i)⁻¹ = (Γ j i)⁻¹ - 1 + 1 by abel]
      exact (norm_add_le _ _).trans ((add_le_add
        (hG.2.le.trans (min_le_right _ _)) hOne).trans_eq (by norm_num))
    exact ⟨hG.1, hR'.1, hBound, hG.2.le.trans (min_le_left _ _),
      hR'.2.le.trans (min_le_left _ _)⟩
  have hSite (η : ℝ) (hη : 0 < η) : ∀ᶠ j in atTop, ∀ i,
      ‖B j i - orbital (Y j i)‖ ≤ C * η := by
    filter_upwards [hInv η hη] with j hj
    intro i
    obtain ⟨hΓ, _, hG, hGn, hRn⟩ := hj i
    exact norm_crossoverSourceAngular_sub_orbital_le d (Y j) (R j i) i hη.le hΓ hG hGn hRn
  have hBound : ∀ᶠ j in atTop, ∀ i, ‖B j i‖ ≤ C + (k : ℝ)^3 * ‖D‖^2 := by
    filter_upwards [hSite 1 zero_lt_one] with j hj
    intro i
    let v := Y j i
    have hv : ‖v.val‖ ≤ 1 :=
      (Matrix.norm_le_iff zero_le_one).mpr (norm_complexUnitary_entry_le_one v)
    have hO : ‖orbital v‖ ≤ (k : ℝ)^3 * ‖D‖^2 := by
      refine (norm_mul_four_ginibre D v.val Dᴴ v.valᴴ).trans ?_
      rw [Matrix.norm_conjTranspose, Matrix.norm_conjTranspose]
      exact (show (k : ℝ)^3 * ‖D‖ * ‖v.val‖ * ‖D‖ * ‖v.val‖ ≤
        (k : ℝ)^3 * ‖D‖ * 1 * ‖D‖ * 1 by gcongr).trans_eq (by ring)
    rw [show B j i = B j i - orbital v + orbital v by abel]
    exact (norm_add_le _ _).trans (add_le_add ((hj i).trans_eq (mul_one _)) hO)
  let f : C(unitInterval, ℂ) := ⟨fun s ↦ (orbital (u s)).trace, by
    have hu : Continuous (fun s ↦ (u s).val) := continuous_subtype_val.comp u.continuous
    exact (((continuous_const.matrix_mul hu).matrix_mul continuous_const).matrix_mul
      hu.matrix_conjTranspose).matrix_trace⟩
  have hF (s : unitInterval) : f s = ((u s).valᴴ * D * (u s).val * Dᴴ).trace := by
    change (D * (u s).val * Dᴴ * (u s).valᴴ).trace = _
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hRiemann := (tendsto_crossoverGrid_complex_leftAverage_integral f).comp hL
  have hMeanErr : Tendsto (fun j ↦ ‖(∑ i : Fin (l j + 1), ((B j i).trace - f
      (crossoverGridEndpoint (l j) i.castSucc))) / ((l j + 1 : ℕ) : ℂ)‖) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let a := (ε / 2) / ((k : ℝ) * (C + C') + 1)
    have hCoef : 0 ≤ (k : ℝ) * (C + C') := by positivity
    have ha : 0 < a := by unfold a; positivity
    filter_upwards [hSite a ha, hGrid a ha] with j hB hU
    have hLocal (i : Fin (l j + 1)) :
        ‖(B j i).trace - f (crossoverGridEndpoint (l j) i.castSucc)‖ ≤ ε / 2 := by
      let v := u (crossoverGridEndpoint (l j) i.castSucc)
      change ‖(B j i).trace - (orbital v).trace‖ ≤ _
      rw [← Matrix.trace_sub]
      refine (norm_trace_le_card_mul_entrywise_norm _).trans ?_
      have hV := (norm_crossoverSourceOrbital_sub_le D (Y j i) v).trans
        (mul_le_mul_of_nonneg_left (hU i) hC')
      have hAB : ‖B j i - orbital v‖ ≤ C * a + C' * a :=
        (norm_sub_le_norm_sub_add_norm_sub _ (orbital (Y j i)) _).trans (add_le_add (hB i) hV)
      refine (mul_le_mul_of_nonneg_left hAB (Nat.cast_nonneg _)).trans ?_
      have hEq : ((k : ℝ) * (C + C') + 1) * a = ε / 2 := by unfold a; field_simp
      nlinarith only [hEq, ha]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_div, Complex.norm_natCast]
    refine (div_le_div_of_nonneg_right ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ ↦ hLocal i)) (Nat.cast_nonneg _)).trans_lt ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀]
    · linarith
    · positivity
  have hMean : Tendsto (fun j ↦ (∑ i, (B j i).trace) / ((l j + 1 : ℕ) : ℂ)) atTop
      (𝓝 (∫ s : ℝ in (0 : ℝ)..1, f (projIcc 0 1 zero_le_one s))) := by
    have h := (tendsto_zero_iff_norm_tendsto_zero.mpr hMeanErr).add hRiemann
    simp only [zero_add] at h
    apply h.congr'
    filter_upwards with j
    simp only [Function.comp_apply, ← Nat.cast_succ, Finset.sum_sub_distrib, sub_div, sub_add_cancel]
  have h := tendsto_crossoverSourceDeterminant B hN hBound hScale hMean
  simp_rw [hF] at h
  apply h.congr'
  filter_upwards [hInv 1 zero_lt_one, hN.eventually_gt_atTop 0] with j hj hNj
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  obtain ⟨hΓ,hR,_,_,_⟩ := hj i
  have hY : IsUnit (ginibreRingAngularLower (Y j) i).det := by
    dsimp only [Γ, ginibreRingRadialAngularFactor] at hΓ
    rw [Matrix.det_mul] at hΓ
    exact isUnit_of_mul_isUnit_left hΓ
  rw [ginibreRingOrdinaryRedistributedFactor_div_center _ _ _ _ hY hR,
    ginibreRingRadialShift_smul_source, Matrix.mul_smul]
  have hScalar : ((Real.sqrt (N j))⁻¹ : ℂ) * star ((Real.sqrt (N j))⁻¹ : ℂ) =
      (N j : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← mul_inv, Real.mul_self_sqrt hNj.le, Complex.ofReal_inv]
  rw [hScalar]

end NHBandPoisson
