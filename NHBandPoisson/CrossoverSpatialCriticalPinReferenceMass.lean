module

public import NHBandPoisson.CrossoverSpatialPhysicalPinReferenceMass
public import NHBandPoisson.CrossoverCriticalFrameQuarticMoment
public import NHBandPoisson.CrossoverPositiveFrameContiguity

/-! The exact radial-angular reference in the spatial comparison
has uniformly bounded mass under the critical true frame law. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Matrix
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))

set_option maxHeartbeats 6900000 in
theorem exists_eventually_crossoverSpatialCriticalPinReferenceMass_le (k : ℕ)
    {γ : ℝ} (hγ : 0 < γ)
    (l W : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hWpos : ∀ n, 0 < W n)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 γ)) :
    ∃ β r q : ℝ, 0 < β ∧ 0 < r ∧ 0 < q ∧
      ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ {r' q' : ℝ}, r' ≤ r → q' ≤ q →
      ∀ᶠ n in atTop,
        (∫⁻ x : X[k,l n] in ginibreFrameClippingBox β,
          crossoverSpatialPhysicalPinReferenceMass k (l n) (W n) x r' q'
          ∂ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0) ≤ M := by
  obtain ⟨d,C,A,hd,hC,hA,HRef⟩ := exists_crossoverSpatialPhysicalPinReferenceMass_le k
  let r := min d (1/2:ℝ)
  let ρ := d/2
  have hr : 0 < r := lt_min hd (by norm_num)
  have hρ : 0 < ρ := half_pos hd
  obtain ⟨q₀,hq₀,B,hB,HOrd⟩ := exists_crossoverSpatialOrdinaryRegularMass_with_radialEnergy_le
    k hγ hr (min_le_right _ _) hC.le hA hC.le (M:=0) le_rfl l W hl hW hRatio
  let q := min q₀ (min (ρ^2) ((3/4:ℝ)^2))
  have hq : 0 < q := lt_min hq₀ (lt_min (sq_pos_of_pos hρ) (by norm_num))
  have hWidth : Tendsto (fun n => (W n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hW
  obtain ⟨c,hc,hMass⟩ := exists_tendsto_ginibreFrameTrueTangentMeasure_univ k
    (fun _ => 0) (q₀:=0) (δ:=1) le_rfl (by norm_num) le_rfl (fun _ => le_rfl) (fun _ => by norm_num)
    tendsto_const_nhds l W hl hWpos hWidth hγ hRatio
  let m := ENNReal.ofReal (c/2)
  have hm : m ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos hc)).ne'
  have hLow : ∀ᶠ n in atTop, m ≤ ginibreFrameTrueTangentMeasure k (l n) (W n) 0 univ :=
    hMass.eventually_const_le ((ENNReal.ofReal_lt_ofReal_iff hc).mpr (half_lt_self hc))
  let H := γ+1
  have hAsp := hRatio.eventually_le_const (show γ < H by unfold H; linarith)
  obtain ⟨β₀,hβ₀,E,hE,HFrame⟩ := exists_lintegral_trueFrame_clipped_quartic_le_of_ratio_le
    k (δ:=1) (D:=H) (A:=C) zero_lt_one le_rfl hC.le hm
  let f := Real.sqrt (Fintype.card (GinibreHermitianComponent (k+1)):ℝ)
  have hf : 0 < f := by unfold f; rw [card_ginibreHermitianComponent]; positivity
  let β := min β₀ (d/f)
  have hβ : 0 < β := lt_min hβ₀ (div_pos hd hf)
  let K := ENNReal.ofReal (Real.exp (C*(1+H)))*B
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB
  refine ⟨β,r,q,hβ,hr,hq,K*E,ENNReal.mul_ne_top hK hE,?_⟩
  intro r' q' hr' hq'
  have hLreal : Tendsto (fun n => (l n+1:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) (tendsto_natCast_atTop_atTop.comp hl)
  have hρsmall : ∀ᶠ n in atTop, ρ+Real.pi/(l n+1:ℝ) ≤ d := by
    have h : Tendsto (fun n => Real.pi/(l n+1:ℝ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,Function.comp_apply,mul_zero] using
        ((tendsto_inv_atTop_zero.comp hLreal).const_mul Real.pi)
    filter_upwards [h.eventually_lt_const hρ] with n hn
    unfold ρ at *
    linarith
  have hO := HOrd (fun _ ↦ 0) (fun _ ↦ 0) (Eventually.of_forall fun _ ↦ by simp) q' (hq'.trans (min_le_left _ _))
  filter_upwards [hO,hLow,hAsp,hl.eventually_ge_atTop 2,hρsmall] with n hOn hLowN hAn hLn hρn
  have hL₃ : 3 ≤ l n+1 := by omega
  let μ := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0
  let g (x : X[k,l n]) := ENNReal.ofReal (Real.exp (C*(W n:ℝ)*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)))
  have hQ : (∫⁻ x in ginibreFrameClippingBox β, g x ∂μ) ≤ E :=
    HFrame hL₃ (hWpos n) le_rfl (by norm_num) hβ (min_le_left _ _) hAn hLowN
  refine (setLIntegral_mono' (measurableSet_ginibreFrameClippingBox β) (g:=fun x ↦ K*g x) ?_).trans ?_
  · intro x hx
    have hxSize (i) : ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i) ≤ d := by
      refine (ginibreFrameCoordinateSize_le_clipping hβ.le x hx i).trans ?_
      change f*β ≤ d
      rw [mul_comm]
      exact (le_div_iff₀ hf).mp (min_le_right _ _)
    have hEnergy := (ginibreFrameFieldEnergy_le_quartic (ginibreFrameClosedTangentField x)
      (Nat.cast_pos.mpr (hWpos n))).trans (add_le_add hAn le_rfl)
    have hExp : ENNReal.ofReal (Real.exp (C*(1+ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x)))) ≤
        ENNReal.ofReal (Real.exp (C*(1+H)))*g x := by
      unfold g
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hEnergy hC.le
      linarith only [h]
    calc
      _ ≤ crossoverSpatialPhysicalPinReferenceMass k (l n) (W n) x r q' := by
        unfold crossoverSpatialPhysicalPinReferenceMass
        exact mul_le_mul' le_rfl (lintegral_mono_set (fun y hy ↦ ⟨hy.1,fun i ↦ (hy.2 i).trans hr'⟩))
      _ ≤ _ := HRef hL₃ x hr.le (min_le_left _ _) hρ.le hρn (hq'.trans (min_le_right _ _)) hxSize
      _ ≤ K*g x := (mul_le_mul' hExp hOn).trans_eq (by unfold K; ac_rfl)
  · rw [lintegral_const_mul' _ _ hK]
    exact mul_le_mul' le_rfl hQ

end NHBandPoisson
