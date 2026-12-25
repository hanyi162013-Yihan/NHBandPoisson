module

public import NHBandPoisson.CrossoverSpatialPhysicalPositiveDefectLimit
public import NHBandPoisson.CrossoverSpatialPositiveClippingCover
public import NHBandPoisson.CrossoverSpatialCriticalRetainedDefectLimit

/-! The exceptional part of the centered spatial absolute integral
splits into positive failures and radial or angular failures on the
retained positive chart. Both parts vanish at every positive finite
aspect ratio. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix Set
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "N[" k "," l "]" => Matrix (J[l] × F[k]) (Fin ((k+1)*l)) ℂ

set_option maxHeartbeats 5500000 in
theorem exists_tendsto_crossoverSpatialAllDefectMass_below_cutoffs (k : ℕ)
    {D₀ A₀ γ : ℝ} (hD₀ : 0 ≤ D₀) (hγ : 0 < γ)
    {βMax rMax qMax : ℝ} (hβMax : 0 < βMax) (hrMax : 0 < rMax) (hqMax : 0 < qMax)
    (l W : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hWpos : ∀ n, 0 < W n)
    (hRatio : Tendsto (fun n => (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 γ)) :
    ∃ r₀ r q : ℝ, 0 < r₀ ∧ 0 < r ∧ 0 < q ∧ r ≤ rMax ∧ q ≤ qMax ∧
    (∀ {L : ℕ} (x : X[k,L]), crossoverPositiveDefectSet r₀
      (crossoverSpatialPositiveFreeCoordinates x) = ∅ → x ∈ ginibreFrameClippingBox βMax) ∧
    ∀ (z : (n : ℕ) → F[k] → ℂ) (D : ℕ → M[k]) (a : (n : ℕ) → J[l n] → ℂ) (ε : ℕ → ℝ),
    (∀ᶠ n in atTop, Matrix.diagonal (z n) = (ε n:ℂ) • D n ∧
      (W n:ℝ)*(l n+1:ℝ)*(ε n)^2 = 1 ∧
      (∀ i, ‖a n i‖ ≤ A₀) ∧ (∀ i, ginibreHilbertSchmidtSq (D n-a n i • (1:M[k])) ≤ D₀)) →
    ∀ (U : (n : ℕ) → X[k,l n] → N[k,l n]),
    (∀ᶠ n in atTop, ∀ x,
      let V := ginibreRingFrameNormalScale (l n) • ginibreRingAmplitudeFrameFromHeights
        (ginibreFramePhysicalPrefix x)
      (U n x)ᴴ*(U n x) = 1 ∧ (U n x)*(U n x)ᴴ+V*Vᴴ = 1) →
    let S (n : ℕ) := {x : X[k,l n] | crossoverPositiveDefectSet r₀
      (crossoverSpatialPositiveFreeCoordinates x) ≠ ∅}
    let μ n := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0
    Tendsto (fun n =>
      (∫⁻ x in S n, crossoverSpatialPhysicalFullStrictMass k (l n) (W n)
        x (U n x) (z n) (a n) (ε n) ∂μ n) +
      (∫⁻ x in (S n)ᶜ, crossoverSpatialPhysicalDefectStrictMass k (l n) (W n)
        x (U n x) (z n) (a n) (ε n) r q 0 ∂μ n)) atTop (𝓝 0) := by
  obtain ⟨β,r,q,hβ,hr,hq,hβCap,hrCap,hqCap,HRet⟩ :=
    exists_tendsto_crossoverSpatialCriticalRetainedDefectMass_below_cutoffs
      k (A₀:=A₀) hD₀ hγ hβMax hrMax hqMax l W hl hW hWpos hRatio
  let H := 2*(γ+1)
  have hH : 0 < H := by unfold H; positivity
  obtain ⟨p,r₀,hr₀,hChart,HPos⟩ := exists_tendsto_crossoverSpatialPhysicalPositiveDefectStrictMass
    k (A₀:=A₀) hH hD₀ hβ
  have hClip {L : ℕ} (x : X[k,L]) (hx : crossoverPositiveDefectSet r₀
      (crossoverSpatialPositiveFreeCoordinates x) = ∅) : x ∈ ginibreFrameClippingBox β :=
    mem_ginibreFrameClippingBox_of_positiveDefectSet_eq_empty x hChart hx
  refine ⟨r₀,r,q,hr₀,hr,hq,hrCap,hqCap,(fun x hx i j ↦ ((hClip x hx) i j).trans hβCap),?_⟩
  intro z D a ε hSource U hU S μ
  let w n := W n-p
  have hw : Tendsto w atTop atTop := by
    refine tendsto_atTop.mpr fun a => ?_
    filter_upwards [hW.eventually_ge_atTop (a+p)] with n hn
    unfold w
    omega
  have hEq : ∀ᶠ n in atTop, w n+p=W n := by
    filter_upwards [hW.eventually_ge_atTop p] with n hn
    unfold w
    omega
  have hAsp : ∀ᶠ n in atTop, (l n+1:ℝ) ≤ H*(w n:ℝ) := by
    filter_upwards [hRatio.eventually_le_const (show γ<γ+1 by linarith),
      hW.eventually_ge_atTop (2*p)] with n hRn hWn
    have hL := (div_le_iff₀ (Nat.cast_pos.mpr (hWpos n))).mp hRn
    have hWw : (W n:ℝ) ≤ 2*(w n:ℝ) := by
      exact_mod_cast (show W n ≤ 2*w n by unfold w; omega)
    exact hL.trans ((mul_le_mul_of_nonneg_left hWw (by positivity : 0 ≤ γ+1)).trans_eq (by unfold H; ring))
  have hWide : Tendsto (fun n => (W n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hW
  obtain ⟨c,hc,hMass⟩ := exists_tendsto_ginibreFrameTrueTangentMeasure_univ k
    (fun _ => 0) (q₀:=0) (δ:=1) le_rfl (by norm_num) le_rfl
    (fun _ => le_rfl) (fun _ => by norm_num) tendsto_const_nhds l W hl hWpos hWide hγ hRatio
  let m := ENNReal.ofReal (c/2)
  have hm : m ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos hc)).ne'
  have hLower : ∀ᶠ n in atTop, m ≤ ginibreFrameTrueTangentMeasure k (l n) (W n) 0 univ :=
    hMass.eventually_const_le ((ENNReal.ofReal_lt_ofReal_iff hc).mpr (half_lt_self hc))
  have hUpper : ∀ᶠ n in atTop, ginibreFrameTrueTangentMeasure k (l n) (W n) 0 univ ≠ ⊤ := by
    have hLt : ENNReal.ofReal c < ENNReal.ofReal (c+1) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    filter_upwards [hMass.eventually_lt_const hLt] with n hn
    exact ne_of_lt (hn.trans ENNReal.ofReal_lt_top)
  have hPlus : ∀ᶠ n in atTop, Matrix.diagonal (z n) = (ε n:ℂ) • D n ∧
      ((w n+p:ℕ):ℝ)*(l n+1:ℝ)*(ε n)^2 = 1 ∧
      (∀ i, ‖a n i‖ ≤ A₀) ∧ (∀ i, ginibreHilbertSchmidtSq (D n-a n i • (1:M[k])) ≤ D₀) := by
    filter_upwards [hEq,hSource] with n he hn
    simpa only [he] using hn
  have hLower' : ∀ᶠ n in atTop, m ≤ ginibreFrameTrueTangentMeasure k (l n) (w n+p) 0 univ := by
    filter_upwards [hEq,hLower] with n he hn
    simpa only [he] using hn
  have hPositive := HPos l w hl hw hAsp z D a ε hPlus U hU hm hLower'
  have hPositive' : Tendsto (fun n =>
      ∫⁻ x in S n, crossoverSpatialPhysicalFullStrictMass k (l n) (W n)
        x (U n x) (z n) (a n) (ε n) ∂μ n) atTop (𝓝 0) := by
    apply hPositive.congr'
    filter_upwards [hEq] with n hn
    simp only [S,μ,hn]
  have hOne : ∀ᶠ n in atTop, (∫⁻ _ : X[k,l n] in ginibreFrameClippingBox β, (1:ℝ≥0∞) ∂μ n) ≤ 1 := by
    filter_upwards [hLower,hUpper] with n hn ht
    have hp : (ginibreFrameTrueTangentMeasure k (l n) (W n) 0) univ ≠ 0 :=
      ne_of_gt ((pos_iff_ne_zero.mpr hm).trans_le hn)
    let : IsProbabilityMeasure (μ n) := isProbabilityMeasure_ginibreFrameNormalizedTrueTangentMeasure hp ht
    rw [lintegral_one,Measure.restrict_apply_univ]
    exact (measure_mono (subset_univ _)).trans_eq measure_univ
  have hRet := HRet z D a ε hSource U
    (hU.mono fun n hn x _ => hn x) (fun _ _ => 1) (fun _ => measurable_const)
    (M:=1) ENNReal.one_ne_top (by simpa only [one_pow] using hOne) 0
  simp only [one_mul] at hRet
  have hComp (n : ℕ) : (S n)ᶜ ⊆ ginibreFrameClippingBox β := by
    intro x hx
    exact hClip x (not_not.mp hx)
  have hRet' : Tendsto (fun n => ∫⁻ x in (S n)ᶜ,
      crossoverSpatialPhysicalDefectStrictMass k (l n) (W n)
        x (U n x) (z n) (a n) (ε n) r q 0 ∂μ n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRet
      (.of_forall fun _ => bot_le) (.of_forall fun n => lintegral_mono_set (hComp n))
  simpa only [add_zero] using hPositive'.add hRet'

set_option maxHeartbeats 5500000 in
theorem exists_tendsto_crossoverSpatialAllDefectMass_of_ratio_tendsto (k : ℕ)
    {D₀ A₀ γ : ℝ} (hD₀ : 0 ≤ D₀) (hγ : 0 < γ)
    (l W : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hWpos : ∀ n, 0 < W n)
    (hRatio : Tendsto (fun n => (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 γ)) :
    ∃ r₀ r q : ℝ, 0 < r₀ ∧ 0 < r ∧ 0 < q ∧
    ∀ (z : (n : ℕ) → F[k] → ℂ) (D : ℕ → M[k]) (a : (n : ℕ) → J[l n] → ℂ) (ε : ℕ → ℝ),
    (∀ᶠ n in atTop, Matrix.diagonal (z n) = (ε n:ℂ) • D n ∧
      (W n:ℝ)*(l n+1:ℝ)*(ε n)^2 = 1 ∧
      (∀ i, ‖a n i‖ ≤ A₀) ∧ (∀ i, ginibreHilbertSchmidtSq (D n-a n i • (1:M[k])) ≤ D₀)) →
    ∀ (U : (n : ℕ) → X[k,l n] → N[k,l n]),
    (∀ᶠ n in atTop, ∀ x,
      let V := ginibreRingFrameNormalScale (l n) • ginibreRingAmplitudeFrameFromHeights
        (ginibreFramePhysicalPrefix x)
      (U n x)ᴴ*(U n x) = 1 ∧ (U n x)*(U n x)ᴴ+V*Vᴴ = 1) →
    let S (n : ℕ) := {x : X[k,l n] | crossoverPositiveDefectSet r₀
      (crossoverSpatialPositiveFreeCoordinates x) ≠ ∅}
    let μ n := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0
    Tendsto (fun n =>
      (∫⁻ x in S n, crossoverSpatialPhysicalFullStrictMass k (l n) (W n)
        x (U n x) (z n) (a n) (ε n) ∂μ n) +
      (∫⁻ x in (S n)ᶜ, crossoverSpatialPhysicalDefectStrictMass k (l n) (W n)
        x (U n x) (z n) (a n) (ε n) r q 0 ∂μ n)) atTop (𝓝 0) := by
  obtain ⟨r₀,r,q,hr₀,hr,hq,_,_,_,hLimit⟩ := exists_tendsto_crossoverSpatialAllDefectMass_below_cutoffs
    k (A₀:=A₀) hD₀ hγ (βMax:=1) (rMax:=1) (qMax:=1) zero_lt_one zero_lt_one zero_lt_one
    l W hl hW hWpos hRatio
  exact ⟨r₀,r,q,hr₀,hr,hq,hLimit⟩

end NHBandPoisson
