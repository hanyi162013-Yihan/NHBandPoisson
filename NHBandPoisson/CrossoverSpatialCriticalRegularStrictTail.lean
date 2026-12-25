module

public import NHBandPoisson.CrossoverPhysicalSpatialRegularStrictMass
public import NHBandPoisson.CrossoverSpatialCriticalRetainedDefectLimit

/-! At positive critical time the exact retained spatial integral has
uniform strict Schur energy tails, also against positive-frame tests
with bounded second moment. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Matrix
open scoped ENNReal Topology BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "N[" k "," l "]" => Matrix (J[l] × F[k]) (Fin ((k+1)*l)) ℂ

set_option maxHeartbeats 9600000 in
theorem exists_eventually_crossoverSpatialCriticalRegularStrictTail_le_with_energyReserve (k : ℕ)
    {D₀ A₀ γ eA eP : ℝ} (heA : 0 ≤ eA) (heP : 0 ≤ eP)
    (hD₀ : 0 ≤ D₀) (hγ : 0 < γ)
    (l W : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hWpos : ∀ n, 0 < W n)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 γ)) :
    ∃ β r q : ℝ, 0 < β ∧ 0 < r ∧ 0 < q ∧
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ (z : (n : ℕ) → F[k] → ℂ) (D : ℕ → M[k]) (a : (n : ℕ) → J[l n] → ℂ) (ε : ℕ → ℝ),
    (∀ᶠ n in atTop, Matrix.diagonal (z n) = (ε n:ℂ) • D n ∧
      (W n:ℝ)*(l n+1:ℝ)*(ε n)^2 = 1 ∧
      (∀ i, ‖a n i‖ ≤ A₀) ∧ (∀ i, ginibreHilbertSchmidtSq (D n-a n i • (1:M[k])) ≤ D₀)) →
    ∀ (U : (n : ℕ) → X[k,l n] → N[k,l n]),
    (∀ᶠ n in atTop, ∀ x ∈ ginibreFrameClippingBox β,
      let V := ginibreRingFrameNormalScale (l n) • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
      (U n x)ᴴ*(U n x) = 1 ∧ (U n x)*(U n x)ᴴ+V*Vᴴ = 1) →
    ∀ (g : (n : ℕ) → X[k,l n] → ℝ≥0∞), (∀ n, Measurable (g n)) →
    ∀ {M : ℝ≥0∞}, M ≠ ⊤ →
    (∀ᶠ n in atTop, (∫⁻ x in ginibreFrameClippingBox β, g n x^2
      ∂ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0) ≤ M) →
    ∀ᶠ n in atTop, ∀ s : ℝ,
      (∫⁻ x in ginibreFrameClippingBox β, g n x *
        ENNReal.ofReal (Real.exp (eP*ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x))) *
        crossoverSpatialPhysicalRegularStrictMass_with_angularReserve
          k (l n) (W n) x (U n x) (z n) (a n) (ε n) r q s eA
          ∂ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0) ≤
      C*M^(1/2:ℝ)*ENNReal.ofReal (Real.exp (-s/5)) := by
  have hWide : Tendsto (fun n => (W n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hW
  obtain ⟨c,hc,hMass⟩ := exists_tendsto_ginibreFrameTrueTangentMeasure_univ k
    (fun _ => 0) (q₀ := 0) (δ := 1) le_rfl (by norm_num) le_rfl
    (fun _ => le_rfl) (fun _ => by norm_num) tendsto_const_nhds l W hl hWpos hWide hγ hRatio
  let H := γ+1
  have hH : 0 < H := by unfold H; linarith
  let m := ENNReal.ofReal (c/2)
  have hm : m ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos hc)).ne'
  have hLow := hMass.eventually_const_le ((ENNReal.ofReal_lt_ofReal_iff hc).mpr (half_lt_self hc))
  obtain ⟨τ,hτ,HFrame⟩ :=
    exists_lintegral_crossoverSpatialDefectSchurFrameEnvelope_pow_le_of_ratio_le k hH.le hm
  obtain ⟨b,hb,d,K,C,A,hd,hK,hC,hA,HStrict⟩ :=
    exists_crossoverSpatialPhysicalRegularStrictMass_le_with_angularReserve k heA (β:=1) (by norm_num) hτ.le hH
  obtain ⟨β₀,F,hβ₀,hF,HM⟩ := HFrame 2 hK (add_nonneg hC.le heP)
  let f := Real.sqrt (Fintype.card (GinibreHermitianComponent (k+1)):ℝ)
  have hf : 0 < f := by unfold f; rw [card_ginibreHermitianComponent]; positivity
  let β := min 1 (min β₀ (d/f))
  have hβ : 0 < β := lt_min zero_lt_one (lt_min hβ₀ (div_pos hd hf))
  let r := min (1/2) d
  have hr : 0 < r := lt_min (by norm_num) hd
  let ρ := d/2
  have hρ : 0 < ρ := half_pos hd
  obtain ⟨q₀,hq₀,B,hB,Hordinary⟩ := exists_crossoverSpatialOrdinaryRegularMass_with_radialEnergy_le
    k hγ hr (min_le_left _ _) (add_nonneg hC.le heA) hA hC.le hD₀ l W hl hW hRatio
  let q := min q₀ (ρ^2)
  have hq : 0 < q := lt_min hq₀ (sq_pos_of_pos hρ)
  let J₀ := ENNReal.ofReal (Real.exp (D₀/8+(21/2)*(k+1:ℝ)*A₀^2))
  let E := B*J₀*F^(1/2:ℝ)
  have hE : E ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hF)
  refine ⟨β,r,q,hβ,hr,hq,E,hE,?_⟩
  intro z D a ε hSource U hU g hg M hM hG
  let z' (n : ℕ) (i : J[l n]) (j : F[k]) := z n j-(ε n:ℂ)*a n i
  let e (n : ℕ) := |ε n| * Real.sqrt D₀
  have hz : ∀ᶠ n in atTop, 0 ≤ e n ∧ (∀ i j, ‖z' n i j‖ ≤ e n) ∧ (W n:ℝ)*(l n+1:ℝ)*(e n)^2 ≤ D₀ := by
    filter_upwards [hSource] with n hn
    refine ⟨by unfold e; positivity,norm_crossoverSpatial_source_le (z n) (D n) (a n) (ε n) hn.1 hD₀ hn.2.2.2,?_⟩
    unfold e
    rw [mul_pow,sq_abs,Real.sq_sqrt hD₀,← mul_assoc,hn.2.1,one_mul]
  have hOrdinary := Hordinary e z' hz q (min_le_left _ _)
  have hLreal : Tendsto (fun n => (l n+1:ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) ?_
    exact tendsto_natCast_atTop_atTop.comp hl
  have hρsmall : ∀ᶠ n in atTop, ρ+Real.pi/(l n+1:ℝ) ≤ d := by
    have h : Tendsto (fun n => Real.pi/(l n+1:ℝ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,Function.comp_apply,mul_zero] using
        ((tendsto_inv_atTop_zero.comp hLreal).const_mul Real.pi)
    filter_upwards [h.eventually_lt_const (half_pos hd)] with n hn
    unfold ρ
    linarith
  have hAspect := hRatio.eventually_le_const (show γ < H by unfold H; linarith)
  filter_upwards [hSource,hU,hG,hOrdinary,hAspect,hLow,hl.eventually_ge_atTop (max 2 b),hρsmall]
    with n hs hUn hGn hOn hAn hMn hl₀ hρn
  intro s
  let P := (ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0).restrict (ginibreFrameClippingBox β)
  let F₀ (x : X[k,l n]) := ENNReal.ofReal (crossoverSpatialDefectSchurFrameEnvelope x τ K (C+eP))
  let M₀ := crossoverSpatialOrdinaryRegularWeightedMass k (l n) (W n) (z' n) r q (C+eA)
    (crossoverShiftedWishartRadialEnergyWeight r A C)
  let J := ENNReal.ofReal (Real.exp (-s/5))
  have hL₃ : 3 ≤ l n+1 := by have h := (le_max_left 2 b).trans hl₀; omega
  have hLB : b ≤ l n+1 := ((le_max_right _ _).trans hl₀).trans (Nat.le_succ _)
  have hβ₀' : β ≤ β₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hF₂ : (∫⁻ x, F₀ x^2 ∂P) ≤ F := by
    simp only [F₀, ← ENNReal.ofReal_pow (crossoverSpatialDefectSchurFrameEnvelope_nonneg _ _ _ _)]
    exact HM hL₃ (hWpos n) hAn hMn hβ hβ₀'
  have hFM : Measurable F₀ := (measurable_crossoverSpatialDefectSchurFrameEnvelope k (l n) τ K (C+eP)).ennreal_ofReal
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
    (hg n).aemeasurable hFM.aemeasurable
  have hPow (v : ℝ≥0∞) : v^(2:ℝ) = v^2 := ENNReal.rpow_natCast _ 2
  simp only [Pi.mul_apply,hPow] at hCS
  have hCS' := hCS.trans (mul_le_mul' (ENNReal.rpow_le_rpow hGn (by norm_num : (0:ℝ) ≤ 1/2))
    (ENNReal.rpow_le_rpow hF₂ (by norm_num : (0:ℝ) ≤ 1/2)))
  have hM₀ : M₀ ≠ ⊤ := ne_of_lt (hOn.trans_lt hB.lt_top)
  have hPoint (x : X[k,l n]) (hx : x ∈ ginibreFrameClippingBox β) :
      g n x * ENNReal.ofReal (Real.exp (eP*ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x))) *
        crossoverSpatialPhysicalRegularStrictMass_with_angularReserve
          k (l n) (W n) x (U n x) (z n) (a n) (ε n) r q s eA ≤
        (B*J₀*J)*(g n x*F₀ x) := by
    have hx₁ : x ∈ ginibreFrameClippingBox 1 := fun i j ↦ (hx i j).trans (min_le_left _ _)
    have hSize (i : J[l n]) : ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i) ≤ d := by
      refine (ginibreFrameCoordinateSize_le_clipping hβ.le x hx i).trans ?_
      have hb' : β ≤ d/f := (min_le_right _ _).trans (min_le_right _ _)
      change f*β ≤ d
      rw [mul_comm]
      exact (le_div_iff₀ hf).mp hb'
    obtain ⟨hU₁,hU₂⟩ := hUn x hx
    have h := HStrict hL₃ hLB (hWpos n) hAn x hx₁ (z n) (D n) (a n) (ε n) r ρ q hs.1 hs.2.1
      hr.le (min_le_right _ _) hρ.le hρn (min_le_right _ _) hSize hD₀ hs.2.2.1 hs.2.2.2
      (U n x) hU₁ hU₂ hM₀ s
    let E₁ := ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x)
    let P₁ := ENNReal.ofReal (Real.exp (eP*E₁))
    let F₁ := ENNReal.ofReal (crossoverSpatialDefectSchurFrameEnvelope x τ K C)
    have hEnvelope : P₁*F₁ ≤ F₀ x := by
      unfold P₁ F₁ F₀ crossoverSpatialDefectSchurFrameEnvelope
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_comm (Real.exp (eP*E₁)),
        mul_assoc, ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (by unfold ginibrePhysicalSchurFrameEnvelope; positivity)
      refine Real.exp_le_exp.mpr ?_
      dsimp only [E₁]
      nlinarith only [heP]
    have hMass : crossoverSpatialPhysicalRegularStrictMass_with_angularReserve
          k (l n) (W n) x (U n x) (z n) (a n) (ε n) r q s eA ≤ (B*J₀*J)*F₁ := by
      refine (h.trans (mul_le_mul' hOn le_rfl)).trans_eq ?_
      rw [ENNReal.ofReal_mul (crossoverSpatialDefectSchurFrameEnvelope_nonneg _ _ _ _),sub_eq_add_neg,
        Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
      unfold F₁ J J₀
      rw [neg_div]
      ac_rfl
    change g n x * P₁ * _ ≤ _
    refine (mul_le_mul' le_rfl hMass).trans ?_
    calc
      _ = (B*J₀*J)*(g n x*(P₁*F₁)) := by ac_rfl
      _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl hEnvelope)
  refine (setLIntegral_mono' (measurableSet_ginibreFrameClippingBox β) hPoint).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)]
  exact (mul_le_mul' le_rfl hCS').trans_eq (by unfold E J₀; ac_rfl)

theorem exists_eventually_crossoverSpatialCriticalRegularStrictTail_le (k : ℕ)
    {D₀ A₀ γ : ℝ} (hD₀ : 0 ≤ D₀) (hγ : 0 < γ)
    (l W : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hWpos : ∀ n, 0 < W n)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 γ)) :
    ∃ β r q : ℝ, 0 < β ∧ 0 < r ∧ 0 < q ∧
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ (z : (n : ℕ) → F[k] → ℂ) (D : ℕ → M[k]) (a : (n : ℕ) → J[l n] → ℂ) (ε : ℕ → ℝ),
    (∀ᶠ n in atTop, Matrix.diagonal (z n) = (ε n:ℂ) • D n ∧
      (W n:ℝ)*(l n+1:ℝ)*(ε n)^2 = 1 ∧
      (∀ i, ‖a n i‖ ≤ A₀) ∧ (∀ i, ginibreHilbertSchmidtSq (D n-a n i • (1:M[k])) ≤ D₀)) →
    ∀ (U : (n : ℕ) → X[k,l n] → N[k,l n]),
    (∀ᶠ n in atTop, ∀ x ∈ ginibreFrameClippingBox β,
      let V := ginibreRingFrameNormalScale (l n) • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
      (U n x)ᴴ*(U n x) = 1 ∧ (U n x)*(U n x)ᴴ+V*Vᴴ = 1) →
    ∀ (g : (n : ℕ) → X[k,l n] → ℝ≥0∞), (∀ n, Measurable (g n)) →
    ∀ {M : ℝ≥0∞}, M ≠ ⊤ →
    (∀ᶠ n in atTop, (∫⁻ x in ginibreFrameClippingBox β, g n x^2
      ∂ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0) ≤ M) →
    ∀ᶠ n in atTop, ∀ s : ℝ,
      (∫⁻ x in ginibreFrameClippingBox β, g n x *
        crossoverSpatialPhysicalRegularStrictMass k (l n) (W n) x (U n x) (z n) (a n) (ε n) r q s
          ∂ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0) ≤
      C*M^(1/2:ℝ)*ENNReal.ofReal (Real.exp (-s/5)) := by
  obtain ⟨β,r,q,hβ,hr,hq,C,hC,H⟩ :=
    exists_eventually_crossoverSpatialCriticalRegularStrictTail_le_with_energyReserve k
      (eA:=0) (eP:=0) le_rfl le_rfl hD₀ hγ l W hl hW hWpos hRatio
  refine ⟨β,r,q,hβ,hr,hq,C,hC,?_⟩
  simpa only [zero_mul,Real.exp_zero,ENNReal.ofReal_one,mul_one,
    crossoverSpatialPhysicalRegularStrictMass_with_zeroReserve] using H

theorem exists_eventually_crossoverSpatialCriticalRegularEnergyTail_le (k : ℕ)
    {D₀ A₀ γ eA eP : ℝ} (heA : 0 ≤ eA) (heP : 0 ≤ eP)
    (hD₀ : 0 ≤ D₀) (hγ : 0 < γ)
    (l W : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hWpos : ∀ n, 0 < W n)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 γ)) :
    ∃ β r q : ℝ, 0 < β ∧ 0 < r ∧ 0 < q ∧
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ (z : (n : ℕ) → F[k] → ℂ) (D : ℕ → M[k]) (a : (n : ℕ) → J[l n] → ℂ) (ε : ℕ → ℝ),
    (∀ᶠ n in atTop, Matrix.diagonal (z n) = (ε n:ℂ) • D n ∧
      (W n:ℝ)*(l n+1:ℝ)*(ε n)^2 = 1 ∧
      (∀ i, ‖a n i‖ ≤ A₀) ∧ (∀ i, ginibreHilbertSchmidtSq (D n-a n i • (1:M[k])) ≤ D₀)) →
    ∀ (U : (n : ℕ) → X[k,l n] → N[k,l n]),
    (∀ᶠ n in atTop, ∀ x ∈ ginibreFrameClippingBox β,
      let V := ginibreRingFrameNormalScale (l n) • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
      (U n x)ᴴ*(U n x) = 1 ∧ (U n x)*(U n x)ᴴ+V*Vᴴ = 1) →
    ∀ (g : (n : ℕ) → X[k,l n] → ℝ≥0∞), (∀ n, Measurable (g n)) →
    ∀ {M : ℝ≥0∞}, M ≠ ⊤ →
    (∀ᶠ n in atTop, (∫⁻ x in ginibreFrameClippingBox β, g n x^2
      ∂ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0) ≤ M) →
    ∀ᶠ n in atTop, ∀ s b : ℝ,
      (∫⁻ x in ginibreFrameClippingBox β, g n x *
        crossoverSpatialPhysicalRegularStrictMass_on_energyTail
          k (l n) (W n) x (U n x) (z n) (a n) (ε n) r q s eA eP b
          ∂ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0) ≤
      C*M^(1/2:ℝ)*ENNReal.ofReal (Real.exp (-s/5-b)) := by
  obtain ⟨β,r,q,hβ,hr,hq,C,hC,H⟩ :=
    exists_eventually_crossoverSpatialCriticalRegularStrictTail_le_with_energyReserve k
      heA heP hD₀ hγ l W hl hW hWpos hRatio
  refine ⟨β,r,q,hβ,hr,hq,C,hC,?_⟩
  intro z D a ε hSource U hU g hg M hM hG
  filter_upwards [H z D a ε hSource U hU g hg hM hG] with n hn
  intro s b
  have hPoint (x : X[k,l n]) :
      g n x * crossoverSpatialPhysicalRegularStrictMass_on_energyTail
        k (l n) (W n) x (U n x) (z n) (a n) (ε n) r q s eA eP b ≤
      ENNReal.ofReal (Real.exp (-b)) *
        (g n x * ENNReal.ofReal (Real.exp (eP*ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x))) *
          crossoverSpatialPhysicalRegularStrictMass_with_angularReserve
            k (l n) (W n) x (U n x) (z n) (a n) (ε n) r q s eA) := by
    refine (mul_le_mul' le_rfl (crossoverSpatialPhysicalRegularStrictMass_on_energyTail_le
      k (l n) (W n) x (U n x) (z n) (a n) (ε n) r q s eA eP b)).trans_eq ?_
    ac_rfl
  refine (lintegral_mono hPoint).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl (hn s)).trans_eq ?_
  rw [sub_eq_add_neg,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
  ac_rfl

end NHBandPoisson
