module

public import NHBandPoisson.CrossoverSpatialDefectSchurFrameMoments

/-! On the retained positive-frame chart, the normalized physical
radial-angular defect integral vanishes after integrating the
strict Schur variables and the frame, including bounded-moment
frame likelihoods. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Matrix
open scoped ENNReal Topology BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "N[" k "," l "]" => Matrix (J[l] × F[k]) (Fin ((k+1)*l)) ℂ
local notation "I[" k "]" => F[k] × F[k]

theorem norm_crossoverSpatial_source_le {k l : ℕ} (z : F[k] → ℂ)
    (D : M[k]) (a : J[l] → ℂ) (ε : ℝ) (hz : Matrix.diagonal z = (ε:ℂ) • D)
    {A : ℝ} (hA : 0 ≤ A) (hD : ∀ i, ginibreHilbertSchmidtSq (D-a i • (1:M[k])) ≤ A)
    (i : J[l]) (j : F[k]) : ‖z j-(ε:ℂ)*a i‖ ≤ |ε| * Real.sqrt A := by
  let U := D-a i • (1:M[k])
  have hz' : z j = (ε:ℂ)*D j j := by
    have h := congrArg (fun M : M[k] => M j j) hz
    simpa only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul] using h
  have hEntry : U j j = D j j-a i := by simp [U,Matrix.smul_apply,smul_eq_mul]
  rw [hz', ← mul_sub, ← hEntry, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (Real.le_sqrt (norm_nonneg _) hA).mpr
  have h := hD i
  change ginibreHilbertSchmidtSq U ≤ A at h
  rw [ginibreHilbertSchmidtSq_eq_sum] at h
  have hRow : ‖U j j‖^2 ≤ ∑ i, ‖U j i‖^2 :=
    Finset.single_le_sum (f := fun i : F[k] => ‖U j i‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  exact (hRow.trans (Finset.single_le_sum (f := fun i : F[k] => ∑ t, ‖U i t‖^2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j))).trans h

set_option maxHeartbeats 11000000 in
theorem exists_tendsto_crossoverSpatialRetainedDefectMass_below_cutoffs (k : ℕ)
    {D₀ A₀ H ηmin τ : ℝ} (hD₀ : 0 ≤ D₀) (hH : 0 < H) (hτ : 0 ≤ τ)
    {βMax rMax qMax : ℝ} (hβMax : 0 < βMax) (hrMax : 0 < rMax) (hqMax : 0 < qMax)
    (Good : ℕ → ℕ → Prop)
    (HFrame : ∀ {K C : ℝ}, 0 ≤ K → 0 ≤ C →
      ∃ (W₀ : ℕ) (β₀ η₀ : ℝ) (F : ℝ≥0∞), 0 < β₀ ∧ 0 < η₀ ∧ ηmin ≤ η₀ ∧ F ≠ ⊤ ∧
      ∀ {l W : ℕ}, 3 ≤ l+1 → W₀ ≤ W → 0 < W → (l+1:ℝ)/W ≤ η₀ → Good l W →
      ∀ {β : ℝ}, 0 < β → β ≤ β₀ →
      (∫⁻ x : X[k,l] in ginibreFrameClippingBox β,
        ENNReal.ofReal ((crossoverSpatialDefectSchurFrameEnvelope x τ K C)^2)
        ∂ginibreFrameNormalizedTrueTangentMeasure k l W 0) ≤ F) :
    ∃ β η r q : ℝ, 0 < β ∧ 0 < η ∧ 0 < r ∧ 0 < q ∧ min H ηmin ≤ η ∧
    β ≤ βMax ∧ r ≤ rMax ∧ q ≤ qMax ∧
    ∀ (l W : ℕ → ℕ), Tendsto l atTop atTop → Tendsto W atTop atTop →
    (∀ᶠ n in atTop, (l n+1:ℝ) ≤ η*W n) → (∀ᶠ n in atTop, Good (l n) (W n)) →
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
    ∀ s : ℝ, Tendsto (fun n =>
      ∫⁻ x in ginibreFrameClippingBox β, g n x *
        crossoverSpatialPhysicalDefectStrictMass k (l n) (W n) x (U n x) (z n) (a n) (ε n) r q s
          ∂ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0) atTop (𝓝 0) := by
  obtain ⟨b,hb,d,K,B₀,C,A,hd,hK,hB₀,hC,hA,HStrict⟩ :=
    exists_crossoverSpatialPhysicalDefectStrictMass_le k (β := 1) (H₀ := H)
      (by norm_num) hτ hH
  obtain ⟨W₀,β₀,η₀,F,hβ₀,hη₀,hηMin,hF,HM⟩ := HFrame hK hC.le
  let c := Real.sqrt (Fintype.card (GinibreHermitianComponent (k+1)):ℝ)
  let β := min (min 1 βMax) (min β₀ (d/c))
  let η := min H η₀
  let r := min (min (1/2) rMax) d
  let ρ := min (d/2) (Real.sqrt qMax)
  let p := Fintype.card (I[k] ⊕ I[k])
  have hc : 0 < c := by
    unfold c
    apply Real.sqrt_pos_of_pos
    rw [card_ginibreHermitianComponent]
    positivity
  have hβ : 0 < β := lt_min (lt_min zero_lt_one hβMax) (lt_min hβ₀ (div_pos hd hc))
  have hη : 0 < η := lt_min hH hη₀
  have hr : 0 < r := lt_min (lt_min (by norm_num) hrMax) hd
  have hρ : 0 < ρ := lt_min (half_pos hd) (Real.sqrt_pos_of_pos hqMax)
  obtain ⟨q,hq,hqρ,HLimit⟩ :=
    exists_tendsto_crossoverSpatialOrdinaryDefectMass_with_radialEnergy k p hr ((min_le_left _ _).trans (min_le_left _ _)) hρ
      (H := H) hH (B := B₀) (zero_le_one.trans hB₀) hC.le hD₀ hA hC.le
  have hq' : q ≤ qMax := hqρ.trans
    ((pow_le_pow_left₀ hρ.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt hqMax.le))
  refine ⟨β,η,r,q,hβ,hη,hr,hq,min_le_min le_rfl hηMin,
    (min_le_left _ _).trans (min_le_right _ _),(min_le_left _ _).trans (min_le_right _ _),hq',?_⟩
  intro l W hl hW hAspect hGood z D a ε hSource U hU g hg M hM hG s
  let L n := l n+1
  let E n := B₀*(1+(l n+1:ℝ))^2
  let e n := |ε n| * Real.sqrt D₀
  let z' (n : ℕ) (i : J[l n]) (j : F[k]) := z n j-(ε n:ℂ)*a n i
  let G n := crossoverSpatialOrdinaryDefectWeightedMass k (l n) (W n) p (z' n)
    r ρ q (E n) C (crossoverShiftedWishartRadialEnergyWeight r A C)
  let μ n := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0
  let P n := (μ n).restrict (ginibreFrameClippingBox β)
  let F₀ (n : ℕ) (x : X[k,l n]) := ENNReal.ofReal (crossoverSpatialDefectSchurFrameEnvelope x τ K C)
  let C₀ := ENNReal.ofReal (Real.exp (D₀/8+(21/2)*(k+1:ℝ)*A₀^2-s/5))
  let J₀ := C₀*(M^(1/2:ℝ)*F^(1/2:ℝ))
  have hJ₀ : J₀ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hM)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hF))
  have hAspect₀ : ∀ᶠ n in atTop, (l n+1:ℝ) ≤ H*(W n:ℝ) := by
    filter_upwards [hAspect] with n hn
    exact hn.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hz : ∀ᶠ n in atTop, 0 ≤ e n ∧ ∀ i j, ‖z' n i j‖ ≤ e n := by
    filter_upwards [hSource] with n hs
    exact ⟨by unfold e; positivity,
      norm_crossoverSpatial_source_le (z n) (D n) (a n) (ε n) hs.1 hD₀ hs.2.2.2⟩
  have hScale : ∀ᶠ n in atTop, (W n:ℝ)*(l n+1:ℝ)*(e n)^2 ≤ D₀ := by
    filter_upwards [hSource] with n hs
    unfold e
    rw [mul_pow, sq_abs, Real.sq_sqrt hD₀, ← mul_assoc, hs.2.1, one_mul]
  have hL₃ : ∀ᶠ n in atTop, 3 ≤ l n+1 := by
    filter_upwards [hl.eventually_ge_atTop 3] with n hn
    omega
  have hG₀ : Tendsto G atTop (𝓝 0) := HLimit l W hW hL₃ hAspect₀ e z' hz hScale
  have hUpper : Tendsto (fun n => G n*J₀) atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hG₀ (Or.inr hJ₀)
  have hLRatio : Tendsto (fun n => (l n+1:ℝ)) atTop atTop := by
    have h : Tendsto (fun n => (l n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hl
    exact tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (zero_le_one : (0:ℝ) ≤ 1)) h
  have hρsmall : ∀ᶠ n in atTop, ρ+Real.pi/(l n+1:ℝ) ≤ d := by
    have h : Tendsto (fun n => Real.pi/(l n+1:ℝ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,Function.comp_apply,mul_zero] using
        ((tendsto_inv_atTop_zero.comp hLRatio).const_mul Real.pi)
    filter_upwards [h.eventually_lt_const (half_pos hd)] with n hn
    have hrho : ρ ≤ d/2 := min_le_left _ _
    linarith
  have hβ₁ : β ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hβ₀' : β ≤ β₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hSize (n : ℕ) (x : X[k,l n]) (hx : x ∈ ginibreFrameClippingBox β) (i : J[l n]) :
      ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i) ≤ d := by
    have h := ginibreFrameCoordinateSize_le_clipping hβ.le x hx i
    have hC : β ≤ d/c := (min_le_right _ _).trans (min_le_right β₀ (d/c))
    exact h.trans (by
      change c*β ≤ d
      rw [mul_comm]
      exact (le_div_iff₀ hc).mp hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [hSource,hAspect,hGood,hU,hG,hL₃,hl.eventually_ge_atTop b,
    hW.eventually_ge_atTop (max 1 W₀),hρsmall,hG₀.eventually_lt_const (by norm_num : (0:ℝ≥0∞)<1)]
    with n hs hn hGoodn hUn hGn hLn hbLn hWn hρn hGn₀
  have hWpos : 0 < W n := zero_lt_one.trans_le ((le_max_left _ _).trans hWn)
  have hRatio : (l n+1:ℝ)/W n ≤ η :=
    (div_le_iff₀ (Nat.cast_pos.mpr hWpos)).mpr hn
  have hF₂ : (∫⁻ x, F₀ n x^2 ∂P n) ≤ F := by
    simp only [F₀, ← ENNReal.ofReal_pow (crossoverSpatialDefectSchurFrameEnvelope_nonneg _ _ _ _)]
    exact HM hLn ((le_max_right _ _).trans hWn) hWpos (hRatio.trans (min_le_right _ _)) hGoodn hβ hβ₀'
  have hFM : Measurable (F₀ n) := (measurable_crossoverSpatialDefectSchurFrameEnvelope k (l n) τ K C).ennreal_ofReal
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq (P n) Real.HolderConjugate.two_two
    (hg n).aemeasurable hFM.aemeasurable
  have hPow (v : ℝ≥0∞) : v^(2:ℝ) = v^2 := ENNReal.rpow_natCast v 2
  simp only [Pi.mul_apply, hPow] at hCS
  have hCS' := hCS.trans (mul_le_mul' (ENNReal.rpow_le_rpow hGn (by norm_num : (0:ℝ) ≤ 1/2))
    (ENNReal.rpow_le_rpow hF₂ (by norm_num : (0:ℝ) ≤ 1/2)))
  have hPoint (x : X[k,l n]) (hx : x ∈ ginibreFrameClippingBox β) :
      crossoverSpatialPhysicalDefectStrictMass k (l n) (W n) x (U n x) (z n) (a n) (ε n) r q s ≤
        G n*C₀*F₀ n x := by
    have hx₁ : x ∈ ginibreFrameClippingBox 1 := fun i j => (hx i j).trans hβ₁
    have ⟨hU₁,hU₂⟩ := hUn x hx
    have h := HStrict hLn (hbLn.trans (Nat.le_succ _)) hWpos (hRatio.trans (min_le_left _ _)) x hx₁
      (z n) (D n) (a n) (ε n) r ρ q hs.1 hs.2.1 hr.le (min_le_right _ _) hρ.le hρn
      (hSize n x hx) hD₀ hs.2.2.1 hs.2.2.2 (U n x) hU₁ hU₂
      (ne_of_lt (hGn₀.trans ENNReal.one_lt_top)) s
    refine h.trans_eq ?_
    change G n*ENNReal.ofReal (crossoverSpatialDefectSchurFrameEnvelope x τ K C *
      Real.exp (D₀/8+(21/2)*(k+1:ℝ)*A₀^2-s/5)) = _
    rw [ENNReal.ofReal_mul (crossoverSpatialDefectSchurFrameEnvelope_nonneg _ _ _ _)]
    dsimp only [F₀,C₀]
    ac_rfl
  have hPt (x : X[k,l n]) (hx : x ∈ ginibreFrameClippingBox β) :
      g n x * crossoverSpatialPhysicalDefectStrictMass k (l n) (W n) x (U n x) (z n) (a n) (ε n) r q s ≤
        (G n*C₀)*(g n x*F₀ n x) :=
    (mul_le_mul' le_rfl (hPoint x hx)).trans_eq (by ac_rfl)
  refine (setLIntegral_mono' (measurableSet_ginibreFrameClippingBox β) hPt).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top
    (ne_of_lt (hGn₀.trans ENNReal.one_lt_top)) ENNReal.ofReal_ne_top)]
  exact (mul_le_mul' le_rfl hCS').trans_eq (by unfold J₀; rw [mul_assoc])

set_option maxHeartbeats 11000000 in
theorem exists_tendsto_crossoverSpatialRetainedDefectMass_of_frameMoments (k : ℕ)
    {D₀ A₀ H ηmin τ : ℝ} (hD₀ : 0 ≤ D₀) (hH : 0 < H) (hτ : 0 ≤ τ)
    (Good : ℕ → ℕ → Prop)
    (HFrame : ∀ {K C : ℝ}, 0 ≤ K → 0 ≤ C →
      ∃ (W₀ : ℕ) (β₀ η₀ : ℝ) (F : ℝ≥0∞), 0 < β₀ ∧ 0 < η₀ ∧ ηmin ≤ η₀ ∧ F ≠ ⊤ ∧
      ∀ {l W : ℕ}, 3 ≤ l+1 → W₀ ≤ W → 0 < W → (l+1:ℝ)/W ≤ η₀ → Good l W →
      ∀ {β : ℝ}, 0 < β → β ≤ β₀ →
      (∫⁻ x : X[k,l] in ginibreFrameClippingBox β,
        ENNReal.ofReal ((crossoverSpatialDefectSchurFrameEnvelope x τ K C)^2)
        ∂ginibreFrameNormalizedTrueTangentMeasure k l W 0) ≤ F) :
    ∃ β η r q : ℝ, 0 < β ∧ 0 < η ∧ 0 < r ∧ 0 < q ∧ min H ηmin ≤ η ∧
    ∀ (l W : ℕ → ℕ), Tendsto l atTop atTop → Tendsto W atTop atTop →
    (∀ᶠ n in atTop, (l n+1:ℝ) ≤ η*W n) → (∀ᶠ n in atTop, Good (l n) (W n)) →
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
    ∀ s : ℝ, Tendsto (fun n =>
      ∫⁻ x in ginibreFrameClippingBox β, g n x *
        crossoverSpatialPhysicalDefectStrictMass k (l n) (W n) x (U n x) (z n) (a n) (ε n) r q s
          ∂ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0) atTop (𝓝 0) := by
  obtain ⟨β,η,r,q,hβ,hη,hr,hq,hηH,_,_,_,hTail⟩ :=
    exists_tendsto_crossoverSpatialRetainedDefectMass_below_cutoffs k hD₀ hH hτ
      (βMax:=1) (rMax:=1) (qMax:=1) zero_lt_one zero_lt_one zero_lt_one Good HFrame
  exact ⟨β,η,r,q,hβ,hη,hr,hq,hηH,hTail⟩

set_option maxHeartbeats 11000000 in
theorem exists_tendsto_crossoverSpatialRetainedDefectMass (k : ℕ) {D₀ A₀ : ℝ}
    (hD₀ : 0 ≤ D₀) :
    ∃ β η r q : ℝ, 0 < β ∧ 0 < η ∧ 0 < r ∧ 0 < q ∧
    ∀ (l W : ℕ → ℕ), Tendsto l atTop atTop → Tendsto W atTop atTop →
    (∀ᶠ n in atTop, (l n+1:ℝ) ≤ η*W n) →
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
    ∀ s : ℝ, Tendsto (fun n =>
      ∫⁻ x in ginibreFrameClippingBox β, g n x *
        crossoverSpatialPhysicalDefectStrictMass k (l n) (W n) x (U n x) (z n) (a n) (ε n) r q s
          ∂ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0) atTop (𝓝 0) := by
  obtain ⟨τ,hτ,HFrame⟩ := exists_lintegral_crossoverSpatialDefectSchurFrameEnvelope_pow_le k
  have hFrame {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) :=
    HFrame 2 hK hC
  obtain ⟨β,η,r,q,hβ,hη,hr,hq,_,hLim⟩ :=
    exists_tendsto_crossoverSpatialRetainedDefectMass_of_frameMoments k (A₀ := A₀)
      (H := 1) (ηmin := 0) hD₀ (by norm_num) hτ.le (fun _ _ => True) (by
        intro K C hK hC
        obtain ⟨W₀,β₀,η₀,F,hβ₀,hη₀,hF,hMom⟩ := hFrame hK hC
        refine ⟨W₀,β₀,η₀,F,hβ₀,hη₀,hη₀.le,hF,?_⟩
        intro l W hL hW₀ hW hRatio _ β hβ hCut
        exact hMom hL hW₀ hW hRatio hβ hCut)
  refine ⟨β,η,r,q,hβ,hη,hr,hq,?_⟩
  intro l W hl hW hAspect
  exact hLim l W hl hW hAspect (.of_forall fun _ => trivial)

end NHBandPoisson
