module

public import NHBandPoisson.CrossoverBulkHeatNormalizedReference
public import NHBandPoisson.CrossoverBulkNormalizedScalarMeasurable
public import NHBandPoisson.CrossoverBulkPositiveClippedExponentialEnergy
public import NHBandPoisson.CrossoverBulkRadialExponentialEnergy
public import NHBandPoisson.CrossoverBulkScalarFactorWeightedReference

/-! The moving-bulk scalar correction is constant in the mean under
the radial exponential and the actual retained compact and positive
likelihoods. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology BigOperators ENNReal Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

variable {k : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "G" => ComplexUnitary F
local notation "M" => Matrix F F ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "V[" l "]" => (J[l]×(F×F)→ℝ)

private theorem lintegral_withDensity_le_add_sq
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d g : Ω→ℝ≥0∞}
    (hd : Measurable d) (hg : Measurable g) :
    (∫⁻ x,g x ∂μ.withDensity d)≤(∫⁻ x,(d x)^2 ∂μ)+(∫⁻ x,(g x)^2 ∂μ) := by
  rw [lintegral_withDensity_eq_lintegral_mul μ hd hg,← lintegral_add_left (hd.pow_const 2)]
  apply lintegral_mono
  intro x
  change d x*g x≤(d x)^2+(g x)^2
  rcases le_total (d x) (g x) with h|h
  · exact ((mul_le_mul' h le_rfl).trans_eq (by rw [pow_two])).trans le_add_self
  · exact ((mul_le_mul' le_rfl h).trans_eq (by rw [pow_two])).trans le_self_add

set_option maxHeartbeats 16000000 in
theorem exists_crossoverBulkHeatScalarFactor_weighted_limit_with_integrable
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ n,δ≤1-‖a n‖^2)
    (r L : ℕ→ℕ) (hr : Tendsto r atTop atTop) (hL : Tendsto L atTop atTop)
    (hRatio : Tendsto (fun n ↦ (L n+2:ℝ)/((r n+1:ℕ):ℝ)) atTop (𝓝 τ)) :
    let l n := 1+L n
    let W n := r n+1
    let t n := crossoverBulkCompactHeatStep (W n) (‖a n‖^2)
    let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
    let μ n := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n) (W n) (k+1))
    ∀ (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (‖a n‖^2) (W n:ℝ)).PosDef)
      (anchor : ∀ n,(J[l n]→G)→G), (∀ n,Measurable (anchor n)) →
    let κ n := ginibreFrameHierarchicalLaw (l n) (‖a n‖^2) (W n) (hK n) (k+1)
    let ρ n := (μ n).prod ((ν n).prod (κ n))
    ∃ (εU ε₀ : ℝ) (ζ : G→M) (Z : ∀ n,(J[l n]→G)→V[l n]) (b : ℕ→ℝ) (c : ℂ),
      0<εU ∧ 0<ε₀ ∧ Measurable ζ ∧ (∀ n,Measurable (Z n)) ∧
      CrossoverBulkCompactChartData (k+1) l (fun n ↦ ‖a n‖^2) εU ζ Z ∧
      (∀ n,0<b n) ∧ Tendsto b atTop (𝓝 0) ∧
      ∀ εP,0<εP → εP≤ε₀ →
      let B n := crossoverBulkRetainedNormalizedChart (k:=k) (anchor n) (Z n) (b n)
      let E n := (J[l n]→M)×((J[l n]→G)×(Fin (l n)→X))
      let g (n : ℕ) (x : J[l n]→M) := ENNReal.ofReal (Real.exp
        (crossoverBulkShiftedScalarFirstTrace (a n) x).re)
      let w (n : ℕ) (x : J[l n]→G) := ENNReal.ofReal
        ({y | ∀ i,ginibreAngularStepEnergy (y i)<εU}.indicator (fun y ↦ Real.exp
          (crossoverCompactChartLogAmplitude (t n) (W n) (‖a n‖^2) (Z n y) (ζ ∘ y) y)) x)
      let p n := crossoverBulkPositiveClippedReferenceDensity (k:=k) (l:=l n) εP (‖a n‖^2) (W n:ℝ)
      let d (n : ℕ) (z : E n) := g n z.1*(w n z.2.1*p n z.2.2)
      let f (n : ℕ) (z : E n) := crossoverBulkNormalizedScalarFactor (a n)
        (ginibreFrameCloseCoordinates (k:=k+1) z.2.2) (anchor n z.2.1) (Z n z.2.1) z.1
      (∀ n,Measurable (w n)) ∧
      (∃ D≥(0:ℝ),∀ᶠ n in atTop,Integrable (fun x ↦ ((w n x).toReal)^2) (ν n) ∧
        (∫ x,((w n x).toReal)^2 ∂ν n)≤D) ∧
      (∀ n,MeasurableSet (B n)) ∧
      (∃ C R : ℝ≥0∞, C≠⊤ ∧ R≠⊤ ∧ ∀ᶠ n in atTop,
        ((μ n).withDensity (g n)) univ*((ν n).withDensity (w n)) univ≤C ∧
        ((ρ n).withDensity (d n)) univ≤R) ∧
      (∀ᶠ n in atTop,((ρ n).withDensity (d n)) univ≠⊤ ∧
        Integrable (fun z ↦ (B n).indicator (f n) z-Complex.exp c) ((ρ n).withDensity (d n))) ∧
      Tendsto (fun n ↦ ∫ z,‖(B n).indicator (f n) z-Complex.exp c‖ ∂(ρ n).withDensity (d n))
        atTop (𝓝 0) := by
  intro l W t ν μ hK anchor hAnchor κ ρ
  let q n := ‖a n‖^2
  obtain ⟨ε,ζ,Z,D,b,c,H,hε,hζ,hZ,hChart,hD,hb,hb₀,hH,_,hw,hW₂,hAngular,hMeas,hExit,hProb,hEnv⟩ :=
    exists_crossoverBulkHeatNormalizedScalarFactor_with_chart (k:=k) hδ hδ₁ hτ a a₀ ha hA hBulk r L hr hL
      hRatio hK anchor hAnchor
  obtain ⟨N₁,ε₁,B₁,hε₁,hB₁,hPosEnergy⟩ := exists_lintegral_exp_crossoverBulkClippedPositiveEnergy_le
    (H:=τ+1) hδ hδ₁ (A:=6*H) (by positivity) k
  obtain ⟨ε₂,B₂,hε₂,hB₂,hPos₂⟩ := exists_lintegral_sq_crossoverBulkPositiveClippedReferenceDensity_le
    (H:=τ+1) hδ hδ₁ k
  refine ⟨ε,min ε₁ ε₂,ζ,Z,b,c,hε,lt_min hε₁ hε₂,hζ,hZ,hChart,hb,hb₀,?_⟩
  intro εP hεP hεP₀ B E g w p d f
  let η n := ginibreScaledWishartLaw (W n) (W n) (k+1)
  let : ∀ n,IsProbabilityMeasure (η n) := fun n ↦ isProbabilityMeasure_ginibreScaledWishartLaw_self _ _
  let : ∀ n,IsProbabilityMeasure (μ n) := fun n ↦ inferInstanceAs
    (IsProbabilityMeasure (Measure.pi (fun _ : J[l n] ↦ η n)))
  let : ∀ n,IsProbabilityMeasure (κ n) := fun n ↦ isProbabilityMeasure_ginibreFrameHierarchicalLaw _ _ (hK n) _
  have hW (n : ℕ) : 0<W n := Nat.succ_pos _
  have hTime (n : ℕ) : 0<t n := crossoverBulkCompactHeatStep_pos
    (by exact_mod_cast hW n) (by linarith only [hBulk n,hδ])
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge _ (hTime n) _
  let Y n (x : J[l n]→G) := crossoverCenterPhysicalAngularLog (anchor n x) (Z n x)
  have hY n : Measurable (Y n) := by
    let F₀ (z : G×V[l n]) := crossoverCenterPhysicalAngularLog z.1 z.2
    have hF₀ : Measurable F₀ := measurable_crossoverCenterPhysicalAngularLog (k:=k) (l:=l n)
    let m (x : J[l n]→G) : G×V[l n] := (anchor n x,Z n x)
    change Measurable (F₀ ∘ m)
    exact hF₀.comp ((hAnchor n).prodMk (hZ n))
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_add_left _ _) hL
  have hWide : Tendsto W atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_succ (r n)) hr
  have hRat : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((r n+1:ℕ):ℝ)) atTop (𝓝 τ) := by
    apply hRatio.congr
    intro n
    congr 1
    simp only [l,Nat.cast_add,Nat.cast_one]
    ring
  have hRat' : ∀ᶠ n in atTop,(l n+1:ℝ)/W n≤τ+1 := by
    filter_upwards [hRat.eventually_le_const (show τ<τ+1 by linarith)] with n hn
    change ((l n+1:ℕ):ℝ)/(W n:ℝ)≤τ+1 at hn
    simpa only [Nat.cast_add,Nat.cast_one] using hn
  have hg n : Measurable (g n) := ((Complex.measurable_re.comp
    (measurable_crossoverBulkShiftedScalarFirstTrace (k:=k) (l:=l n) (a n))).exp).ennreal_ofReal
  have hw' n : Measurable (w n) := (hw n).ennreal_ofReal
  have hp n : Measurable (p n) := measurable_crossoverBulkPositiveClippedReferenceDensity _ _ _
  obtain ⟨B₃,hB₃,hRad₂⟩ := exists_eventually_lintegral_exp_crossoverBulkRadialEnergy_le
    (A:=0) (s:=2) hδ hδ₁ le_rfl (by norm_num) k a a₀ ha hA (.of_forall hBulk) l r hl hr hRat
  have hG₂ : ∀ᶠ n in atTop,(∫⁻ x,(g n x)^2 ∂μ n)≤B₃ := by
    filter_upwards [hRad₂] with n hn
    have hEq (x : J[l n]→M) : (g n x)^2 =
        ENNReal.ofReal (Real.exp (2*(crossoverBulkShiftedScalarFirstTrace (a n) x).re)) := by
      unfold g
      rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul,Nat.cast_ofNat]
    simpa only [hEq,zero_mul,add_zero] using hn
  obtain ⟨B₄,hB₄,hRad⟩ := exists_eventually_lintegral_exp_crossoverBulkRadialEnergy_le
    (A:=2*H) (s:=1) hδ hδ₁ (by positivity) zero_le_one k a a₀ ha hA (.of_forall hBulk) l r hl hr hRat
  have hRadTilt : ∀ᶠ n in atTop,(∫⁻ x,ENNReal.ofReal (Real.exp
    ((2*H)*ginibreWishartFieldClippedOperatorEnergy x)) ∂(μ n).withDensity (g n))≤B₄ := by
    filter_upwards [hRad] with n hn
    let F₀ (x : J[l n]→M) := ENNReal.ofReal (Real.exp ((2*H)*ginibreWishartFieldClippedOperatorEnergy x))
    have hF₀ : Measurable F₀ := (measurable_ginibreWishartFieldClippedOperatorEnergy.const_mul _).exp.ennreal_ofReal
    change (∫⁻ x,F₀ x ∂(μ n).withDensity (g n))≤B₄
    rw [lintegral_withDensity_eq_lintegral_mul (μ n) (hg n) hF₀]
    have hEq (x : J[l n]→M) : (g n*F₀) x=ENNReal.ofReal (Real.exp
        ((crossoverBulkShiftedScalarFirstTrace (a n) x).re+(2*H)*ginibreWishartFieldClippedOperatorEnergy x)) := by
      unfold g F₀
      rw [Pi.mul_apply,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    simpa only [hEq,one_mul] using hn
  let v (n : ℕ) (x : J[l n]→G) := {y | ∀ i,ginibreAngularStepEnergy (y i)<ε}.indicator
    (fun y ↦ Real.exp (crossoverCompactChartLogAmplitude (t n) (W n:ℝ) (q n) (Z n y) (ζ ∘ y) y)) x
  have hRealW (n : ℕ) (x : J[l n]→G) : 0≤v n x :=
    indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) x
  have hWₘ : ∀ᶠ n in atTop,(∫⁻ x,(w n x)^2 ∂ν n)≤ENNReal.ofReal D := by
    filter_upwards [hW₂] with n hn
    have hEq (x : J[l n]→G) : (w n x)^2=ENNReal.ofReal ((v n x)^2) :=
      (ENNReal.ofReal_pow (hRealW n x) 2).symm
    simp only [hEq]
    rw [← ofReal_integral_eq_lintegral_ofReal (show Integrable (fun x ↦ (v n x)^2) (ν n) from hn.1)
      (.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hn.2
  obtain ⟨B₅,_,hAng⟩ := hAngular (8*H) (by positivity)
  have hAngTilt : ∀ᶠ n in atTop,(∫⁻ x,ENNReal.ofReal (Real.exp
    ((4*H)*∑ i,‖Y n x i‖^2)) ∂(ν n).withDensity (w n))≤ENNReal.ofReal D+ENNReal.ofReal B₅ := by
    filter_upwards [hAng,hWₘ] with n hn hw₀
    let u (x : J[l n]→G) := ENNReal.ofReal (Real.exp ((4*H)*∑ i,‖Y n x i‖^2))
    have hU (i : J[l n]) : Measurable (fun x : J[l n]→G ↦ ‖Y n x i‖^2) := by
      have hEval : Measurable (fun x : J[l n]→M ↦ x i) := measurable_pi_apply i
      exact ((hEval.comp (hY n)).norm).pow_const 2
    have hu : Measurable u := ((Finset.measurable_sum _ fun i _ ↦ hU i).const_mul _).exp.ennreal_ofReal
    refine (lintegral_withDensity_le_add_sq (ν n) (hw' n) hu).trans (add_le_add hw₀ ?_)
    have hEq (x : J[l n]→G) : (u x)^2=ENNReal.ofReal (Real.exp ((8*H)*∑ i,‖Y n x i‖^2)) := by
      unfold u
      rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul,Nat.cast_ofNat]
      congr 2
      ring
    simpa only [hEq,Y] using hn
  have hBounds (n : ℕ) : 0≤q n ∧ q n≤1-δ := ⟨sq_nonneg _,by unfold q; linarith only [hBulk n]⟩
  have hPosTilt : ∀ᶠ n in atTop,(∫⁻ x,ENNReal.ofReal (Real.exp ((6*H)*ginibreFrameFieldEnergy
      (ginibreFrameCloseCoordinates (k:=k+1) x))) ∂(κ n).withDensity (p n))≤B₁ := by
    filter_upwards [hl.eventually_ge_atTop 2,hWide.eventually_ge_atTop N₁,hRat'] with n hLen hW₁ hR
    exact hPosEnergy (by omega : 3≤l n+1) hW₁ (hW n) hR (hBounds n).1 (hBounds n).2 hεP
      (hεP₀.trans (min_le_left _ _)) (hK n)
  have hP₂ : ∀ᶠ n in atTop,(∫⁻ x,(p n x)^2 ∂κ n)≤B₂ := by
    filter_upwards [hl.eventually_ge_atTop 2,hRat'] with n hLen hR
    exact hPos₂ (by omega : 3≤l n+1) (hBounds n).1 (hBounds n).2 (by exact_mod_cast hW n) hεP
      (hεP₀.trans (min_le_right _ _)) hR (hK n)
  have hF n : Measurable (f n) := measurable_crossoverBulkNormalizedScalarFactor_comp
    (k:=k) (l:=l n) (a n)
    (measurable_ginibreFrameCloseCoordinates.comp (measurable_snd.comp measurable_snd))
    ((hAnchor n).comp (measurable_fst.comp measurable_snd))
    ((hZ n).comp (measurable_fst.comp measurable_snd)) measurable_fst
  have hSmall : ∀ᶠ n in atTop,∀ z∈B n,∀ i,‖z.1 i-1‖≤1 := by
    filter_upwards [hb₀.eventually_le_const zero_lt_one] with n hn z hz i
    exact ((crossoverBulkPhysicalChartSize_bounds (k:=k)
      (ginibreFrameCloseCoordinates (k:=k+1) z.2.2) z.1 (Y n z.2.1) i).2.1.trans (hz.2 i)).trans hn
  have hW₂' : ∀ᶠ n in atTop,Integrable (fun x ↦ ((w n x).toReal)^2) (ν n) ∧
      (∫ x,((w n x).toReal)^2 ∂ν n)≤D := by
    filter_upwards [hW₂] with n hn
    have hEq (x : J[l n]→G) : (w n x).toReal=v n x := ENNReal.toReal_ofReal (hRealW n x)
    have hFun : (fun x ↦ ((w n x).toReal)^2)=(fun x ↦ (v n x)^2) :=
      funext fun x ↦ congrArg (fun u : ℝ ↦ u^2) (hEq x)
    rw [hFun]
    exact hn
  have hMass {Ω : Type} [MeasurableSpace Ω] (μ₀ : Measure Ω) [IsProbabilityMeasure μ₀]
      {g₀ : Ω→ℝ≥0∞} (hg₀ : Measurable g₀) {P : ℝ≥0∞} (hP : (∫⁻ x,(g₀ x)^2 ∂μ₀)≤P) :
      (μ₀.withDensity g₀) univ≤P^(1/2:ℝ) := by
    have h := withDensity_apply_le_lintegral_sq_mul_measure_sqrt μ₀ hg₀ MeasurableSet.univ
    rw [measure_univ (μ:=μ₀),ENNReal.one_rpow,mul_one] at h
    exact h.trans (ENNReal.rpow_le_rpow hP (by norm_num))
  let C := B₃^(1/2:ℝ)*(ENNReal.ofReal D)^(1/2:ℝ)
  let R := C*B₂^(1/2:ℝ)
  have hC : C≠⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB₃)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  have hR : R≠⊤ := ENNReal.mul_ne_top hC (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB₂)
  have hBound : ∀ᶠ n in atTop,((μ n).withDensity (g n)) univ*((ν n).withDensity (w n)) univ≤C ∧
      ((ρ n).withDensity (d n)) univ≤R := by
    filter_upwards [hG₂,hWₘ,hP₂] with n hn hwₙ hpₙ
    have hCₙ := mul_le_mul' (hMass (μ n) (hg n) hn) (hMass (ν n) (hw' n) hwₙ)
    refine ⟨hCₙ,?_⟩
    have hwp : Measurable (fun z : (J[l n]→G)×(Fin (l n)→X) ↦ w n z.1*p n z.2) :=
      ((hw' n).comp measurable_fst).mul ((hp n).comp measurable_snd)
    have hProd :
        (ρ n).withDensity (d n)=((μ n).withDensity (g n)).prod
          (((ν n).withDensity (w n)).prod ((κ n).withDensity (p n))) := by
      rw [prod_withDensity (hw' n) (hp n)]
      exact (prod_withDensity (hg n) hwp).symm
    let : SFinite (((ν n).withDensity (w n)).prod ((κ n).withDensity (p n))) := by
      rw [prod_withDensity (hw' n) (hp n)]
      exact Measure.withDensity.instSFinite
    rw [hProd,← univ_prod_univ,Measure.prod_prod,← univ_prod_univ,Measure.prod_prod,← mul_assoc]
    exact mul_le_mul' hCₙ (hMass (κ n) (hp n) hpₙ)
  refine ⟨hw',⟨D,hD,hW₂'⟩,hMeas,⟨C,R,hC,hR,hBound⟩,?_⟩
  exact tendsto_integral_norm_crossoverBulkScalarFactor_weightedReference_with_integrable
    (k:=k) l μ ν κ Y hY g w p hg hw' hp hB₃ ENNReal.ofReal_ne_top hB₂ hB₄
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩) hB₁ hG₂ hWₘ hP₂
    hH hRadTilt hAngTilt hPosTilt B f (Complex.exp c) hMeas hF hSmall hEnv hProb

theorem exists_crossoverBulkHeatScalarFactor_weighted_limit
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ n,δ≤1-‖a n‖^2)
    (r L : ℕ→ℕ) (hr : Tendsto r atTop atTop) (hL : Tendsto L atTop atTop)
    (hRatio : Tendsto (fun n ↦ (L n+2:ℝ)/((r n+1:ℕ):ℝ)) atTop (𝓝 τ)) :
    let l n := 1+L n
    let W n := r n+1
    let t n := crossoverBulkCompactHeatStep (W n) (‖a n‖^2)
    let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
    let μ n := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n) (W n) (k+1))
    ∀ (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (‖a n‖^2) (W n:ℝ)).PosDef)
      (anchor : ∀ n,(J[l n]→G)→G), (∀ n,Measurable (anchor n)) →
    let κ n := ginibreFrameHierarchicalLaw (l n) (‖a n‖^2) (W n) (hK n) (k+1)
    let ρ n := (μ n).prod ((ν n).prod (κ n))
    ∃ (εU ε₀ : ℝ) (ζ : G→M) (Z : ∀ n,(J[l n]→G)→V[l n]) (b : ℕ→ℝ) (c : ℂ),
      0<εU ∧ 0<ε₀ ∧ Measurable ζ ∧ (∀ n,Measurable (Z n)) ∧
      (∀ n,0<b n) ∧ Tendsto b atTop (𝓝 0) ∧
      ∀ εP,0<εP → εP≤ε₀ →
      let B n := crossoverBulkRetainedNormalizedChart (k:=k) (anchor n) (Z n) (b n)
      let E n := (J[l n]→M)×((J[l n]→G)×(Fin (l n)→X))
      let g (n : ℕ) (x : J[l n]→M) := ENNReal.ofReal (Real.exp
        (crossoverBulkShiftedScalarFirstTrace (a n) x).re)
      let w (n : ℕ) (x : J[l n]→G) := ENNReal.ofReal
        ({y | ∀ i,ginibreAngularStepEnergy (y i)<εU}.indicator (fun y ↦ Real.exp
          (crossoverCompactChartLogAmplitude (t n) (W n) (‖a n‖^2) (Z n y) (ζ ∘ y) y)) x)
      let p n := crossoverBulkPositiveClippedReferenceDensity (k:=k) (l:=l n) εP (‖a n‖^2) (W n:ℝ)
      let d (n : ℕ) (z : E n) := g n z.1*(w n z.2.1*p n z.2.2)
      let f (n : ℕ) (z : E n) := crossoverBulkNormalizedScalarFactor (a n)
        (ginibreFrameCloseCoordinates (k:=k+1) z.2.2) (anchor n z.2.1) (Z n z.2.1) z.1
      Tendsto (fun n ↦ ∫ z,‖(B n).indicator (f n) z-Complex.exp c‖ ∂(ρ n).withDensity (d n))
        atTop (𝓝 0) := by
  intro l W t ν μ hK anchor hAnchor κ ρ
  obtain ⟨ε,ε₀,ζ,Z,b,c,hε,hε₀,hζ,hZ,_,hb,hb₀,hLimit⟩ :=
    exists_crossoverBulkHeatScalarFactor_weighted_limit_with_integrable (k:=k)
      hδ hδ₁ hτ a a₀ ha hA hBulk r L hr hL hRatio hK anchor hAnchor
  refine ⟨ε,ε₀,ζ,Z,b,c,hε,hε₀,hζ,hZ,hb,hb₀,fun εP hεP hCut ↦ ?_⟩
  exact (hLimit εP hεP hCut).2.2.2.2.2

end NHBandPoisson
