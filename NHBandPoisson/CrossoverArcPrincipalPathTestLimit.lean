module

public import NHBandPoisson.CrossoverArcGaugedPathTest
public import NHBandPoisson.CrossoverArcPrincipalShortArcMoment

/-! A bounded test of the log-mass path survives the change of chart and
the signed winding limit for the interval-marked spatial cofactor. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal ProbabilityTheory ComplexConjugate

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "I" => (ℝ×P)×(ℝ×P)
local notation "Ω[" l "]" => (Fin (l+1)→ℝ) × (Fin (l+1)→ℝ)

def crossoverArcContinuumPathTestMoment (T : ℝ≥0) (d : ℝ) (w : ℂ) (ψ : P→ℂ) : ℂ :=
  let μ := (crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverBrownianBridgePathLaw T)
  let r := (Real.sqrt (T:ℝ):ℂ)*w
  let s := (Real.sqrt (T:ℝ):ℂ)*conj w
  Complex.exp ((d*‖w‖^2:ℝ):ℂ)*
    (∑' m : ℤ,∫ p,(-1:ℂ)^m*(Complex.exp (-2*(Real.pi:ℂ)^2*(m:ℂ)^2/(T:ℂ))*
      (ψ p.1*crossoverArcBridgeResponse r s d m p)) ∂μ)

theorem exists_tendsto_crossoverArcPhysicalCompanionWindingMomentPathTest_withIntensity
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (ψ : P→ℂ) (hψ : Continuous ψ) (hBd : ∀ p,‖ψ p‖≤1) :
    let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
    ∃ c : ℝ, 0<c ∧
      Tendsto (fun n ↦ crossoverArcCenterIntensityRatio (l n) (k n)) atTop (𝓝 (c)) ∧
      ∀ (w : ℂ) {d : ℝ} (_hd : 0≤d) (_hd₁ : d≤1)
    (a : ∀ n,Fin (l n+1)→ℂ) {B₀ : ℝ} (hB : 0≤B₀) (ha : ∀ n i,‖a n i‖≤B₀),
        ∃ r : ℝ, 0<r ∧ ∀ ρ∈Ioc 0 r,
          Tendsto (fun n ↦ Complex.exp ((d*‖w‖^2:ℝ):ℂ)*crossoverArcPhysicalCompanionWindingMomentWeighted (ψ ∘ Prod.fst) ρ (k n) w d (a n)) atTop
            (𝓝 ((c:ℂ)*(crossoverArcContinuumPathTestMoment S d w ψ))) := by
  intro S
  let q : Icc (0:ℝ) (1-1) := ⟨0,by norm_num,by norm_num⟩
  let v := crossoverScalarCubicVariance zero_lt_one le_rfl q
  let G := (zeroMeanGaussianLaw v).map (fun x : ℝ ↦ Real.sqrt τ*x)
  let B := crossoverBrownianBridgePathLaw (S:ℝ)
  let Bm (m : ℤ) := B.map (fun f : P ↦ f+crossoverWindingPath m)
  let z := crossoverReferenceLowerAngularLimit 0 τ
  obtain ⟨c,hc,hMass,H₀⟩ := exists_tendsto_crossoverArcPhysicalCompanionWindingMoment_weighted_withIntensity hτ l k hl hk hLen hRatio
    (ψ ∘ Prod.fst) (hψ.comp continuous_fst) zero_le_one (fun p ↦ hBd p.1)
  let C := Real.exp z*c
  refine ⟨C,mul_pos (Real.exp_pos _) hc,hMass,?_⟩
  intro w d hd hd₁ a B₀ hB ha
  let t := crossoverArcCenterCoupling τ w
  let F (p : P×P) := ψ p.1*crossoverArcPathResponse t.1 t.2 d (crossoverArcLogAngleFields p)
  let r := (Real.sqrt (S:ℝ):ℂ)*w
  let s := (Real.sqrt (S:ℝ):ℂ)*conj w
  let E := Complex.exp ((d*‖w‖^2:ℝ):ℂ)
  let D (m : ℤ) := (G.prod B).prod (G.prod (Bm m))
  have hF : Continuous F := (hψ.comp continuous_fst).mul
    ((continuous_crossoverArcPathResponse_center hτ w d).comp continuous_crossoverArcLogAngleFields)
  have hG : (G : Measure ℝ)=gaussianReal 0 (⟨(Real.sqrt τ)^2,sq_nonneg _⟩*v) := by
    unfold G
    rw [ProbabilityMeasure.toMeasure_map]
    change (gaussianReal 0 v).map (fun x : ℝ ↦ Real.sqrt τ*x)=_
    rw [gaussianReal_map_const_mul,mul_zero]
    rfl
  obtain ⟨R,hR,H⟩ := H₀ w d a hB ha
  refine ⟨R,hR,?_⟩
  intro ρ hρ
  let L (m : ℤ) := ∫ x : I,(Complex.exp (-(x.1.1:ℂ)+Complex.I*(x.2.1:ℂ)+(z:ℂ))*((-1:ℂ)^m*(c:ℂ)))*F (x.1.2,x.2.2) ∂(D m : Measure I)
  let A (m : ℤ) := ∫ p : P×P,(-1:ℂ)^m*(Complex.exp (-2*(Real.pi:ℂ)^2*(m:ℂ)^2/(S:ℂ))*
      (ψ p.1*crossoverArcBridgeResponse r s d m p)) ∂(B : Measure P).prod (B : Measure P)
  have hL m : L m=(Complex.exp (z:ℂ)*((-1:ℂ)^m*(c:ℂ)))*(∫ p,F p ∂(B : Measure P).prod (Bm m : Measure P)) := by
    unfold L
    rw [show (D m : Measure I)=((G : Measure ℝ).prod (B : Measure P)).prod ((G : Measure ℝ).prod (Bm m : Measure P)) from rfl,hG]
    exact integral_crossoverArcGaussianScores_mul_pathTest B (Bm m) _ z _ F hF
  have hBridge m : (∫ p,F p ∂(B : Measure P).prod (Bm m : Measure P))=
      ∫ p,ψ p.1*crossoverArcBridgeResponse r s d m p ∂(B : Measure P).prod (B : Measure P) := by
    let u (f : P) := f+crossoverWindingPath m
    have hu : Continuous u := continuous_id.add_const _
    have he : (B : Measure P).prod (Bm m : Measure P)=
        ((B : Measure P).prod (B : Measure P)).map (Prod.map id u) := by
      change (B : Measure P).prod ((B : Measure P).map u)=_
      exact (by simpa using Measure.map_prod_map (B : Measure P) (B : Measure P) measurable_id hu.measurable)
    rw [he,integral_map (measurable_id.prodMap hu.measurable).aemeasurable hF.aestronglyMeasurable]
    apply integral_congr_ae
    refine ae_of_all _ fun p ↦ ?_
    change ψ p.1*crossoverArcPathResponse t.1 t.2 d (crossoverArcLogAngleFields (p.1,u p.2))=
      ψ p.1*crossoverArcBridgeResponse r s d m p
    rw [← crossoverArcPathResponse_logBridge]
    exact congrArg (fun z : ℂ ↦ ψ p.1*z)
      (crossoverArcPathResponse_centerCoupling_eq_balanced_allMarks hτ w d _)
  have hTerm (m : ℤ) : (crossoverGaussianWindingWeight (S:ℝ) m:ℂ)*L m=(C:ℂ)*A m := by
    rw [hL,hBridge]
    unfold A C
    rw [integral_const_mul,integral_const_mul,crossoverArcGaussianWindingWeight_ofReal,Complex.ofReal_mul,Complex.ofReal_exp]
    ring
  have h := (H ρ hρ).const_mul E
  have hLhs : (∑' m : ℤ,(crossoverGaussianWindingWeight (S:ℝ) m:ℂ)*
      ∫ x : I,(ψ ∘ Prod.fst) (x.1.2,x.2.2)*
        ((Complex.exp (-(x.1.1:ℂ)+Complex.I*(x.2.1:ℂ)+(z:ℂ))*((-1:ℂ)^m*(c:ℂ)))*
          crossoverArcPathResponse t.1 t.2 d (crossoverArcLogAngleFields (x.1.2,x.2.2))) ∂(D m : Measure I))=
      ∑' m : ℤ,(crossoverGaussianWindingWeight (S:ℝ) m:ℂ)*L m := by
    apply tsum_congr
    intro m
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by simp only [F,Function.comp_apply]; ring
  change Tendsto _ atTop (𝓝 (E*(∑' m : ℤ,(crossoverGaussianWindingWeight (S:ℝ) m:ℂ)*
      ∫ x : I,(ψ ∘ Prod.fst) (x.1.2,x.2.2)*
        ((Complex.exp (-(x.1.1:ℂ)+Complex.I*(x.2.1:ℂ)+(z:ℂ))*((-1:ℂ)^m*(c:ℂ)))*
          crossoverArcPathResponse t.1 t.2 d (crossoverArcLogAngleFields (x.1.2,x.2.2))) ∂(D m : Measure I)))) at h
  rw [hLhs] at h
  simp_rw [hTerm,tsum_mul_left] at h
  rw [mul_left_comm E] at h
  exact h

theorem exists_tendsto_crossoverArcIntervalGaussianMomentPathTest_withIntensity
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (ψ : P→ℂ) (hψ : Continuous ψ) (hBd : ∀ p,‖ψ p‖≤1) :
    let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
    ∃ c : ℝ, 0<c ∧
      Tendsto (fun n ↦ crossoverArcCenterIntensityRatio (l n) (k n)) atTop (𝓝 (c)) ∧
      ∀ (w : ℂ) (d : unitInterval) (a : ∀ n,Fin (l n+1)→ℂ)
        {B : ℝ} (_hB : 0≤B) (_ha : ∀ n i,‖a n i‖≤B),
        ∃ r : ℝ, 0<r ∧ ∀ ρ∈Ioc 0 r,
          Tendsto (fun n ↦ crossoverArcIntervalGaussianMomentPathTest ρ (k n) w d (a n) ψ) atTop
            (𝓝 ((c:ℂ)*crossoverArcContinuumPathTestMoment S d w ψ)) := by
  intro S
  obtain ⟨c,hc,hMass,H⟩ := exists_tendsto_crossoverArcPhysicalCompanionWindingMomentPathTest_withIntensity hτ l k hl hk hLen hRatio ψ hψ hBd
  refine ⟨c,hc,hMass,?_⟩
  intro w d a B hB ha
  obtain ⟨r₀,hr₀,HC⟩ := H w d.property.1 d.property.2 a hB ha
  obtain ⟨r₁,hr₁,HZ⟩ := exists_crossoverArcGaussianSpatialError_bounds l k hl hk hLen hRatio w d a ha
  obtain ⟨r₂,K,hr₂,_,HU⟩ := exists_eventually_integral_sq_crossoverArcPhysicalCompanionProduct_winding_le
    l k hLen hk hτ hRatio w d a hB ha
  let r := min (min r₀ r₁) (min r₂ Real.pi)
  refine ⟨r,lt_min (lt_min hr₀ hr₁) (lt_min hr₂ Real.pi_pos),?_⟩
  intro ρ hρ
  have h₀ := HC ρ ⟨hρ.1,(hρ.2.trans (min_le_left _ _)).trans (min_le_left _ _)⟩
  obtain ⟨hBound,hGood⟩ := HZ ρ ⟨hρ.1,(hρ.2.trans (min_le_left _ _)).trans (min_le_right _ _)⟩
  have hSq := HU ρ ⟨hρ.1,(hρ.2.trans (min_le_right _ _)).trans (min_le_left _ _)⟩
  let ν n := (crossoverRankOneInnovationLaw (l n)).prod (crossoverRankOneInnovationLaw (l n))
  let U n (m : ℤ) (x : Ω[l n]) := crossoverArcCutPhysicalBackground ρ (k n) m x*crossoverArcCutGaussianCompanion ρ (k n) m w d (a n) x
  let Z n m (x : Ω[l n]) := crossoverArcGaussianSpatialError ρ (k n) m d w (a n) x*
    ψ (crossoverArcPhysicalBackgroundPathPair (k n) m x).2.1
  have hZ n m : Measurable (Z n m) :=
    (measurable_crossoverArcGaussianSpatialError (hLen n) ρ (k n) m d w (a n)).mul
      (hψ.measurable.comp (measurable_crossoverArcPhysicalBackgroundPathPair (hLen n) _ _).snd.fst)
  have hZle (n : ℕ) (m : ℤ) (x : Ω[l n]) :
      ‖Z n m x‖≤‖crossoverArcGaussianSpatialError ρ (k n) m d w (a n) x‖ := by
    unfold Z
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hBd _)
  let W (n : ℕ) := ((k n+1:ℕ):ℝ)
  let T n := 3*((l n+1:ℝ)/W n)/2
  let v n m := crossoverRankOneReferenceWindingWeight 0 (W n) (l n+1) m
  let v₀ m := crossoverGaussianWindingWeight (3*τ/2) m
  let g m := crossoverGaussianWindingWeight (3*(τ+1)) m
  have hW n : 0<W n := by unfold W; positivity
  have hT : Tendsto T atTop (𝓝 (3*τ/2)) := by simpa only [T,W,Nat.cast_add_one] using (hRatio.const_mul 3).div_const 2
  have heq n m : v n m=crossoverGaussianWindingWeight (T n) m := by
    simpa only [v,T,Nat.cast_add_one,sub_zero,mul_one] using
      crossoverRankOneReferenceWindingWeight_eq 0 (W n) (l n+1) m (by norm_num) (hW n) (Nat.zero_lt_succ _)
  have hv m : Tendsto (fun n ↦ v n m) atTop (𝓝 (v₀ m)) := by
    simp_rw [heq]
    exact Real.continuous_exp.continuousAt.tendsto.comp
      (((tendsto_const_nhds (x:=2*Real.pi^2)).div hT (by positivity)).neg.mul_const ((m:ℝ)^2))
  have hU n m : Measurable (U n m) := by
    refine (measurable_crossoverArcCutPhysicalBackground (hLen n) _ _ _).mul ?_
    have hf := (measurable_crossoverArcCenterCompanionReferenceValue (hLen n)  (k n) (k n+1:ℝ) w d m (a n)).comp
      (continuous_crossoverArcGaussianCompanionCoordinates (k n+1:ℝ)).measurable
    exact hf.indicator (measurableSet_crossoverRankOneRegularChartReference _ _ _ _)
  have herr := tendsto_tsum_crossoverArc_small_weight_mul_of_weightedSq ν U Z v v₀ g
    (summable_crossoverGaussianWindingWeight (by positivity : 0<3*(τ+1))) (fun _ ↦ Real.exp_pos _) hv hU
    hZ (hBound.mono fun n hn m x ↦ (hZle n m x).trans (hn m x))
    (fun m η hη e he ↦ (hGood m η hη e he).mono fun n ⟨A,hA,hm,hq⟩ ↦
      ⟨A,hA,hm,fun x hx ↦ (hZle n m x).trans (hq x hx)⟩) (K:=K) (by
      filter_upwards [hSq,hRatio.eventually_le_const (lt_add_one τ)] with n hn hAsp m
      refine ⟨Real.exp_nonneg _,?_,hn m⟩
      rw [heq]
      apply crossoverGaussianWindingWeight_mono_time
      · unfold T; positivity [hW n]
      · unfold T W; rw [Nat.cast_add_one]; linarith only [hAsp,hτ])
  change Tendsto (fun n ↦ crossoverArcIntervalWindingPathTestError ρ (k n) w d (a n) ψ) atTop (𝓝 0) at herr
  have h := h₀.add herr
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [hSq,hBound] with n hn hb
  symm
  apply crossoverArcIntervalGaussianMomentPathTest_eq_occupation_add_error (hLen n)
    ((hρ.2.trans (min_le_right _ _)).trans (min_le_right _ _)) _ _ _ _ _ hψ.measurable hBd _ hb
  intro m
  exact ((memLp_two_iff_integrable_sq_norm (hU n m).aestronglyMeasurable).mpr (hn m).1).integrable (by norm_num)

def crossoverArcPrincipalIntervalPathTestMoment {l : ℕ} (k : ℕ) (w : ℂ) (d : unitInterval)
    (a : Fin (l+1)→ℂ) (ψ : P→ℂ) : ℂ :=
  let ε : ℂ := (crossoverArcIntervalMicroscopicScale l k : ℂ)
  crossoverArcCompanionChartIntegral k (fun i ↦ ε*a i)
    (fun i ↦ crossoverArcIntervalMark d (quadraticRingSiteTime i)) (ε*w) (crossoverArcIntervalGauge d a w)
    (crossoverArcPinnedLogPathTest ψ) crossoverPinnedRankOnePrincipalChart

theorem exists_tendsto_crossoverArcPrincipalIntervalPathTestMoment_withIntensity
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (ψ : P→ℂ) (hψ : Continuous ψ) (hBd : ∀ p,‖ψ p‖≤1) :
    let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
    ∃ c : ℝ, 0<c ∧
      Tendsto (fun n ↦ crossoverArcCenterIntensityRatio (l n) (k n)) atTop (𝓝 (c)) ∧
      ∀ (w : ℂ) (d : unitInterval) (a : ∀ n,Fin (l n+1)→ℂ)
        {B : ℝ} (_hB : 0≤B) (_ha : ∀ n i,‖a n i‖≤B),
        Tendsto (fun n ↦ crossoverArcPrincipalIntervalPathTestMoment (k n) w d (a n) ψ) atTop
          (𝓝 ((c:ℂ)*crossoverArcContinuumPathTestMoment S d w ψ)) := by
  intro S
  obtain ⟨c,hc,hMass,H₀⟩ := exists_tendsto_crossoverArcIntervalGaussianMomentPathTest_withIntensity hτ l k hl hk hLen hRatio ψ hψ hBd
  refine ⟨c,hc,hMass,?_⟩
  intro w d a B hB ha
  obtain ⟨r,hr,H⟩ := H₀ w d a hB ha
  obtain ⟨s,hs,Hcut⟩ := exists_tendsto_crossoverArcCompanionChartIntegral_sub_gaussian
  let ρ := min r s
  have hρ : 0<ρ := lt_min hr hs
  let L (n : ℕ) : ℝ := l n+1
  let W (n : ℕ) : ℝ := k n+1
  let ε (n : ℕ) := (Real.sqrt (L n*W n))⁻¹
  let β n (i : Fin (l n+1)) := (ε n:ℂ)*a n i
  let g n (i : Fin (l n+1)) := crossoverArcIntervalMark d (quadraticRingSiteTime i)
  let γ n := crossoverArcIntervalGauge d (a n) w
  let Γ := Real.exp (2*(‖w‖*B))
  have hCompare := Hcut ρ ⟨hρ,min_le_right _ _⟩ l k β g (fun n ↦ (ε n:ℂ)*w) γ (fun n ↦ ε n*B)
    hk (T:=τ+1) (G:=(B+‖w‖)^2) (Γ:=Γ) (by positivity) (sq_nonneg _) (Real.exp_nonneg _) (eventually_crossoverArcPrincipalInterval_source_bounds l k hLen hRatio w d a hB ha) (fun n ↦ crossoverArcPinnedLogPathTest (l:=l n) ψ) (Eventually.of_forall fun _ ↦
          ⟨fun m ↦ measurable_crossoverArcPinnedLogPathTest hψ.measurable m,fun _ _ ↦ hBd _⟩)
  change Tendsto (fun n ↦ crossoverArcPrincipalIntervalPathTestMoment (k n) w d (a n) ψ-
    crossoverArcIntervalGaussianMomentPathTest ρ (k n) w d (a n) ψ) atTop (𝓝 0) at hCompare
  simpa only [sub_add_cancel,zero_add] using hCompare.add (H ρ ⟨hρ,min_le_left _ _⟩)

end NHBandPoisson
