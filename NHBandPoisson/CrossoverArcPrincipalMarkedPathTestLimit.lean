module

public import NHBandPoisson.CrossoverArcMarkedGaussianSector
public import NHBandPoisson.CrossoverArcZeroPalmMoment
public import NHBandPoisson.CrossoverArcPrincipalShortArcMoment

/-! The positive zero-field winding limit with a general spatial mark
and a bounded log-mass path test. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal ProbabilityTheory ComplexConjugate

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "I" => (ℝ×P)×(ℝ×P)
local notation "Ω[" l "]" => (Fin (l+1)→ℝ) × (Fin (l+1)→ℝ)


theorem exists_tendsto_crossoverArcPhysicalMarkedWindingPathTest_of_discrepancy
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (η : ℝ→ℂ) (hη : Measurable η) (hη₁ : ∀ t,‖η t‖≤1)
    (hηc : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt η t)
    (ηₙ : ℕ→ℝ→ℂ) (hηₙ : ∀ n t,‖ηₙ n t‖≤1)
    (hDisc : Tendsto (fun n ↦ crossoverArcMarkedMeshDiscrepancy (l n) (ηₙ n) η) atTop (𝓝 0))
    (ψ : P→ℂ) (hψ : Continuous ψ) (hBd : ∀ p,‖ψ p‖≤1) :
    let T : ℝ≥0 := ⟨3*τ/2,by positivity⟩
    ∃ c : ℝ, 0<c ∧
      Tendsto (fun n ↦ crossoverArcCenterIntensityRatio (l n) (k n)) atTop (𝓝 c) ∧
      ∀ (a : ∀ n,Fin (l n+1)→ℂ) {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B),
      ∃ r : ℝ, 0<r ∧ ∀ ρ∈Ioc 0 r,
        Tendsto (fun n ↦ crossoverArcPhysicalMarkedCompanionWindingMoment (ηₙ n) (ψ ∘ Prod.fst) ρ (k n) (a n))
          atTop (𝓝 ((c:ℂ)*crossoverArcZeroMarkedWindingMoment T η ψ)) := by
  intro T
  let q : Icc (0:ℝ) (1-1) := ⟨0,by norm_num,by norm_num⟩
  let v := crossoverScalarCubicVariance zero_lt_one le_rfl q
  let G := (zeroMeanGaussianLaw v).map (fun x : ℝ ↦ Real.sqrt τ*x)
  let B := crossoverBrownianBridgePathLaw (T:ℝ)
  let Bm (m : ℤ) := B.map (fun f : P ↦ f+crossoverWindingPath m)
  let z := crossoverReferenceLowerAngularLimit 0 τ
  obtain ⟨c,hc,hMass,H₀⟩ :=
    exists_tendsto_crossoverArcPhysicalMarkedCompanionWindingMoment_of_discrepancy hτ l k hl hk hLen hRatio
      η hη hη₁ hηc ηₙ hηₙ hDisc (ψ ∘ Prod.fst) (hψ.comp continuous_fst) zero_le_one (fun p ↦ hBd p.1)
  let C := Real.exp z*c
  refine ⟨C,mul_pos (Real.exp_pos _) hc,hMass,?_⟩
  intro a B₀ hB ha
  let F (p : P×P) := ψ p.1*crossoverArcZeroMarkedPathReadout η (crossoverArcLogAngleFields p)
  let D (m : ℤ) := (G.prod B).prod (G.prod (Bm m))
  have hF : Continuous F := (hψ.comp continuous_fst).mul
    ((continuous_crossoverArcZeroMarkedPathReadout η hη hη₁ hηc).comp continuous_crossoverArcLogAngleFields)
  have hG : (G : Measure ℝ)=gaussianReal 0 (⟨(Real.sqrt τ)^2,sq_nonneg _⟩*v) := by
    unfold G
    rw [ProbabilityMeasure.toMeasure_map]
    change (gaussianReal 0 v).map (fun x : ℝ ↦ Real.sqrt τ*x)=_
    rw [gaussianReal_map_const_mul,mul_zero]
    rfl
  obtain ⟨R,hR,H⟩ := H₀ a hB ha
  refine ⟨R,hR,?_⟩
  intro ρ hρ
  let L (m : ℤ) := ∫ x : I,(Complex.exp (-(x.1.1:ℂ)+Complex.I*(x.2.1:ℂ)+(z:ℂ))*((-1:ℂ)^m*(c:ℂ)))*
    F (x.1.2,x.2.2) ∂(D m : Measure I)
  have hL (m : ℤ) : L m=(Complex.exp (z:ℂ)*((-1:ℂ)^m*(c:ℂ)))*
      (∫ p,F p ∂(B : Measure P).prod (Bm m : Measure P)) := by
    unfold L
    rw [show (D m : Measure I)=((G : Measure ℝ).prod (B : Measure P)).prod
      ((G : Measure ℝ).prod (Bm m : Measure P)) from rfl,hG]
    exact integral_crossoverArcGaussianScores_mul_pathTest B (Bm m) _ z _ F hF
  have hBridge m : (∫ p,F p ∂(B : Measure P).prod (Bm m : Measure P))=
      ∫ p,F (p.1,p.2+crossoverWindingPath m) ∂(B : Measure P).prod (B : Measure P) := by
    let u (f : P) := f+crossoverWindingPath m
    have hu : Continuous u := continuous_id.add_const _
    have he : (B : Measure P).prod (Bm m : Measure P)=
        ((B : Measure P).prod (B : Measure P)).map (Prod.map id u) := by
      change (B : Measure P).prod ((B : Measure P).map u)=_
      simpa using Measure.map_prod_map (B : Measure P) (B : Measure P) measurable_id hu.measurable
    rw [he,integral_map (measurable_id.prodMap hu.measurable).aemeasurable hF.aestronglyMeasurable]
    rfl
  have h := H ρ hρ
  have hRewrite : (∑' m : ℤ,(crossoverGaussianWindingWeight (T:ℝ) m:ℂ)*
      ∫ x : I,(ψ ∘ Prod.fst) (x.1.2,x.2.2)*
        ((Complex.exp (-(x.1.1:ℂ)+Complex.I*(x.2.1:ℂ)+(z:ℂ))*((-1:ℂ)^m*(c:ℂ)))*
          crossoverArcZeroMarkedPathReadout η (crossoverArcLogAngleFields (x.1.2,x.2.2))) ∂(D m : Measure I)) =
      (C:ℂ)*crossoverArcZeroMarkedWindingMoment T η ψ := by
    unfold crossoverArcZeroMarkedWindingMoment
    rw [← tsum_mul_left]
    apply tsum_congr
    intro m
    have hInside : (∫ x : I,(ψ ∘ Prod.fst) (x.1.2,x.2.2)*
        ((Complex.exp (-(x.1.1:ℂ)+Complex.I*(x.2.1:ℂ)+(z:ℂ))*((-1:ℂ)^m*(c:ℂ)))*
          crossoverArcZeroMarkedPathReadout η (crossoverArcLogAngleFields (x.1.2,x.2.2))) ∂(D m : Measure I))=L m := by
      apply integral_congr_ae
      exact ae_of_all _ fun x ↦ by simp only [F,Function.comp_apply]; ring
    rw [hInside,hL,hBridge]
    unfold C F
    rw [Complex.ofReal_mul,Complex.ofReal_exp]
    ring
  change Tendsto _ atTop (𝓝 (∑' m : ℤ,(crossoverGaussianWindingWeight (T:ℝ) m:ℂ)*
      ∫ x : I,(ψ ∘ Prod.fst) (x.1.2,x.2.2)*
        ((Complex.exp (-(x.1.1:ℂ)+Complex.I*(x.2.1:ℂ)+(z:ℂ))*((-1:ℂ)^m*(c:ℂ)))*
          crossoverArcZeroMarkedPathReadout η (crossoverArcLogAngleFields (x.1.2,x.2.2))) ∂(D m : Measure I))) at h
  rw [hRewrite] at h
  exact h

theorem exists_tendsto_crossoverArcPhysicalMarkedWindingPathTest_withIntensity
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (η : ℝ→ℂ) (hη : Measurable η) (hη₁ : ∀ t,‖η t‖≤1)
    (hηc : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt η t)
    (ψ : P→ℂ) (hψ : Continuous ψ) (hBd : ∀ p,‖ψ p‖≤1) :
    let T : ℝ≥0 := ⟨3*τ/2,by positivity⟩
    ∃ c : ℝ, 0<c ∧
      Tendsto (fun n ↦ crossoverArcCenterIntensityRatio (l n) (k n)) atTop (𝓝 c) ∧
      ∀ (a : ∀ n,Fin (l n+1)→ℂ) {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B),
      ∃ r : ℝ, 0<r ∧ ∀ ρ∈Ioc 0 r,
        Tendsto (fun n ↦ crossoverArcPhysicalMarkedCompanionWindingMoment η (ψ ∘ Prod.fst) ρ (k n) (a n))
          atTop (𝓝 ((c:ℂ)*crossoverArcZeroMarkedWindingMoment T η ψ)) :=
  exists_tendsto_crossoverArcPhysicalMarkedWindingPathTest_of_discrepancy hτ l k hl hk hLen hRatio
    η hη hη₁ hηc (fun _ ↦ η) (fun _ ↦ hη₁) (by simp) ψ hψ hBd

theorem exists_tendsto_crossoverArcMarkedGaussianMomentPathTest_of_discrepancy
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (η : ℝ→ℂ) (hη : Measurable η) (hη₁ : ∀ t,‖η t‖≤1)
    (hηc : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt η t)
    (ηₙ : ℕ→ℝ→ℂ) (hηₙ : ∀ n t,‖ηₙ n t‖≤1)
    (hDisc : Tendsto (fun n ↦ crossoverArcMarkedMeshDiscrepancy (l n) (ηₙ n) η) atTop (𝓝 0))
    (ψ : P→ℂ) (hψ : Continuous ψ) (hBd : ∀ p,‖ψ p‖≤1) :
    let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
    ∃ c : ℝ, 0<c ∧
      Tendsto (fun n ↦ crossoverArcCenterIntensityRatio (l n) (k n)) atTop (𝓝 (c)) ∧
      ∀ (a : ∀ n,Fin (l n+1)→ℂ)
        {B : ℝ} (_hB : 0≤B) (_ha : ∀ n i,‖a n i‖≤B),
        ∃ r : ℝ, 0<r ∧ ∀ ρ∈Ioc 0 r,
          Tendsto (fun n ↦ crossoverArcMarkedGaussianMomentPathTest ρ (k n) (ηₙ n) (a n) ψ) atTop
            (𝓝 ((c:ℂ)*crossoverArcZeroMarkedWindingMoment S η ψ)) := by
  intro S
  obtain ⟨c,hc,hMass,H⟩ := exists_tendsto_crossoverArcPhysicalMarkedWindingPathTest_of_discrepancy hτ l k hl hk hLen hRatio η hη hη₁ hηc ηₙ hηₙ hDisc ψ hψ hBd
  refine ⟨c,hc,hMass,?_⟩
  intro a B hB ha
  obtain ⟨r₀,hr₀,HC⟩ := H a hB ha
  obtain ⟨r₁,hr₁,HZ⟩ := exists_crossoverArcGaussianSpatialError_bounds l k hl hk hLen hRatio 0 0 a ha
  let β (n : ℕ) (i : Fin (l n+1)) := ηₙ n (quadraticRingSiteTime i)
  obtain ⟨r₂,K,hr₂,_,HU⟩ := exists_eventually_integral_sq_crossoverArcPhysicalMarkedCompanionProduct_winding_le
    l k hLen hk hτ hRatio 0 a β (fun n _ ↦ hηₙ n _) hB ha
  let r := min (min r₀ r₁) (min r₂ Real.pi)
  refine ⟨r,lt_min (lt_min hr₀ hr₁) (lt_min hr₂ Real.pi_pos),?_⟩
  intro ρ hρ
  have h₀ := HC ρ ⟨hρ.1,(hρ.2.trans (min_le_left _ _)).trans (min_le_left _ _)⟩
  obtain ⟨hBound,hGood⟩ := HZ ρ ⟨hρ.1,(hρ.2.trans (min_le_left _ _)).trans (min_le_right _ _)⟩
  have hSq := HU ρ ⟨hρ.1,(hρ.2.trans (min_le_right _ _)).trans (min_le_left _ _)⟩
  let ν n := (crossoverRankOneInnovationLaw (l n)).prod (crossoverRankOneInnovationLaw (l n))
  let U n (m : ℤ) (x : Ω[l n]) := crossoverArcCutPhysicalBackground ρ (k n) m x*crossoverArcCutGaussianMarkedCompanion ρ (k n) m 0 (a n) (β n) x
  let Z n m (x : Ω[l n]) := crossoverArcGaussianSpatialError ρ (k n) m 0 0 (a n) x*
    ψ (crossoverArcPhysicalBackgroundPathPair (k n) m x).2.1
  have hZ n m : Measurable (Z n m) :=
    (measurable_crossoverArcGaussianSpatialError (hLen n) ρ (k n) m 0 0 (a n)).mul
      (hψ.measurable.comp (measurable_crossoverArcPhysicalBackgroundPathPair (hLen n) _ _).snd.fst)
  have hZle (n : ℕ) (m : ℤ) (x : Ω[l n]) :
      ‖Z n m x‖≤‖crossoverArcGaussianSpatialError ρ (k n) m 0 0 (a n) x‖ := by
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
    exact ((measurable_crossoverArcCenterMarkedReferenceValue (hLen n) _ _ _ _ _ _).indicator
      (measurableSet_crossoverArcCenterRegularReferenceChart _ _ _)).comp
      (continuous_crossoverArcGaussianCompanionCoordinates _).measurable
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
  change Tendsto (fun n ↦ crossoverArcMarkedWindingPathTestError ρ (k n) (ηₙ n) (a n) ψ) atTop (𝓝 0) at herr
  have h := h₀.add herr
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [hSq,hBound] with n hn hb
  symm
  apply crossoverArcMarkedGaussianMomentPathTest_eq_occupation_add_error (hLen n)
    ((hρ.2.trans (min_le_right _ _)).trans (min_le_right _ _)) _ _ _ _ hψ.measurable hBd _ hb
  intro m
  exact ((memLp_two_iff_integrable_sq_norm (hU n m).aestronglyMeasurable).mpr (hn m).1).integrable (by norm_num)

theorem exists_tendsto_crossoverArcMarkedGaussianMomentPathTest_withIntensity
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (η : ℝ→ℂ) (hη : Measurable η) (hη₁ : ∀ t,‖η t‖≤1)
    (hηc : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt η t)
    (ψ : P→ℂ) (hψ : Continuous ψ) (hBd : ∀ p,‖ψ p‖≤1) :
    let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
    ∃ c : ℝ, 0<c ∧
      Tendsto (fun n ↦ crossoverArcCenterIntensityRatio (l n) (k n)) atTop (𝓝 (c)) ∧
      ∀ (a : ∀ n,Fin (l n+1)→ℂ)
        {B : ℝ} (_hB : 0≤B) (_ha : ∀ n i,‖a n i‖≤B),
        ∃ r : ℝ, 0<r ∧ ∀ ρ∈Ioc 0 r,
          Tendsto (fun n ↦ crossoverArcMarkedGaussianMomentPathTest ρ (k n) η (a n) ψ) atTop
            (𝓝 ((c:ℂ)*crossoverArcZeroMarkedWindingMoment S η ψ)) :=
  exists_tendsto_crossoverArcMarkedGaussianMomentPathTest_of_discrepancy hτ l k hl hk hLen hRatio
    η hη hη₁ hηc (fun _ ↦ η) (fun _ ↦ hη₁) (by simp) ψ hψ hBd

def crossoverArcPrincipalMarkedPathTestMoment {l : ℕ} (k : ℕ) (η : ℝ→ℂ)
    (a : Fin (l+1)→ℂ) (ψ : P→ℂ) : ℂ :=
  let ε : ℂ := (crossoverArcIntervalMicroscopicScale l k : ℂ)
  crossoverArcCompanionChartIntegral k (fun i ↦ ε*a i)
    (fun i ↦ η (quadraticRingSiteTime i)) 0 0
    (crossoverArcPinnedLogPathTest ψ) crossoverPinnedRankOnePrincipalChart

theorem exists_tendsto_crossoverArcPrincipalMarkedPathTestMoment_of_discrepancy
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (η : ℝ→ℂ) (hη : Measurable η) (hη₁ : ∀ t,‖η t‖≤1)
    (hηc : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt η t)
    (ηₙ : ℕ→ℝ→ℂ) (hηₙ : ∀ n t,‖ηₙ n t‖≤1)
    (hDisc : Tendsto (fun n ↦ crossoverArcMarkedMeshDiscrepancy (l n) (ηₙ n) η) atTop (𝓝 0))
    (ψ : P→ℂ) (hψ : Continuous ψ) (hBd : ∀ p,‖ψ p‖≤1) :
    let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
    ∃ c : ℝ, 0<c ∧
      Tendsto (fun n ↦ crossoverArcCenterIntensityRatio (l n) (k n)) atTop (𝓝 (c)) ∧
      ∀ (a : ∀ n,Fin (l n+1)→ℂ)
        {B : ℝ} (_hB : 0≤B) (_ha : ∀ n i,‖a n i‖≤B),
        Tendsto (fun n ↦ crossoverArcPrincipalMarkedPathTestMoment (k n) (ηₙ n) (a n) ψ) atTop
          (𝓝 ((c:ℂ)*crossoverArcZeroMarkedWindingMoment S η ψ)) := by
  intro S
  obtain ⟨c,hc,hMass,H₀⟩ := exists_tendsto_crossoverArcMarkedGaussianMomentPathTest_of_discrepancy hτ l k hl hk hLen hRatio η hη hη₁ hηc ηₙ hηₙ hDisc ψ hψ hBd
  refine ⟨c,hc,hMass,?_⟩
  intro a B hB ha
  obtain ⟨r,hr,H⟩ := H₀ a hB ha
  obtain ⟨s,hs,Hcut⟩ := exists_tendsto_crossoverArcCompanionChartIntegral_sub_gaussian
  let ρ := min r s
  have hρ : 0<ρ := lt_min hr hs
  let L (n : ℕ) : ℝ := l n+1
  let W (n : ℕ) : ℝ := k n+1
  let ε (n : ℕ) := (Real.sqrt (L n*W n))⁻¹
  let β n (i : Fin (l n+1)) := (ε n:ℂ)*a n i
  let g n (i : Fin (l n+1)) := ηₙ n (quadraticRingSiteTime i)
  have hBudget := eventually_crossoverArcPrincipalInterval_source_bounds l k hLen hRatio 0 0 a hB ha
  have hBudget' : ∀ᶠ n in atTop, 3≤l n+1 ∧ ((l n+1:ℕ):ℝ)≤(τ+1)*(k n+1:ℝ) ∧
      (k n+1:ℝ)*((l n+1:ℕ):ℝ)*(ε n*B+‖(0:ℂ)‖)^2≤B^2 ∧
      ‖Complex.exp (0:ℂ)‖^2≤1 ∧ (∀ i,‖β n i‖≤ε n*B) ∧ (∀ i,‖g n i‖≤1) := by
    filter_upwards [hBudget] with n hn
    exact ⟨hn.1,hn.2.1,by simpa only [crossoverArcIntervalMicroscopicScale,mul_zero,norm_zero,add_zero] using hn.2.2.1,
      by simp,hn.2.2.2.2.1,fun _ ↦ hηₙ n _⟩
  have hCompare := Hcut ρ ⟨hρ,min_le_right _ _⟩ l k β g (fun _ ↦ 0) (fun _ ↦ 0) (fun n ↦ ε n*B)
    hk (T:=τ+1) (G:=B^2) (Γ:=1) (by positivity) (sq_nonneg _) zero_le_one hBudget'
    (fun n ↦ crossoverArcPinnedLogPathTest (l:=l n) ψ) (Eventually.of_forall fun _ ↦
          ⟨fun m ↦ measurable_crossoverArcPinnedLogPathTest hψ.measurable m,fun _ _ ↦ hBd _⟩)
  change Tendsto (fun n ↦ crossoverArcPrincipalMarkedPathTestMoment (k n) (ηₙ n) (a n) ψ-
    crossoverArcMarkedGaussianMomentPathTest ρ (k n) (ηₙ n) (a n) ψ) atTop (𝓝 0) at hCompare
  simpa only [sub_add_cancel,zero_add] using hCompare.add (H ρ ⟨hρ,min_le_left _ _⟩)

theorem exists_tendsto_crossoverArcPrincipalMarkedPathTestMoment_withIntensity
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (η : ℝ→ℂ) (hη : Measurable η) (hη₁ : ∀ t,‖η t‖≤1)
    (hηc : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt η t)
    (ψ : P→ℂ) (hψ : Continuous ψ) (hBd : ∀ p,‖ψ p‖≤1) :
    let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
    ∃ c : ℝ, 0<c ∧
      Tendsto (fun n ↦ crossoverArcCenterIntensityRatio (l n) (k n)) atTop (𝓝 (c)) ∧
      ∀ (a : ∀ n,Fin (l n+1)→ℂ)
        {B : ℝ} (_hB : 0≤B) (_ha : ∀ n i,‖a n i‖≤B),
        Tendsto (fun n ↦ crossoverArcPrincipalMarkedPathTestMoment (k n) η (a n) ψ) atTop
          (𝓝 ((c:ℂ)*crossoverArcZeroMarkedWindingMoment S η ψ)) :=
  exists_tendsto_crossoverArcPrincipalMarkedPathTestMoment_of_discrepancy hτ l k hl hk hLen hRatio
    η hη hη₁ hηc (fun _ ↦ η) (fun _ ↦ hη₁) (by simp) ψ hψ hBd

end NHBandPoisson
