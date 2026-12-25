module

public import NHBandPoisson.CrossoverArcMarkedReferenceMoments
public import NHBandPoisson.CrossoverArcMovingMarkedReadout
public import NHBandPoisson.CrossoverArcJointCompanionTransfer

/-! The zero-field marked companion inherits the joint path limit for
bounded spatial marks that are continuous almost everywhere. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "Ω[" l "]" => RingIncrements (l+1) × (Fin (l+1)→ℝ)

theorem exists_norm_crossoverArcCenterMarkedReferenceValue_sub_mesh_le
    {B H Θ : ℝ} (hB : 0≤B) (hH : 0≤H) (hΘ : 0≤Θ) :
    ∃ C r : ℝ, 0<C ∧ 0<r ∧ ∀ (l : ℕ), 3≤l+1 →
      ∀ {W ρ : ℝ}, 1≤W → (l+1:ℝ)≤Θ*W → 0≤ρ → ρ≤r →
      ∀ (k : ℕ) (m : ℤ) (a : Fin (l+1)→ℂ) (g : ℝ→ℂ) (x : Ω[l]),
      (∀ i,‖a i‖≤B) → (∀ t,‖g t‖≤1) →
      (∀ i,‖crossoverArcCenterCompanionRadialReferenceMean k W 0 0 m a x i-1‖≤ρ) →
      crossoverArcCenterReferencePaths W m x∈crossoverArcReferencePathChart l H ρ →
      ‖crossoverArcCenterMarkedReferenceValue k W 0 m a (fun i ↦ g (quadraticRingSiteTime i)) x-
        crossoverArcZeroMarkedMeshReadout l g (crossoverArcLogAngleFields (crossoverArcCenterReferencePaths W m x))‖≤
          C*(ρ+(Real.sqrt W)⁻¹) := by
  have hP : 1≤Real.exp H := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hH
  obtain ⟨C,r,hC,hr,hE⟩ := exists_norm_crossoverArcCenteredCompanionReadout_sub_ideal_widthRate
    hB hP (le_refl (0:ℝ)) hΘ
  refine ⟨C,r,hC,hr,?_⟩
  intro l hl W ρ hW hWL hρ hρr k m a g x ha hg hR hx
  let b := x.1.val
  let y (i : Fin (l+1)) := crossoverRankOneScalarReference 0 W x.2 i+crossoverRankOneWindingMean (l+1) m
  let θ (i : Fin (l+1)) := g (quadraticRingSiteTime i)
  let ε : ℂ := ((Real.sqrt ((l+1:ℝ)*W))⁻¹:ℝ)
  let R := crossoverArcCenterCompanionRadialReferenceMean k W 0 0 m a x
  have hy : (∑ i,y i)=2*Real.pi*(m:ℝ) := by
    dsimp only [y]
    rw [Finset.sum_add_distrib,sum_crossoverRankOneScalarReference,zero_add,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,crossoverRankOneWindingMean]
    field_simp
  have hScale : W*(l+1:ℝ)*‖ε‖^2=1 := by
    dsimp only [ε]
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_pow,Real.sq_sqrt (by positivity)]
    field_simp
  have hSmall (i : Fin (l+1)) : |b i|+|y i|≤ρ := by
    have h := hx.2 i
    change |crossoverArcPathMeshIncrement l (ringIncrementPathReadout (l+1) 1 x.1) i|+
      |crossoverArcPathMeshIncrement l (crossoverRankOneScalarReferencePath 0 W x.2+crossoverWindingPath m) i|≤ρ at h
    rwa [crossoverArcPathMeshIncrement_logReadout,crossoverArcPathMeshIncrement_angularReference] at h
  have hH₁ : ‖ringIncrementPathReadout (l+1) 1 x.1‖≤H := (le_max_left _ _).trans hx.1
  have hMass := crossoverArcPhysicalMass_chart_bounds x.1 hH₁
  have h := (hE l hl hW hWL hρ hρr b y x.1.property m hy θ a R ε 0 hScale
    (by rw [norm_zero]) (fun i ↦ hg _) ha hMass.1 hSmall hR).2
  have hR' : crossoverArcCompanionRadialMean k (fun i ↦ ε*a i) θ (ε*0) y=R := by
    funext i
    simp [R,crossoverArcCenterCompanionRadialReferenceMean,crossoverArcCompanionRadialMean,
      crossoverArcCompanionRadialMoment,y,ε]
  have hRead := crossoverArcZeroMarkedMeshReadout_eq_ideal b y g (crossoverArcCenterReferencePaths W m x)
    (fun i ↦ by
      change ringIncrementPathReadout (l+1) 1 x.1 (quadraticRingSiteTime i)=_
      rw [ringIncrementPathReadout_at_site,one_mul,cyclicPrefixValues_eq_sum_prefixBonds])
    (crossoverRankOneScalarReferencePath_at_site 0 W x.2 m)
  rw [← hRead]
  unfold crossoverArcCenterMarkedReferenceValue
  change ‖crossoverArcCenteredCompanionReadout b y (fun i ↦ ε*a i) θ (ε*0)
      (crossoverArcCompanionRadialMean k (fun i ↦ ε*a i) θ (ε*0) y)-
    (crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*
      (crossoverArcIdealForwardPhysicalBorder b y θ 0).det/(3/2:ℂ)‖≤_
  rw [hR']
  simpa only [mul_zero] using h

theorem tendsto_crossoverArcJointMarkedRegularCompanion_of_discrepancy
    {X : ℕ→Type} [∀ n,MeasurableSpace (X n)] (μ : ∀ n,ProbabilityMeasure (X n))
    (l k : ℕ→ℕ) (hLen : ∀ n,3≤l n+1) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (m : ℤ) {ρ : ℝ} (hρ : 0 < ρ) (a : ∀ n,Fin (l n+1)→ℂ) {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B)
    (g : ℝ→ℂ) (hg : Measurable g) (hg₁ : ∀ t,‖g t‖≤1)
    (hgc : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt g t)
    (G₀ : ℕ→ℝ→ℂ) (hG₀ : ∀ n t,‖G₀ n t‖≤1)
    (hDisc : Tendsto (fun n ↦ crossoverArcMarkedMeshDiscrepancy (l n) (G₀ n) g) atTop (𝓝 0))
    (π : ∀ n,X n→Ω[l n]) (hπ : ∀ n,Measurable (π n))
    (z : ∀ n,X n→ℂ) (hz : ∀ n,Measurable (z n)) (D : ProbabilityMeasure (ℂ×(P×P))) :
    let W (n : ℕ) : ℝ := k n+1
    let paths n := crossoverArcCenterReferencePaths (l:=l n) (W n) m
    let Z n (x : X n) := (z n x,paths n (π n x))
    let b n (i : Fin (l n+1)) := G₀ n (quadraticRingSiteTime i)
    let F n := crossoverArcCenterMarkedRegularReferenceValue ρ (k n) (W n) 0 m (a n) (b n)
    Tendsto (fun n ↦ (μ n).map (Z n)) atTop (𝓝 D) →
    Tendsto (fun n ↦ (μ n).map (fun x ↦ (z n x,F n (π n x)))) atTop
      (𝓝 (D.map (fun u ↦ (u.1,crossoverArcZeroMarkedPathReadout g (crossoverArcLogAngleFields u.2))))) := by
  intro W paths Z b F hD
  let ν n := (μ n).map (π n)
  let G n (x : ℂ×(P×P)) := (x.1,crossoverArcZeroMarkedMeshReadout (l n) (G₀ n) (crossoverArcLogAngleFields x.2))
  let L (x : ℂ×(P×P)) := (x.1,crossoverArcZeroMarkedPathReadout g (crossoverArcLogAngleFields x.2))
  have hGc n : Continuous (G n) := continuous_fst.prodMk
    (((continuous_crossoverArcZeroMarkedMeshReadout (l n) (G₀ n)).comp continuous_crossoverArcLogAngleFields).comp continuous_snd)
  have hLc : Continuous L := continuous_fst.prodMk
    (((continuous_crossoverArcZeroMarkedPathReadout g hg hg₁ hgc).comp continuous_crossoverArcLogAngleFields).comp continuous_snd)
  have hPath n : Continuous (paths n) := continuous_crossoverArcCenterReferencePaths _ _
  have hZ n : Measurable (Z n) := (hz n).prodMk ((hPath n).measurable.comp (hπ n))
  have hMap {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
      (ν : ProbabilityMeasure A) {u : A→B} {v : B→C} (hu : Measurable u) (hv : Measurable v) :
      (ν.map u).map v=ν.map (v ∘ u) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_map hv hu
  have hPL := (ProbabilityMeasure.continuous_map (continuous_snd : Continuous (Prod.snd : ℂ×(P×P)→_))).continuousAt.tendsto.comp hD
  have hLaw : Tendsto (fun n ↦ (ν n).map (paths n)) atTop (𝓝 (D.map Prod.snd)) := by
    apply hPL.congr
    intro n
    change ((μ n).map (Z n)).map Prod.snd=((μ n).map (π n)).map (paths n)
    rw [hMap _ (hZ n) measurable_snd,hMap _ (hπ n) (hPath n).measurable]
    rfl
  have hsLaw := tendsto_probabilityMeasure_map_of_varying_readout hD G (fun n ↦ (hGc n).measurable) L hLc (by
    intro σ hσ x x₀ hx
    have ht := ((continuous_crossoverArcLogAngleFields.comp continuous_snd).tendsto x₀).comp hx
    exact ((continuous_fst.tendsto x₀).comp hx).prodMk_nhds
      (tendsto_crossoverArcZeroMarkedMeshReadout_of_discrepancy g hg hg₁ hgc (l ∘ σ)
        (hl.comp hσ) (G₀ ∘ σ) (hDisc.comp hσ) ht))
  have hF n : Measurable (F n) :=
    (measurable_crossoverArcCenterMarkedReferenceValue (hLen n) _ _ _ _ _ _).indicator
      (measurableSet_crossoverArcCenterRegularReferenceChart _ _ _)
  have hWidth : Tendsto W atTop atTop := tendsto_atTop_mono (fun n ↦ le_add_of_nonneg_right (by norm_num : 0≤(1:ℝ)))
    (tendsto_natCast_atTop_atTop.comp hk)
  have hW n : 0<W n := by unfold W; positivity
  obtain ⟨r₁,hr₁,hRad⟩ := exists_eventually_crossoverArcCenterCompanionRadialReferenceMean_sub_one_le
    l k hk W hW hWidth 0 0 a hB ha
  apply tendsto_probabilityMeasure_map_of_coupling_tail μ (fun n ↦ (hGc n).measurable.comp (hZ n))
    (fun n ↦ (hz n).prodMk ((hF n).comp (hπ n)))
    (hsLaw.congr (fun n ↦ hMap _ (hZ n) (hGc n).measurable))
  intro e he
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨R,hR,hChart⟩ := exists_crossoverArcReferencePathChart_measure_compl_le hLaw l hl (half_pos hη)
  let Θ := τ+1
  obtain ⟨C,r₀,hC,hr₀,hDet⟩ := exists_norm_crossoverArcCenterMarkedReferenceValue_sub_mesh_le hB hR
    (show 0≤Θ by unfold Θ; positivity)
  let s := min ρ (min r₀ (min r₁ (e/(2*C))))
  have hs : 0<s := lt_min hρ (lt_min hr₀ (lt_min hr₁ (by positivity)))
  have hsρ : s≤ρ := min_le_left _ _
  have hs₀ : s≤r₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hs₁ : s≤r₁ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsE : s≤e/(2*C) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hAsp : ∀ᶠ n in atTop,(l n+1:ℝ)≤Θ*W n := by
    filter_upwards [hRatio.eventually_le_const (lt_add_one τ)] with n hn
    exact (div_le_iff₀ (hW n)).mp hn
  have hInv : Tendsto (fun n ↦ (Real.sqrt (W n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hWidth)
  filter_upwards [hChart s hs,hRad m R hR s hs hs₁,hAsp,hWidth.eventually_ge_atTop 1,
    hInv.eventually_le_const hs] with n hTail hRadN hAspN hWide hInvN
  let K := crossoverArcReferencePathChart (l n) R s
  have hK : MeasurableSet K := (isClosed_crossoverArcReferencePathChart _ _ _).measurableSet
  let S := (paths n ∘ π n) ⁻¹' K
  have hS : MeasurableSet S := hK.preimage ((hPath n).measurable.comp (hπ n))
  have hSmall : (μ n : Measure (X n)).real Sᶜ≤η/2 := by
    change (μ n : Measure (X n)).real (((paths n ∘ π n) ⁻¹' K)ᶜ)≤η/2
    rw [← preimage_compl,Measure.real,← Measure.map_apply ((hPath n).measurable.comp (hπ n)) hK.compl]
    simpa only [ProbabilityMeasure.toMeasure_map,ν,K,Measure.real,Measure.map_map (hPath n).measurable (hπ n)] using hTail
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  refine lt_of_le_of_lt ((measureReal_mono ?_ (measure_ne_top _ _)).trans hSmall) (half_lt_self hη)
  intro x hx hxS
  have hxK : paths n (π n x)∈K := hxS
  have hxReg : π n x∈crossoverArcCenterRegularReferenceChart (W n) m ρ := by
    intro i
    have ht := hxK.2 i
    change |crossoverArcPathMeshIncrement (l n) (ringIncrementPathReadout (l n+1) 1 (π n x).1) i|+
      |crossoverArcPathMeshIncrement (l n) (crossoverRankOneScalarReferencePath 0 (W n) (π n x).2+
        crossoverWindingPath m) i|≤s at ht
    rw [crossoverArcPathMeshIncrement_logReadout,crossoverArcPathMeshIncrement_angularReference] at ht
    exact ht.trans hsρ
  change e<dist (z n x,F n (π n x)) (G n (Z n x)) at hx
  change e<dist (z n x,_) (z n x,_) at hx
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_eq_norm] at hx
  have hUncut : F n (π n x)=crossoverArcCenterMarkedReferenceValue (k n) (W n) 0 m (a n) (b n) (π n x) :=
    indicator_of_mem hxReg _
  rw [hUncut] at hx
  have h := hDet (l n) (hLen n) hWide hAspN hs.le hs₀ (k n) m (a n) (G₀ n) (π n x)
    (ha n) (hG₀ n) (hRadN _ hxK) hxK
  have hsE' : C*s≤e/2 := by
    have hle := (le_div_iff₀ (show 0<2*C by positivity)).mp hsE
    linarith only [hle]
  have hBound := h.trans (show C*(s+(Real.sqrt (W n))⁻¹)≤e by
    have hi : s+(Real.sqrt (W n))⁻¹≤s+s := add_le_add_right hInvN s
    have h := mul_le_mul_of_nonneg_left hi hC.le
    linarith only [h,hsE'])
  exact (not_lt_of_ge hBound) hx

theorem tendsto_crossoverArcJointMarkedRegularCompanion_of_pathLaw
    {X : ℕ→Type} [∀ n,MeasurableSpace (X n)] (μ : ∀ n,ProbabilityMeasure (X n))
    (l k : ℕ→ℕ) (hLen : ∀ n,3≤l n+1) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (m : ℤ) {ρ : ℝ} (hρ : 0 < ρ) (a : ∀ n,Fin (l n+1)→ℂ) {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B)
    (g : ℝ→ℂ) (hg : Measurable g) (hg₁ : ∀ t,‖g t‖≤1)
    (hgc : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt g t)
    (π : ∀ n,X n→Ω[l n]) (hπ : ∀ n,Measurable (π n))
    (z : ∀ n,X n→ℂ) (hz : ∀ n,Measurable (z n)) (D : ProbabilityMeasure (ℂ×(P×P))) :
    let W (n : ℕ) : ℝ := k n+1
    let paths n := crossoverArcCenterReferencePaths (l:=l n) (W n) m
    let Z n (x : X n) := (z n x,paths n (π n x))
    let b n (i : Fin (l n+1)) := g (quadraticRingSiteTime i)
    let F n := crossoverArcCenterMarkedRegularReferenceValue ρ (k n) (W n) 0 m (a n) (b n)
    Tendsto (fun n ↦ (μ n).map (Z n)) atTop (𝓝 D) →
    Tendsto (fun n ↦ (μ n).map (fun x ↦ (z n x,F n (π n x)))) atTop
      (𝓝 (D.map (fun u ↦ (u.1,crossoverArcZeroMarkedPathReadout g (crossoverArcLogAngleFields u.2))))) :=
  tendsto_crossoverArcJointMarkedRegularCompanion_of_discrepancy μ l k hLen hl hk hτ hRatio m hρ a hB ha
    g hg hg₁ hgc (fun _ ↦ g) (fun _ ↦ hg₁) (by simpa using tendsto_const_nhds) π hπ z hz D

end NHBandPoisson
