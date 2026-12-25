module

public import NHBandPoisson.CrossoverArcZeroMarkPathLimit
public import NHBandPoisson.CrossoverArcCenterCompanionReferenceLimit
public import NHBandPoisson.CrossoverRankOneRegularLikelihoodIntegral

/-! Transfer of the finite microscopic companion jointly with a complex
observable. The observable can be coupled to both sampled paths. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "Ω[" l "]" => RingIncrements (l+1) × (Fin (l+1)→ℝ)

private theorem map_map_crossoverArcMeasurable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : ProbabilityMeasure X) {g : X→Y} {f : Y→Z} (hg : Measurable g) (hf : Measurable f) :
    (μ.map g).map f=μ.map (f ∘ g) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  exact Measure.map_map hf hg

theorem tendsto_crossoverArcJointCompanion_of_pathLaw_allMarks
    {X : ℕ→Type} [∀ n,MeasurableSpace (X n)] (μ : ∀ n,ProbabilityMeasure (X n))
    (l k : ℕ→ℕ) (hl : ∀ n,3≤l n+1) (hL : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (w : ℂ) (d : ℝ) (m : ℤ) (a : ∀ n,Fin (l n+1)→ℂ)
    {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B)
    (π : ∀ n,X n→Ω[l n]) (hπ : ∀ n,Measurable (π n))
    (g : ∀ n,X n→ℂ) (hg : ∀ n,Measurable (g n))
    (D : ProbabilityMeasure (ℂ × (P×P))) :
    let W (n : ℕ) : ℝ := k n+1
    let paths n := crossoverArcCenterReferencePaths (l:=l n) (W n) m
    let Z n (x : X n) := (g n x,paths n (π n x))
    let c := crossoverArcCenterCoupling τ w
    let F n := crossoverArcCenterCompanionReferenceValue (k n) (W n) w d m (a n)
    Tendsto (fun n ↦ (μ n).map (Z n)) atTop (𝓝 D) →
    Tendsto (fun n ↦ (μ n).map (fun x ↦ (g n x,F n (π n x)))) atTop
      (𝓝 (D.map (fun u ↦ (u.1,crossoverArcPathResponse c.1 c.2 d (crossoverArcLogAngleFields u.2))))) := by
  intro W paths Z c F hZlaw
  let ν n := (μ n).map (π n)
  let cN n := crossoverArcCenterCoupling ((l n+1:ℝ)/W n) w
  let sample n (u : ℂ × (P×P)) := (u.1,crossoverArcSampledPathBorder (cN n).1 (cN n).2 d (crossoverArcLogAngleFields u.2) (l n))
  let lim (u : ℂ × (P×P)) := (u.1,crossoverArcPathResponse c.1 c.2 d (crossoverArcLogAngleFields u.2))
  have hs n : Continuous (sample n) := continuous_fst.prodMk
    (((continuous_crossoverArcSampledPathBorder _ _ d (l n)).comp continuous_crossoverArcLogAngleFields).comp continuous_snd)
  have hlim : Continuous lim := continuous_fst.prodMk
    (((continuous_crossoverArcPathResponse_center hτ w d).comp continuous_crossoverArcLogAngleFields).comp continuous_snd)
  have hp n : Continuous (paths n) := continuous_crossoverArcCenterReferencePaths _ _
  have hZ n : Measurable (Z n) := (hg n).prodMk ((hp n).measurable.comp (hπ n))
  have hPL := (ProbabilityMeasure.continuous_map (continuous_snd : Continuous (Prod.snd : ℂ × (P×P)→_))).continuousAt.tendsto.comp hZlaw
  have hpLaw : Tendsto (fun n ↦ (ν n).map (paths n)) atTop (𝓝 (D.map Prod.snd)) := by
    apply hPL.congr
    intro n
    change ((μ n).map (Z n)).map Prod.snd=((μ n).map (π n)).map (paths n)
    rw [map_map_crossoverArcMeasurable _ (hZ n) measurable_snd,map_map_crossoverArcMeasurable _ (hπ n) (hp n).measurable]
    rfl
  have hsLaw := tendsto_probabilityMeasure_map_of_varying_readout hZlaw sample (fun n ↦ (hs n).measurable) lim hlim (by
    intro σ hσ x x₀ hx
    have ht := ((continuous_crossoverArcLogAngleFields.comp continuous_snd).tendsto x₀).comp hx
    exact ((continuous_fst.tendsto x₀).comp hx).prodMk_nhds (tendsto_crossoverArcSampledPathBorder_center hτ (hRatio.comp hσ) w d (l ∘ σ) (hL.comp hσ) ht))
  have hM n : Measurable (F n) := measurable_crossoverArcCenterCompanionReferenceValue (hl n) _ _ _ _ _ _
  have hWidth : Tendsto W atTop atTop := tendsto_atTop_mono (fun n ↦ le_add_of_nonneg_right (by norm_num : 0≤(1:ℝ)))
    (tendsto_natCast_atTop_atTop.comp hk)
  have hW n : 0<W n := by unfold W; positivity
  obtain ⟨r,hr,H⟩ := exists_eventually_crossoverArcCenterCompanionRadialReferenceMean_sub_one_le l k hk W hW hWidth w d a hB ha
  have hGood := eventually_crossoverArcCenterCanonicalReference_sub_ideal_on_good_chart_of_path_limit l hl hL W hW hWidth
    hτ hRatio w d m a (fun n ↦ crossoverArcCenterCompanionRadialReferenceMean (k n) (W n) w d m (a n))
    hB ha ⟨r,hr,H m⟩ ν hpLaw
  apply tendsto_probabilityMeasure_map_of_coupling_tail μ (fun n ↦ (hs n).measurable.comp (hZ n))
    (fun n ↦ (hg n).prodMk ((hM n).comp (hπ n)))
    (hsLaw.congr (fun n ↦ map_map_crossoverArcMeasurable _ (hZ n) (hs n).measurable))
  intro e he
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [hGood (η/2) (half_pos hη) e he] with n hn
  obtain ⟨S,hS,hProb,hClose⟩ := hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  refine lt_of_le_of_lt ?_ (half_lt_self hη)
  have hPre : (μ n : Measure (X n)).real ((π n) ⁻¹' Sᶜ)≤η/2 := by
    simpa only [ν,Measure.real,ProbabilityMeasure.toMeasure_map,Measure.map_apply (hπ n) hS.compl] using hProb
  apply (measureReal_mono _ (measure_ne_top _ _)).trans hPre
  intro x hx hxS
  change e<dist (g n x,F n (π n x)) (sample n (Z n x)) at hx
  change e<dist (g n x,F n (π n x)) (g n x,_) at hx
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_eq_norm] at hx
  have h := hClose (π n x) hxS
  rw [← crossoverArcCenterCompanionReferenceValue_eq_canonical,crossoverArcCenterIdealReferenceValue_eq_sampled (hW n)] at h
  exact (not_lt_of_ge h) hx

theorem tendsto_crossoverArcJointCompanion_of_pathLaw
    {X : ℕ→Type} [∀ n,MeasurableSpace (X n)] (μ : ∀ n,ProbabilityMeasure (X n))
    (l k : ℕ→ℕ) (hl : ∀ n,3≤l n+1) (hL : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    {w : ℂ} (_hw : w≠0) (d : ℝ) (m : ℤ) (a : ∀ n,Fin (l n+1)→ℂ)
    {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B)
    (π : ∀ n,X n→Ω[l n]) (hπ : ∀ n,Measurable (π n))
    (g : ∀ n,X n→ℂ) (hg : ∀ n,Measurable (g n))
    (D : ProbabilityMeasure (ℂ × (P×P))) :
    let W (n : ℕ) : ℝ := k n+1
    let paths n := crossoverArcCenterReferencePaths (l:=l n) (W n) m
    let Z n (x : X n) := (g n x,paths n (π n x))
    let c := crossoverArcCenterCoupling τ w
    let F n := crossoverArcCenterCompanionReferenceValue (k n) (W n) w d m (a n)
    Tendsto (fun n ↦ (μ n).map (Z n)) atTop (𝓝 D) →
    Tendsto (fun n ↦ (μ n).map (fun x ↦ (g n x,F n (π n x)))) atTop
      (𝓝 (D.map (fun u ↦ (u.1,crossoverArcPathResponse c.1 c.2 d (crossoverArcLogAngleFields u.2))))) := by
  exact tendsto_crossoverArcJointCompanion_of_pathLaw_allMarks μ l k hl hL hk hτ hRatio w d m a hB ha π hπ g hg D

end NHBandPoisson
