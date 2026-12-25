module

public import NHBandPoisson.CrossoverCompactFractionalGauge
public import NHBandPoisson.CrossoverCompactBridgeExit
public import NHBandPoisson.ObservationTotalVariationLimit

/-! A dilation of the largest heat step that vanishes in probability
does not change the uniform-topology weak path limit. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "E[" k "]" => EuclideanSpace ℂ (Fin k×Fin k)

theorem tendsto_crossoverCompactBridge_pathError_zero (k : ℕ) {TMin TMax δ K : ℝ}
    (hMin : 0<TMin) (hMax : TMin≤TMax) (hδ : 0<δ) (hK : 0<K)
    (l : ℕ→ℕ) (τ : ℕ→ℝ) (hτ : Tendsto τ atTop (𝓝 0))
    (hCrit : ∀ᶠ n in atTop,0<τ n ∧ 1≤l n ∧ TMin≤(l n+1:ℝ)*τ n ∧ (l n+1:ℝ)*τ n≤TMax)
    (γ : ∀ n,(Fin (l n+1)→G[k])→Fin (l n+1)→G[k])
    (hLoc : ∀ᶠ n in atTop,∀ x, (∀ i,ginibreAngularStepEnergy (x i)<δ) →
      ∀ e : ℝ,0≤e → (∀ i,ginibreAngularStepEnergy (x i)≤e^2) →
      dist (crossoverCompactBridgeInterpolatedPath (l n) (γ n x))
        (crossoverCompactBridgeInterpolatedPath (l n) x)≤K*e)
    {ε : ℝ} (hε : 0<ε) :
    Tendsto (fun n ↦ (ginibreSpectralHeatBridge k (τ n) (l n))
      {x | ε<dist (crossoverCompactBridgeInterpolatedPath (l n) (γ n x))
        (crossoverCompactBridgeInterpolatedPath (l n) x)}) atTop (𝓝 0) := by
  let e := ε/(2*K)
  have he : 0<e := div_pos hε (by positivity)
  let b := min δ (e^2)
  have hb : 0<b := lt_min hδ (sq_pos_of_pos he)
  have hExit := tendsto_crossoverCompactBridge_exit_zero k hMin hMax hb l τ hτ hCrit
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hExit
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hLoc] with n hn
  apply measure_mono
  intro x hx
  by_contra! h
  have hStep (i : Fin (l n+1)) : ginibreAngularStepEnergy (x i)<b :=
    lt_of_not_ge (fun hi ↦ h ⟨i,hi⟩)
  have hδ' (i : Fin (l n+1)) : ginibreAngularStepEnergy (x i)<δ :=
    (hStep i).trans_le (min_le_left _ _)
  have hE (i : Fin (l n+1)) : ginibreAngularStepEnergy (x i)≤e^2 :=
    (hStep i).le.trans (min_le_right _ _)
  have hBound := hn x hδ' e he.le hE
  have hKe : K*e=ε/2 := by unfold e; field_simp
  rw [hKe] at hBound
  change ε<dist (crossoverCompactBridgeInterpolatedPath (l n) (γ n x))
    (crossoverCompactBridgeInterpolatedPath (l n) x) at hx
  linarith only [hBound,hx,hε]

set_option maxHeartbeats 4600000 in
theorem tendsto_probabilityMeasure_map_of_coupled_dist_zero
    {X : ℕ→Type*} [∀ n,MeasurableSpace (X n)] {Y : Type*}
    [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (μ : ∀ n,ProbabilityMeasure (X n)) (f g : ∀ n,X n→Y)
    (hf : ∀ n,Measurable (f n)) (hg : ∀ n,Measurable (g n))
    (hDist : ∀ ε>0,Tendsto (fun n ↦ (μ n:Measure (X n))
      {x | ε<dist (f n x) (g n x)}) atTop (𝓝 0))
    {P : ProbabilityMeasure Y} (hP : Tendsto (fun n ↦ (μ n).map (g n)) atTop (𝓝 P)) :
    Tendsto (fun n ↦ (μ n).map (f n)) atTop (𝓝 P) := by
  let H := LevyProkhorov.probabilityMeasureHomeomorph (Ω:=Y)
  let p (n : ℕ) := (μ n).map (f n)
  let q (n : ℕ) := (μ n).map (g n)
  have hd : Tendsto (fun n ↦ dist (H (q n)) (H (p n))) atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    have hε' : 0<ε/2 := half_pos hε
    have hENN : 0<ENNReal.ofReal (ε/2) := ENNReal.ofReal_pos.mpr hε'
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((hDist (ε/2) hε').eventually (gt_mem_nhds hENN))
    refine ⟨N,fun n hn ↦ ?_⟩
    simp only [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
    rw [dist_comm]
    change levyProkhorovDist (p n:Measure Y) (q n:Measure Y)<ε
    refine (levyProkhorovDist_le_of_forall_le (p n:Measure Y) (q n:Measure Y) hε'.le ?_).trans_lt
      (half_lt_self hε)
    intro η A hη hA
    let E : Set (X n) := {x | ε/2<dist (f n x) (g n x)}
    have hPre : f n ⁻¹' A⊆g n ⁻¹' thickening η A∪E := by
      intro x hx
      by_cases hE : x∈E
      · exact Or.inr hE
      · apply Or.inl
        apply mem_thickening_iff.mpr
        exact ⟨f n x,hx,by
          rw [dist_comm]
          exact (le_of_not_gt hE).trans_lt hη⟩
    rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (hf n) hA,Measure.map_apply (hg n) isOpen_thickening.measurableSet]
    exact (measure_mono hPre).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl ((hN n hn).le.trans (ENNReal.ofReal_le_ofReal hη.le))))
  exact (H.symm.continuous.tendsto (H P)).comp
    (((H.continuous.tendsto P).comp hP).congr_dist hd)

end NHBandPoisson
