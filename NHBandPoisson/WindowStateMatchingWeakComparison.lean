module

public import NHBandPoisson.FiniteFamilyMatchingContinuousTest
public import NHBandPoisson.FiniteStateVagueConvergence
public import NHBandPoisson.CoupledTestIntegral

/-! For finitely many finite window states, a tight common count
bound and small matched displacements make weak laws agree. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology

namespace NHBandPoisson

open FinitePlanarPoisson

theorem tendsto_sub_integral_of_windowStateMatching
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] {C : Type*} [Fintype C]
    (μ : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (μ n)]
    (x y : ∀ n,Ω n→C→State) (hx : ∀ n,Measurable (x n)) (hy : ∀ n,Measurable (y n))
    {R : ℝ} (hR : 0≤R)
    (hX : ∀ n A c j,j∈Finset.range (x n A c).1 → (x n A c).2 j∈closedBall (0:ℂ) R)
    (hY : ∀ n A c j,j∈Finset.range (y n A c).1 → (y n A c).2 j∈closedBall (0:ℂ) R)
    (hMatch : ∀ r>0,Tendsto (fun n ↦ (μ n).real {A | ¬∀ c,MatchesWithin r (x n A c) (y n A c)})
      atTop (𝓝 0))
    (hTight : ∀ η>0,∃ M : ℕ,∀ᶠ n in atTop,(μ n).real {A | ∃ c,M<(y n A c).1}<η)
    (F : BoundedContinuousFunction (C→PlanarVagueMeasure) ℝ) :
    Tendsto (fun n ↦
      (∫ A,F (fun c ↦ configuration (x n A c)) ∂μ n)-
        ∫ A,F (fun c ↦ configuration (y n A c)) ∂μ n) atTop (𝓝 0) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε/(8*(‖F‖+1))
  have hη : 0<η := by dsimp [η]; positivity
  obtain ⟨M,hM⟩ := hTight η hη
  obtain ⟨r,hr,hClose⟩ := exists_matching_displacement_for_continuousFamilyTest
    (⟨F,F.continuous⟩ : C((C→PlanarVagueMeasure),ℝ)) M hR (show 0<ε/2 by positivity)
  filter_upwards [hM,(tendsto_order.mp (hMatch r hr)).2 η hη] with n hn hm
  let Ω₀ := Ω n
  let f (A : Ω₀) := F (fun c ↦ configuration (x n A c))
  let g (A : Ω₀) := F (fun c ↦ configuration (y n A c))
  let d (A : Ω₀) := (A,A)
  have hd : Measurable d := measurable_id.prodMk measurable_id
  let γ := (μ n).map d
  let : IsProbabilityMeasure γ :=
    (Measure.isProbabilityMeasure_map_iff hd.aemeasurable).mpr inferInstance
  let D : Set (Ω₀×Ω₀) := {p | ¬∀ c,MatchesWithin r (x n p.1 c) (y n p.2 c)}
  let T : Set (Ω₀×Ω₀) := {p | ∃ c,M<(y n p.2 c).1}
  have hD : MeasurableSet D := by
    have hD' : D=(⋂ c : C,{p : Ω₀×Ω₀ | MatchesWithin r (x n p.1 c) (y n p.2 c)})ᶜ := by
      ext p
      simp [D]
    rw [hD']
    refine (MeasurableSet.iInter (fun c ↦ ?_)).compl
    have hL : Measurable (fun p : Ω₀×Ω₀ ↦ x n p.1 c) :=
      (measurable_pi_apply c).comp ((hx n).comp measurable_fst)
    have hR : Measurable (fun p : Ω₀×Ω₀ ↦ y n p.2 c) :=
      (measurable_pi_apply c).comp ((hy n).comp measurable_snd)
    exact (hL.prodMk hR) (measurableSet_matchesWithin r)
  have hT : MeasurableSet T := by
    have hT' : T=⋃ c : C,{p : Ω₀×Ω₀ | M<(y n p.2 c).1} := by ext p; simp [T]
    rw [hT']
    exact MeasurableSet.iUnion (fun c ↦ measurableSet_lt measurable_const
      (measurable_fst.comp ((measurable_pi_apply c).comp ((hy n).comp measurable_snd))))
  have hf : Measurable f := F.continuous.measurable.comp (Measurable.of_eval fun c ↦
    continuous_configuration.measurable.comp ((measurable_pi_apply c).comp (hx n)))
  have hg : Measurable g := F.continuous.measurable.comp (Measurable.of_eval fun c ↦
    continuous_configuration.measurable.comp ((measurable_pi_apply c).comp (hy n)))
  have hAgree (p : Ω₀×Ω₀) (hp : p∉D∪T) : |f p.1-g p.2|≤ε/2 := by
    have hxy : ∀ c,MatchesWithin r (x n p.1 c) (y n p.2 c) := not_not.mp (not_or.mp hp).1
    have hCount c : (x n p.1 c).1≤M := by
      rw [(hxy c).count_eq]
      exact le_of_not_gt (fun h ↦ hp (Or.inr ⟨c,h⟩))
    exact (hClose (x n p.1) (y n p.2) hCount (hX n p.1) (hY n p.2) hxy).le
  have hFirst : γ.map Prod.fst=μ n := by
    rw [Measure.map_map measurable_fst hd]
    exact Measure.map_id
  have hSecond : γ.map Prod.snd=μ n := by
    rw [Measure.map_map measurable_snd hd]
    exact Measure.map_id
  have hBad : γ.real (D∪T)<2*η := by
    refine (measureReal_union_le D T).trans_lt ?_
    rw [measureReal_def,measureReal_def,Measure.map_apply hd hD,Measure.map_apply hd hT,
      ← measureReal_def,← measureReal_def]
    exact (add_lt_add hm hn).trans_eq (two_mul η).symm
  have hInt := abs_integral_sub_le_of_coupling γ hf hg (by positivity : 0≤ε/2)
    (fun _ ↦ F.norm_coe_le_norm _) (fun _ ↦ F.norm_coe_le_norm _) (hD.union hT) hAgree
  rw [hFirst,hSecond] at hInt
  rw [Real.dist_eq,sub_zero]
  refine hInt.trans_lt ?_
  have hh : ε=(8*(‖F‖+1))*η := by dsimp [η]; field_simp
  nlinarith only [hh,hBad.le,hη,norm_nonneg F,
    mul_nonneg (norm_nonneg F) (sub_nonneg.mpr hBad.le)]

end NHBandPoisson
