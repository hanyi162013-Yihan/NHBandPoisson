module

public import NHBandPoisson.FinitePlanarPoissonRestriction
public import NHBandPoisson.PlanarPoissonWindowCounts

/-! The finite Poisson law with area intensity in a bounded Borel
window is the restriction of the unit planar Poisson sample. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Set Function
open scoped ENNReal NNReal CompactlySupported

namespace NHBandPoisson

noncomputable section

namespace PlanarPoissonWindow

/-- Forget the annular support type of the marked locations. -/
def toFiniteState {m : ℕ} (p : State m) : FinitePlanarPoisson.State :=
  (p.1,fun i ↦ (p.2 i:ℂ))

theorem measurable_toFiniteState (m : ℕ) : Measurable (toFiniteState (m:=m)) :=
  measurable_fst.prodMk (Measurable.of_eval fun i ↦
    measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_snd))

instance isFiniteMeasure_area_region (m : ℕ) : IsFiniteMeasure (volume.restrict (region m)) := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact (area_ne_top m).lt_top

theorem map_law_toFiniteState (m : ℕ) :
    (law m).map toFiniteState=FinitePlanarPoisson.stateLaw (volume.restrict (region m)) := by
  let F (x : ℕ→support m) (i : ℕ) : ℂ := (x i:ℂ)
  have hF : Measurable F := Measurable.of_eval fun i ↦
    measurable_subtype_coe.comp (measurable_pi_apply i)
  change ((poissonMeasure (rate m)).prod (Measure.infinitePi (fun _ : ℕ ↦ positions m))).map
    (Prod.map id F)=_
  rw [← Measure.map_prod_map _ _ measurable_id hF,Measure.map_id]
  have hPi : (Measure.infinitePi (fun _ : ℕ ↦ positions m)).map F=
      Measure.infinitePi (fun _ : ℕ ↦ (positions m).map Subtype.val) :=
    Measure.infinitePi_map_pi _ (fun _ ↦ measurable_subtype_coe)
  rw [hPi]
  simp_rw [map_positions,FinitePlanarPoisson.stateLaw,FinitePlanarPoisson.rate,
    FinitePlanarPoisson.positions,Measure.restrict_apply_univ,ite_eq_right (area_ne_zero m)]
  rfl

open FinitePlanarPoisson in
theorem integral_laplace_restrictedConfiguration (m : ℕ) {B : Set ℂ} (hB : MeasurableSet B)
    (f : PlanarLaplaceTest) :
    (∫ p : State m,(PlanarVagueMeasure.laplace
      (FinitePlanarPoisson.configuration (restrictState B (toFiniteState p))) f:ℝ) ∂law m)=
      Real.exp (-(∫ z,1-Real.exp (-f.val z) ∂(volume.restrict (region m)).restrict B)) := by
  let F := FinitePlanarPoisson.configuration ∘ restrictState B
  have hF : Measurable F := continuous_configuration.measurable.comp (measurable_restrictState hB)
  have hL : Continuous (fun p : PlanarVagueMeasure ↦ (PlanarVagueMeasure.laplace p f:ℝ)) :=
    continuous_subtype_val.comp ((continuous_apply f).comp PlanarVagueMeasure.continuous_laplace)
  have h := integral_map (hF.comp (measurable_toFiniteState m)).aemeasurable hL.aestronglyMeasurable
    (μ:=law m)
  change (∫ p,(PlanarVagueMeasure.laplace p f:ℝ) ∂(law m).map (F ∘ toFiniteState))=_ at h
  change (∫ p,(PlanarVagueMeasure.laplace ((F ∘ toFiniteState) p) f:ℝ) ∂law m)=_
  rw [← h,← Measure.map_map hF (measurable_toFiniteState m),map_law_toFiniteState]
  unfold F
  rw [map_stateLaw_restrictedConfiguration _ hB,integral_law_laplace]

end PlanarPoissonWindow

namespace PlanarPoissonSample

open FinitePlanarPoisson (restrictState)

def restrictedConfiguration (B : Set ℂ) (x : State) : PlanarVagueMeasure :=
  ⟨(atoms x).restrict B,inferInstance⟩

theorem restrictedConfiguration_eq_finiteSum (x : State) (k : ℕ)
    {B : Set ℂ} (hB : MeasurableSet B) (hSub : B⊆ball (0:ℂ) k) :
    restrictedConfiguration B x=PlanarVagueMeasure.finiteSum (fun m : Finset.range k ↦
      FinitePlanarPoisson.configuration (restrictState B (PlanarPoissonWindow.toFiniteState (x m.val)))) := by
  apply PlanarVagueMeasure.ext_measure
  apply Measure.ext
  intro S hS
  change (atoms x).restrict B S=(∑ m : Finset.range k,
    (FinitePlanarPoisson.configuration (restrictState B (PlanarPoissonWindow.toFiniteState (x m.val)))).measure) S
  rw [Measure.restrict_apply hS,atoms_apply_eq_finsetSum_of_subset_ball x k (hS.inter hB)
    (inter_subset_right.trans hSub),Measure.finsetSum_apply _ _ S]
  rw [← Finset.sum_coe_sort (Finset.range k) (fun m : ℕ ↦ PlanarPoissonWindow.atoms (x m) (S∩B))]
  apply Finset.sum_congr rfl
  intro m _
  rw [FinitePlanarPoisson.measure_configuration_restrictState hB,Measure.restrict_apply hS,
    FinitePlanarPoisson.measure_configuration]
  rfl

theorem measurable_restrictedConfiguration {B : Set ℂ} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) : Measurable (restrictedConfiguration B) := by
  obtain ⟨R,_,hBR⟩ := hBb.subset_ball_lt 0 (0:ℂ)
  obtain ⟨k,hk⟩ := exists_nat_gt R
  have he : restrictedConfiguration B=(fun x ↦ PlanarVagueMeasure.finiteSum (fun m : Finset.range k ↦
      FinitePlanarPoisson.configuration (restrictState B (PlanarPoissonWindow.toFiniteState (x m.val))))) :=
    funext (fun x ↦ restrictedConfiguration_eq_finiteSum x k hB (hBR.trans (ball_subset_ball hk.le)))
  rw [he]
  have hA : Continuous (fun p : (Finset.range k)→FinitePlanarPoisson.State ↦
      PlanarVagueMeasure.finiteSum (fun m ↦ FinitePlanarPoisson.configuration (p m))) :=
    PlanarVagueMeasure.continuous_finiteSum.comp
      (continuous_pi fun m ↦ FinitePlanarPoisson.continuous_configuration.comp (continuous_apply m))
  exact hA.measurable.comp (Measurable.of_eval fun m ↦
    (FinitePlanarPoisson.measurable_restrictState hB).comp
      ((PlanarPoissonWindow.measurable_toFiniteState m.val).comp (measurable_pi_apply m.val)))

private theorem integral_restrictedConfiguration_laplace {B : Set ℂ}
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) (f : PlanarLaplaceTest) :
    (∫ x,(PlanarVagueMeasure.laplace (restrictedConfiguration B x) f:ℝ) ∂law)=
      Real.exp (-(∫ z,1-Real.exp (-f.val z) ∂(volume:Measure ℂ).restrict B)) := by
  let : IsFiniteMeasure ((volume:Measure ℂ).restrict B) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact FinitePlanarPoisson.boundedWindow_volume_lt_top hBb⟩
  obtain ⟨R,_,hBR⟩ := hBb.subset_ball_lt 0 (0:ℂ)
  obtain ⟨k,hk⟩ := exists_nat_gt R
  have hSub := hBR.trans (ball_subset_ball hk.le)
  let s := Finset.range k
  let g (m : s) (p : PlanarPoissonWindow.State m.val) :=
    (PlanarVagueMeasure.laplace (FinitePlanarPoisson.configuration
      (restrictState B (PlanarPoissonWindow.toFiniteState p))) f:ℝ)
  let G (p : (m : s)→PlanarPoissonWindow.State m.val) := ∏ m,g m (p m)
  have hg (m : s) : Measurable (g m) := by
    have hL : Continuous (fun p : PlanarVagueMeasure ↦ (PlanarVagueMeasure.laplace p f:ℝ)) :=
      continuous_subtype_val.comp ((continuous_apply f).comp PlanarVagueMeasure.continuous_laplace)
    exact hL.measurable.comp (FinitePlanarPoisson.continuous_configuration.measurable.comp
      ((FinitePlanarPoisson.measurable_restrictState hB).comp
        (PlanarPoissonWindow.measurable_toFiniteState m.val)))
  have hG : Measurable G := Finset.univ.measurable_fun_prod fun m _ ↦ (hg m).comp (measurable_pi_apply m)
  have hPoint (x : State) : (PlanarVagueMeasure.laplace (restrictedConfiguration B x) f:ℝ)=
      G (s.restrict x) := by
    rw [restrictedConfiguration_eq_finiteSum x k hB hSub,PlanarVagueMeasure.laplace_finiteSum]
    rfl
  simp_rw [hPoint]
  change (∫ x,G (s.restrict x) ∂Measure.infinitePi PlanarPoissonWindow.law)=_
  rw [integral_restrict_infinitePi PlanarPoissonWindow.law (s:=s) hG.aestronglyMeasurable]
  unfold G
  rw [integral_fintype_prod_eq_prod (μ:=fun m : s ↦ PlanarPoissonWindow.law m.val) g]
  unfold g
  simp_rw [PlanarPoissonWindow.integral_laplace_restrictedConfiguration _ hB,← Real.exp_sum,
    Finset.sum_neg_distrib]
  congr 2
  let F (z : ℂ) := 1-Real.exp (-f.val z)
  have hF : Continuous F := continuous_const.sub (Real.continuous_exp.comp f.val.continuous.neg)
  have hFi : Integrable F ((volume:Measure ℂ).restrict B) := by
    refine Integrable.of_bound hF.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ ?_)
    have he := Real.exp_nonneg (-f.val z)
    have he' := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (f.property z))
    rw [Real.norm_eq_abs,abs_le]
    change -1≤1-Real.exp (-f.val z) ∧ 1-Real.exp (-f.val z)≤1
    exact ⟨by linarith,by linarith⟩
  have hRst (m : s) : ((volume:Measure ℂ).restrict (PlanarPoissonWindow.region m.val)).restrict B=
      ((volume:Measure ℂ).restrict B).restrict (PlanarPoissonWindow.region m.val) := by
    rw [Measure.restrict_restrict hB,Measure.restrict_restrict (PlanarPoissonWindow.measurableSet_region _),
      inter_comm]
  change (∑ m : s, ∫ z,F z ∂((volume:Measure ℂ).restrict (PlanarPoissonWindow.region m.val)).restrict B)=
    ∫ z,F z ∂(volume:Measure ℂ).restrict B
  simp_rw [hRst]
  rw [← integral_iUnion_fintype (fun m : s ↦ PlanarPoissonWindow.measurableSet_region m.val)
      (fun m n hmn ↦ PlanarPoissonWindow.pairwise_disjoint_region (fun h ↦ hmn (Subtype.ext h)))
      (fun _ ↦ hFi.integrableOn),PlanarPoissonWindow.iUnion_region_eq_ball,
      Measure.restrict_restrict measurableSet_ball,inter_eq_right.mpr hSub]

/-- The unit planar sample restricted to a bounded Borel window has
the finite Poisson law of planar area on that window. -/
theorem map_law_restrictedConfiguration {B : Set ℂ} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) :
    law.map (restrictedConfiguration B)=(FinitePlanarPoisson.windowLaw B hBb:Measure PlanarVagueMeasure) := by
  obtain ⟨R,_,hBR⟩ := hBb.subset_ball_lt 0 (0:ℂ)
  obtain ⟨k,hk⟩ := exists_nat_gt R
  let s := Finset.range k
  let F (x : State) (m : s) := restrictState B (PlanarPoissonWindow.toFiniteState (x m.val))
  let A (p : s→FinitePlanarPoisson.State) :=
    PlanarVagueMeasure.finiteSum (fun m ↦ FinitePlanarPoisson.configuration (p m))
  have hF : Measurable F := Measurable.of_eval fun m ↦ (FinitePlanarPoisson.measurable_restrictState hB).comp
    ((PlanarPoissonWindow.measurable_toFiniteState m.val).comp (measurable_pi_apply m.val))
  have hA : Continuous A := PlanarVagueMeasure.continuous_finiteSum.comp
    (continuous_pi fun m ↦ FinitePlanarPoisson.continuous_configuration.comp (continuous_apply m))
  have hMapEq : (law.map F).map A=law.map (restrictedConfiguration B) := by
    rw [Measure.map_map hA.measurable hF]
    congr 1
    funext x
    exact (restrictedConfiguration_eq_finiteSum x k hB (hBR.trans (ball_subset_ball hk.le))).symm
  let ν : ProbabilityMeasure PlanarVagueMeasure :=
    ⟨law.map (restrictedConfiguration B),(Measure.isProbabilityMeasure_map_iff
      (measurable_restrictedConfiguration hB hBb).aemeasurable).mpr inferInstance⟩
  have hInner : (ν:Measure PlanarVagueMeasure).InnerRegularWRT IsCompact IsOpen := by
    change (law.map (restrictedConfiguration B)).InnerRegularWRT IsCompact IsOpen
    rw [← hMapEq]
    exact PlanarVagueMeasure.innerRegular_map_continuous (law.map F) hA
  let : IsFiniteMeasure ((volume:Measure ℂ).restrict B) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact FinitePlanarPoisson.boundedWindow_volume_lt_top hBb⟩
  change (ν:Measure PlanarVagueMeasure)=(FinitePlanarPoisson.law (volume.restrict B):Measure PlanarVagueMeasure)
  have he : ν=FinitePlanarPoisson.law (volume.restrict B) := by
    apply PlanarVagueMeasure.probabilityMeasure_eq_of_laplace_of_innerRegular hInner
      (FinitePlanarPoisson.law_innerRegular _)
    intro f
    have hL : Continuous (fun p : PlanarVagueMeasure ↦ (PlanarVagueMeasure.laplace p f:ℝ)) :=
      continuous_subtype_val.comp ((continuous_apply f).comp PlanarVagueMeasure.continuous_laplace)
    change (∫ p,(PlanarVagueMeasure.laplace p f:ℝ) ∂law.map (restrictedConfiguration B))=_
    rw [integral_map (measurable_restrictedConfiguration hB hBb).aemeasurable hL.aestronglyMeasurable,
      FinitePlanarPoisson.integral_law_laplace]
    exact integral_restrictedConfiguration_laplace hB hBb f
  exact congrArg (fun μ : ProbabilityMeasure PlanarVagueMeasure ↦ (μ:Measure PlanarVagueMeasure)) he

end PlanarPoissonSample

end

end NHBandPoisson
