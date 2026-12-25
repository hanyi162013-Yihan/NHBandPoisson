module

public import NHBandPoisson.WindowImageBandConfiguration
public import NHBandPoisson.PlanarPoissonBorelLaplace
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! The transformed finite target is the corresponding image of the
same unit planar Poisson sample used for the full point process. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal CompactlySupported BigOperators

namespace NHBandPoisson.PlanarPoissonSample

open FinitePlanarPoisson

noncomputable section

variable {I : Type*} [Fintype I]

theorem isFiniteMeasure_atoms_restrict (x : State) {B : Set ℂ}
    (hBb : Bornology.IsBounded B) : IsFiniteMeasure ((atoms x).restrict B) :=
  isFiniteMeasure_restrict.mpr
    (measure_ne_top_of_subset subset_closure hBb.isCompact_closure.measure_lt_top.ne)

def imageConfiguration (B : I→Set ℂ) (T : I→ℂ→ℂ)
    (hBb : ∀ i,Bornology.IsBounded (B i)) (x : State) : PlanarVagueMeasure :=
  let : ∀ i,IsFiniteMeasure ((atoms x).restrict (B i)) := fun i ↦ isFiniteMeasure_atoms_restrict x (hBb i)
  ⟨∑ i,((atoms x).restrict (B i)).map (T i),inferInstance⟩

private theorem atoms_restrict_eq_finsetSum (x : State) (k : ℕ) {B : Set ℂ}
    (hB : MeasurableSet B) (hSub : B⊆ball (0:ℂ) k) :
    (atoms x).restrict B=∑ m : Finset.range k,(PlanarPoissonWindow.atoms (x m.val)).restrict B := by
  apply Measure.ext
  intro S hS
  rw [Measure.restrict_apply hS,atoms_apply_eq_finsetSum_of_subset_ball x k (hS.inter hB)
    (inter_subset_right.trans hSub),Measure.finsetSum_apply _ _ S]
  rw [← Finset.sum_coe_sort (Finset.range k) (fun m : ℕ ↦ PlanarPoissonWindow.atoms (x m) (S∩B))]
  exact Finset.sum_congr rfl (fun m _ ↦ (Measure.restrict_apply hS).symm)

theorem imageConfiguration_eq_annular_finiteSum {B : I→Set ℂ} {T : I→ℂ→ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i))
    (hT : ∀ i,Measurable (T i)) (x : State) (k : ℕ) (hSub : ∀ i,B i⊆ball (0:ℂ) k) :
    imageConfiguration B T hBb x=PlanarVagueMeasure.finiteSum (fun m : Finset.range k ↦
      windowImageConfiguration B T (PlanarPoissonWindow.toFiniteState (x m.val))) := by
  apply PlanarVagueMeasure.ext_measure
  change (∑ i,((atoms x).restrict (B i)).map (T i))=
    ∑ m : Finset.range k,(windowImageConfiguration B T (PlanarPoissonWindow.toFiniteState (x m.val))).measure
  simp_rw [measure_windowImageConfiguration hB hT]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [atoms_restrict_eq_finsetSum x k (hB i) (hSub i),Measure.map_finset_sum' (hT i).aemeasurable]
  simp only [FinitePlanarPoisson.measure_configuration,PlanarPoissonWindow.toFiniteState,PlanarPoissonWindow.atoms]

private theorem continuous_assemble_images {J : Type*} [Fintype J] :
    Continuous (fun p : (J×I)→FinitePlanarPoisson.State ↦ PlanarVagueMeasure.finiteSum (fun j ↦
      PlanarVagueMeasure.finiteSum (fun i ↦ FinitePlanarPoisson.configuration (p (j,i))))) := by
  have hA : Continuous (fun p : I→FinitePlanarPoisson.State ↦
      PlanarVagueMeasure.finiteSum (fun i ↦ FinitePlanarPoisson.configuration (p i))) :=
    PlanarVagueMeasure.continuous_finiteSum.comp
      (continuous_pi fun i ↦ FinitePlanarPoisson.continuous_configuration.comp (continuous_apply i))
  exact PlanarVagueMeasure.continuous_finiteSum.comp
    (continuous_pi fun j ↦ hA.comp (continuous_pi fun i ↦ continuous_apply (j,i)))

private theorem exists_imageConfiguration_state_representation {B : I→Set ℂ} {T : I→ℂ→ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i)) (hT : ∀ i,Measurable (T i)) :
    ∃ (k : ℕ) (F : State→((Finset.range k)×I)→FinitePlanarPoisson.State),Measurable F ∧
      imageConfiguration B T hBb=(fun p : ((Finset.range k)×I)→FinitePlanarPoisson.State ↦
        PlanarVagueMeasure.finiteSum (fun m ↦ PlanarVagueMeasure.finiteSum (fun i ↦
          FinitePlanarPoisson.configuration (p (m,i))))) ∘ F := by
  obtain ⟨R,_,hBR⟩ := (Bornology.isBounded_iUnion.mpr hBb).subset_ball_lt 0 (0:ℂ)
  obtain ⟨k,hk⟩ := exists_nat_gt R
  let F (x : State) (v : (Finset.range k)×I) :=
    windowImageStates B T (PlanarPoissonWindow.toFiniteState (x v.1.val)) v.2
  refine ⟨k,F,Measurable.of_eval fun v ↦ (measurable_pi_apply v.2).comp
    ((measurable_windowImageStates hB hT).comp
      ((PlanarPoissonWindow.measurable_toFiniteState v.1.val).comp (measurable_pi_apply v.1.val))),?_⟩
  funext x
  exact imageConfiguration_eq_annular_finiteSum hB hBb hT x k fun i ↦
    (subset_iUnion B i).trans (hBR.trans (ball_subset_ball hk.le))

theorem measurable_imageConfiguration {B : I→Set ℂ} {T : I→ℂ→ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i)) (hT : ∀ i,Measurable (T i)) :
    Measurable (imageConfiguration B T hBb) := by
  obtain ⟨k,F,hF,hEq⟩ := exists_imageConfiguration_state_representation hB hBb hT
  rw [hEq]
  exact (continuous_assemble_images (I:=I) (J:=Finset.range k)).measurable.comp hF

theorem imageConfiguration_innerRegular {B : I→Set ℂ} {T : I→ℂ→ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i)) (hT : ∀ i,Measurable (T i)) :
    (law.map (imageConfiguration B T hBb)).InnerRegularWRT IsCompact IsOpen := by
  obtain ⟨k,F,hF,hEq⟩ := exists_imageConfiguration_state_representation hB hBb hT
  have hC := continuous_assemble_images (I:=I) (J:=Finset.range k)
  rw [hEq,← Measure.map_map hC.measurable hF]
  exact PlanarVagueMeasure.innerRegular_map_continuous _ hC

theorem testIntegral_imageConfiguration {B : I→Set ℂ} {T : I→ℂ→ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i)) (hT : ∀ i,Measurable (T i))
    (x : State) (f : C_c(ℂ,ℝ)) :
    PlanarVagueMeasure.testIntegral f (imageConfiguration B T hBb x)=
      ∫ z,windowImageTest B T f z ∂atoms x := by
  let σ (i : I) := (atoms x).restrict (B i)
  let τ (i : I) := (σ i).map (T i)
  let G (i : I) (z : ℂ) := f (T i z)
  let : ∀ i,IsFiniteMeasure (σ i) := fun i ↦ isFiniteMeasure_atoms_restrict x (hBb i)
  let : ∀ i,IsFiniteMeasure (τ i) := fun i ↦ inferInstanceAs (IsFiniteMeasure ((σ i).map (T i)))
  have hf : Measurable (fun z : ℂ ↦ f z) := f.continuous.measurable
  have hG (i : I) : Measurable (G i) := hf.comp (hT i)
  have hGI (i : I) : Integrable (G i) (σ i) := by
    apply Integrable.of_bound (hG i).aestronglyMeasurable ‖f.toBoundedContinuousFunction‖
    exact ae_of_all _ (fun z ↦ f.toBoundedContinuousFunction.norm_coe_le_norm (T i z))
  have hfI (i : I) : Integrable (fun z ↦ f z) (τ i) := f.integrable
  have hGInd (i : I) : Integrable ((B i).indicator (G i)) (atoms x) :=
    (show IntegrableOn (G i) (B i) (atoms x) from hGI i).integrable_indicator (hB i)
  change (∫ z,f z ∂(∑ i,τ i))=∫ z,∑ i,(B i).indicator (G i) z ∂atoms x
  rw [integral_finsetSum_measure (fun i _ ↦ hfI i),integral_finsetSum _ (fun i _ ↦ hGInd i)]
  apply Finset.sum_congr rfl
  intro i _
  change (∫ z,f z ∂Measure.map (T i) (σ i))=_
  rw [integral_map (hT i).aemeasurable hf.aestronglyMeasurable,integral_indicator (hB i)]

/-- The finite image law is the pushforward of the actual unit
planar Poisson sample under the window and location maps. -/
theorem map_law_imageConfiguration {B : I→Set ℂ} {T : I→ℂ→ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i)) (hT : ∀ i,Measurable (T i)) :
    law.map (imageConfiguration B T hBb)=(unitWindowImageLaw hB hBb hT:Measure PlanarVagueMeasure) := by
  have hF := measurable_imageConfiguration hB hBb hT
  let μ : ProbabilityMeasure PlanarVagueMeasure :=
    ⟨law.map (imageConfiguration B T hBb),
      (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance⟩
  have hEq : μ=unitWindowImageLaw hB hBb hT := by
    have hInner : (μ:Measure PlanarVagueMeasure).InnerRegularWRT IsCompact IsOpen :=
      imageConfiguration_innerRegular hB hBb hT
    apply PlanarVagueMeasure.probabilityMeasure_eq_of_laplace_of_innerRegular hInner
      (unitWindowImageLaw_innerRegular hB hBb hT)
    intro f
    have hL : Continuous (fun p : PlanarVagueMeasure ↦ (PlanarVagueMeasure.laplace p f:ℝ)) :=
      continuous_subtype_val.comp ((continuous_apply f).comp PlanarVagueMeasure.continuous_laplace)
    change (∫ p,(PlanarVagueMeasure.laplace p f:ℝ) ∂law.map (imageConfiguration B T hBb))=_
    rw [integral_map hF.aemeasurable hL.aestronglyMeasurable,integral_unitWindowImageLaw_laplace]
    change (∫ x,Real.exp (-PlanarVagueMeasure.testIntegral f.val (imageConfiguration B T hBb x)) ∂law)=_
    simp_rw [testIntegral_imageConfiguration hB hBb hT]
    have hf : Measurable (f.val:ℂ→ℝ) := f.val.continuous.measurable
    exact integral_borelLaplace_of_bounded_support (MeasurableSet.iUnion hB) (Bornology.isBounded_iUnion.mpr hBb)
      (measurable_windowImageTest hB hT hf) (windowImageTest_nonneg B T f.property)
      (fun z hz ↦ windowImageTest_eq_zero_of_notMem_union T f.val hz)
  exact congrArg (fun P : ProbabilityMeasure PlanarVagueMeasure ↦ (P:Measure PlanarVagueMeasure)) hEq

end

end NHBandPoisson.PlanarPoissonSample
