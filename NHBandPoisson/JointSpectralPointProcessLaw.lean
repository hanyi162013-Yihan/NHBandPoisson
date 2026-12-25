module

public import NHBandPoisson.JointPlanarLaplaceConvergence
public import NHBandPoisson.RecenteredWindowConfigurationLaw

/-! Joint laws of the full unfolded spectra and of independent full
planar Poisson processes. Compact Laplace tests only see restrictions. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

open PlanarVagueMeasure

variable {I : Type*} [Fintype I]

def jointUnitPlanarPoissonLaw : ProbabilityMeasure (I → PlanarVagueMeasure) :=
  ⟨Measure.pi (fun _ : I ↦ (unitPlanarPoissonLaw : Measure PlanarVagueMeasure)),inferInstance⟩

theorem jointUnitPlanarPoissonLaw_innerRegular :
    (jointUnitPlanarPoissonLaw (I:=I) : Measure (I → PlanarVagueMeasure)).InnerRegularWRT IsCompact IsOpen := by
  classical
  let : Countable I := Finite.to_countable
  let : BorelSpace PlanarPoissonSample.State := by
    change BorelSpace ((m : ℕ) → PlanarPoissonWindow.State m)
    infer_instance
  let : BorelSpace (I → PlanarPoissonSample.State) := Pi.borelSpace
  let P := Measure.pi (fun _ : I ↦ PlanarPoissonSample.law)
  let G (x : I → PlanarPoissonSample.State) (i : I) := PlanarPoissonSample.configuration (x i)
  have hG : Continuous G := continuous_pi fun i ↦ PlanarPoissonSample.continuous_configuration.comp (continuous_apply i)
  have hLaw : P.map G = (jointUnitPlanarPoissonLaw (I:=I) : Measure (I → PlanarVagueMeasure)) := by
    unfold P G jointUnitPlanarPoissonLaw
    rw [Measure.pi_map_pi (fun _ ↦ PlanarPoissonSample.continuous_configuration.measurable.aemeasurable)]
    rfl
  rw [← hLaw]
  intro U hU r hr
  rw [Measure.map_apply hG.measurable hU.measurableSet] at hr
  obtain ⟨S,hSU,hS,hrS⟩ := innerRegular_isCompact_isClosed_measurableSet_of_finite P
    (hU.preimage hG).measurableSet r hr
  have hK : IsCompact (G '' S) := hS.1.image hG
  refine ⟨G '' S,Set.image_subset_iff.mpr hSU,hK,?_⟩
  rw [Measure.map_apply hG.measurable hK.isClosed.measurableSet]
  exact hrS.trans_le (measure_mono (Set.subset_preimage_image _ _))

omit [Fintype I] in
def jointScaledBandConfiguration {W L : ℕ} (s : I → ℝ) (z : I → ℂ) (A : BandMatrix W L) (i : I) :
    PlanarVagueMeasure :=
  ofFinite (fun j ↦ (s i:ℂ)*(orderedEigenvalues A j-z i))

omit [Fintype I] in
theorem measurable_jointScaledBandConfiguration {W L : ℕ} (s : I → ℝ) (z : I → ℂ) :
    Measurable (jointScaledBandConfiguration (W:=W) (L:=L) s z) :=
  Measurable.of_eval fun i ↦ continuous_ofFinite.measurable.comp (measurable_unfoldedRingEigenvalues (s i) (z i))

omit [Fintype I] in
def jointScaledBandSpectralPointProcessLaw {W L : ℕ} (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ]
    (s : I → ℝ) (z : I → ℂ) : ProbabilityMeasure (I → PlanarVagueMeasure) :=
  ⟨μ.map (jointScaledBandConfiguration s z), (Measure.isProbabilityMeasure_map_iff
    (measurable_jointScaledBandConfiguration s z).aemeasurable).mpr inferInstance⟩

def jointLaplaceTestFunction (f : I → PlanarLaplaceTest) : BoundedContinuousFunction (I → PlanarVagueMeasure) ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun p ↦ ∏ i,(laplace (p i) (f i):ℝ), continuous_finsetProd _ fun i _ ↦
      continuous_subtype_val.comp ((continuous_apply (f i)).comp (continuous_laplace.comp (continuous_apply i)))⟩
    1 (fun p q ↦ by
      change dist (∏ i,(laplace (p i) (f i):ℝ)) (∏ i,(laplace (q i) (f i):ℝ)) ≤ 1
      rw [Real.dist_eq,abs_le]
      have hA (x : I → PlanarVagueMeasure) : (∏ i,(laplace (x i) (f i):ℝ)) ∈ Icc (0:ℝ) 1 :=
        ⟨Finset.prod_nonneg fun i _ ↦ (laplace (x i) (f i)).property.1,
          Finset.prod_le_one₀ (fun i _ ↦ (laplace (x i) (f i)).property.1)
            (fun i _ ↦ (laplace (x i) (f i)).property.2)⟩
      exact ⟨by linarith only [(hA p).1,(hA q).2],by linarith only [(hA p).2,(hA q).1]⟩)

theorem laplace_eq_of_measure_restrict {p q : PlanarVagueMeasure} {B : Set ℂ} (hB : MeasurableSet B)
    (hpq : p.measure=q.measure.restrict B) (f : PlanarLaplaceTest)
    (hf : Function.support (f.val : ℂ → ℝ) ⊆ B) :
    laplace p f = laplace q f := by
  apply Subtype.ext
  change Real.exp (-testIntegral f.val p)=Real.exp (-testIntegral f.val q)
  rw [testIntegral_eq_of_measure_restrict hB hpq f.val hf]

theorem integral_jointLaplaceTestFunction_independentWindowFamilyLaw
    {B : I → Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i))
    (f : I → PlanarLaplaceTest) (hf : ∀ i,Function.support ((f i).val : ℂ → ℝ) ⊆ B i) :
    (∫ p,jointLaplaceTestFunction f p ∂independentPlanarWindowFamilyLaw B hBb) =
      ∫ p,jointLaplaceTestFunction f p ∂jointUnitPlanarPoissonLaw (I:=I) := by
  let F (i : I) (p : PlanarVagueMeasure) := (laplace p (f i):ℝ)
  change (∫ p,(∏ i,F i (p i)) ∂Measure.pi
    (fun i ↦ (FinitePlanarPoisson.windowLaw (B i) (hBb i):Measure PlanarVagueMeasure))) =
    ∫ p,(∏ i,F i (p i)) ∂Measure.pi (fun _ : I ↦ (unitPlanarPoissonLaw : Measure PlanarVagueMeasure))
  rw [integral_fintype_prod_eq_prod F,integral_fintype_prod_eq_prod F]
  apply Finset.prod_congr rfl
  intro i _
  have hF : Continuous (F i) := continuous_subtype_val.comp ((continuous_apply (f i)).comp continuous_laplace)
  rw [← PlanarPoissonSample.map_law_restrictedConfiguration (hB i) (hBb i),
    integral_map (PlanarPoissonSample.measurable_restrictedConfiguration (hB i) (hBb i)).aemeasurable
      hF.aestronglyMeasurable]
  change _ = ∫ p,F i p ∂PlanarPoissonSample.law.map PlanarPoissonSample.configuration
  rw [integral_map PlanarPoissonSample.continuous_configuration.measurable.aemeasurable hF.aestronglyMeasurable]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  exact congrArg Subtype.val (laplace_eq_of_measure_restrict (hB i) rfl (f i) (hf i))

end NHBandPoisson
