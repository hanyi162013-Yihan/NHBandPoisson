module

public import NHBandPoisson.PlanarPoissonWindows
public import NHBandPoisson.PlanarLaplaceLawIdentity

/-! A finite Poisson process for an arbitrary finite intensity measure
on the plane, including intensities of mass zero. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators CompactlySupported

namespace NHBandPoisson.FinitePlanarPoisson

noncomputable section

def positions (σ : Measure ℂ) : Measure ℂ :=
  if σ univ=0 then Measure.dirac 0 else (σ univ)⁻¹ • σ

instance (σ : Measure ℂ) [IsFiniteMeasure σ] : IsProbabilityMeasure (positions σ) := by
  classical
  by_cases h : σ univ=0
  · rw [positions,ite_eq_left h]
    infer_instance
  · constructor
    rw [positions,ite_eq_right h,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel h (measure_ne_top σ _)]

theorem mass_mul_integral_positions (σ : Measure ℂ) [IsFiniteMeasure σ] (g : ℂ→ℝ) :
    (σ univ).toReal*(∫ z,g z ∂positions σ)=∫ z,g z ∂σ := by
  classical
  by_cases h : σ univ=0
  · have hσ : σ=0 := Measure.measure_univ_eq_zero.mp h
    simp [hσ]
  · have hMass : (σ univ).toReal≠0 := ENNReal.toReal_ne_zero.mpr ⟨h,measure_ne_top σ _⟩
    rw [positions,ite_eq_right h,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
      ← mul_assoc,mul_inv_cancel₀ hMass,one_mul]

def rate (σ : Measure ℂ) : ℝ≥0 := (σ univ).toNNReal

abbrev State := ℕ × (ℕ→ℂ)

def stateLaw (σ : Measure ℂ) : Measure State :=
  (poissonMeasure (rate σ)).prod (Measure.infinitePi (fun _ : ℕ ↦ positions σ))

instance (σ : Measure ℂ) [IsFiniteMeasure σ] : IsProbabilityMeasure (stateLaw σ) :=
  inferInstanceAs (IsProbabilityMeasure
    ((poissonMeasure (rate σ)).prod (Measure.infinitePi (fun _ : ℕ ↦ positions σ))))

def configuration (p : State) : PlanarVagueMeasure :=
  PlanarVagueMeasure.ofFinite (fun i : Finset.range p.1 ↦ p.2 i.val)

theorem continuous_configuration : Continuous configuration := by
  apply continuous_prod_of_discrete_left.mpr
  intro n
  change Continuous (fun x : ℕ→ℂ ↦ PlanarVagueMeasure.ofFinite (fun i : Finset.range n ↦ x i.val))
  exact PlanarVagueMeasure.continuous_ofFinite.comp (continuous_pi fun i ↦ continuous_apply i.val)

theorem measure_configuration (p : State) :
    (configuration p).measure=∑ i∈Finset.range p.1,Measure.dirac (p.2 i) := by
  change (∑ i : Finset.range p.1,Measure.dirac (p.2 i.val))=_
  exact Finset.sum_coe_sort (Finset.range p.1) (fun i : ℕ ↦ Measure.dirac (p.2 i))

theorem configuration_zero (x : ℕ→ℂ) : configuration (0,x)=PlanarVagueMeasure.empty := by
  apply PlanarVagueMeasure.ext_measure
  rw [measure_configuration]
  simp [PlanarVagueMeasure.empty]

theorem configuration_one (x : ℕ→ℂ) : configuration (1,x)=PlanarVagueMeasure.single (x 0) := by
  apply PlanarVagueMeasure.ext_measure
  rw [measure_configuration]
  simp [PlanarVagueMeasure.single]

theorem testIntegral_configuration (p : State) (f : C_c(ℂ,ℝ)) :
    PlanarVagueMeasure.testIntegral f (configuration p)=∑ i∈Finset.range p.1,f (p.2 i) := by
  rw [configuration,PlanarVagueMeasure.testIntegral_ofFinite]
  exact Finset.sum_coe_sort (Finset.range p.1) (fun i : ℕ ↦ f (p.2 i))

def law (σ : Measure ℂ) [IsFiniteMeasure σ] : ProbabilityMeasure PlanarVagueMeasure :=
  ⟨(stateLaw σ).map configuration,
    (Measure.isProbabilityMeasure_map_iff continuous_configuration.measurable.aemeasurable).mpr inferInstance⟩

theorem law_innerRegular (σ : Measure ℂ) [IsFiniteMeasure σ] :
    (law σ : Measure PlanarVagueMeasure).InnerRegularWRT IsCompact IsOpen :=
  PlanarVagueMeasure.innerRegular_map_continuous (stateLaw σ) continuous_configuration

/-- The Laplace test of the finitely many marked points in a sample. -/
def stateLaplace (f : ℂ→ℝ) (p : State) : ℝ :=
  Real.exp (-(∑ i∈Finset.range p.1,f (p.2 i)))

theorem measurable_stateLaplace {f : ℂ→ℝ} (hf : Measurable f) : Measurable (stateLaplace f) := by
  apply measurable_from_prod_countable_right
  intro n
  exact Real.continuous_exp.measurable.comp
    ((Finset.range n).measurable_fun_sum fun i _ ↦ hf.comp (measurable_pi_apply i)).neg

private theorem integral_iid_laplace (σ : Measure ℂ) [IsFiniteMeasure σ] (n : ℕ)
    {f : ℂ→ℝ} (hf : Measurable f) :
    (∫ x : ℕ→ℂ,stateLaplace f (n,x)
      ∂Measure.infinitePi (fun _ ↦ positions σ))=(∫ z,Real.exp (-f z) ∂positions σ)^n := by
  let s := Finset.range n
  let g (z : ℂ) := Real.exp (-f z)
  let G (x : s→ℂ) := ∏ i : s,g (x i)
  have hg : Measurable g := Real.continuous_exp.measurable.comp hf.neg
  have hG : Measurable G := Finset.univ.measurable_fun_prod fun i _ ↦ hg.comp (measurable_pi_apply i)
  have he (x : ℕ→ℂ) : stateLaplace f (n,x)=G (s.restrict x) := by
    change Real.exp (-(∑ i∈s,f (x i)))=_
    rw [← Finset.sum_neg_distrib,Real.exp_sum]
    exact (Finset.prod_coe_sort s (fun i ↦ Real.exp (-f (x i)))).symm
  simp_rw [he]
  rw [integral_restrict_infinitePi (fun _ : ℕ ↦ positions σ) (s:=s) hG.aestronglyMeasurable]
  exact (integral_fintype_prod_eq_pow g).trans (by simp [s,g])

/-- The finite Poisson Laplace identity for a nonnegative measurable test. -/
theorem integral_stateLaplace (σ : Measure ℂ) [IsFiniteMeasure σ]
    {f : ℂ→ℝ} (hf : Measurable f) (hf₀ : ∀ z,0≤f z) :
    (∫ p,stateLaplace f p ∂stateLaw σ)=Real.exp (-(∫ z,1-Real.exp (-f z) ∂σ)) := by
  let g (z : ℂ) := Real.exp (-f z)
  let u := ∫ z,g z ∂positions σ
  let a := (σ univ).toReal
  have hF : Integrable (stateLaplace f) (stateLaw σ) :=
    Integrable.of_bound (measurable_stateLaplace hf).aestronglyMeasurable 1
      (Eventually.of_forall fun p ↦ by
        rw [stateLaplace,Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff]
        exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦ hf₀ (p.2 i)))
  unfold stateLaw
  rw [integral_prod _ hF]
  simp_rw [integral_iid_laplace σ _ hf]
  rw [PlanarPoissonWindow.integral_poisson_pow]
  have hg₀ (z : ℂ) : 0≤g z := Real.exp_nonneg _
  have hg₁ (z : ℂ) : g z≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf₀ z))
  have hgi : Integrable g (positions σ) := by
    apply Integrable.of_bound (Real.continuous_exp.measurable.comp hf.neg).aestronglyMeasurable 1
    exact Eventually.of_forall fun z ↦ by
      change ‖g z‖≤1
      rw [Real.norm_of_nonneg (hg₀ z)]
      exact hg₁ z
  have hInt : (∫ z,1-g z ∂positions σ)=1-u := by
    rw [integral_sub (integrable_const _) hgi]
    simp [u]
  have he := mass_mul_integral_positions σ (fun z ↦ 1-g z)
  change a*(∫ z,1-g z ∂positions σ)=_ at he
  rw [hInt] at he
  congr 1
  change a*(u-1)=-(∫ z,1-g z ∂σ)
  linarith only [he]

/-- The finite Poisson law has the usual Laplace functional with its
specified intensity measure. -/
theorem integral_law_laplace (σ : Measure ℂ) [IsFiniteMeasure σ] (f : PlanarLaplaceTest) :
    (∫ p,(PlanarVagueMeasure.laplace p f:ℝ) ∂law σ)=
      Real.exp (-(∫ z,1-Real.exp (-f.val z) ∂σ)) := by
  have hL : Continuous (fun p : PlanarVagueMeasure ↦ (PlanarVagueMeasure.laplace p f:ℝ)) :=
    continuous_subtype_val.comp ((continuous_apply f).comp PlanarVagueMeasure.continuous_laplace)
  change (∫ p,(PlanarVagueMeasure.laplace p f:ℝ) ∂(stateLaw σ).map configuration)=_
  rw [integral_map continuous_configuration.measurable.aemeasurable hL.aestronglyMeasurable]
  convert integral_stateLaplace σ f.val.continuous.measurable f.property using 1
  congr 1
  funext p
  change Real.exp (-PlanarVagueMeasure.testIntegral f.val (configuration p))=_
  rw [testIntegral_configuration]
  rfl

end

end NHBandPoisson.FinitePlanarPoisson
