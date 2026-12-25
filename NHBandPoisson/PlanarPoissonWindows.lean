module

public import NHBandPoisson.PlanarVagueMeasure
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.MetricSpace.Polish

/-! A finite Poisson sample in one annulus. Conditional on its Poisson
count, the positions are independent samples from normalized area. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Set
open scoped BigOperators ENNReal NNReal CompactlySupported

namespace NHBandPoisson.PlanarPoissonWindow

noncomputable section

def region (m : ℕ) : Set ℂ := {z | (m:ℝ)≤‖z‖ ∧ ‖z‖<(m:ℝ)+1}

def support (m : ℕ) : Set ℂ := {z | (m:ℝ)≤‖z‖ ∧ ‖z‖≤(m:ℝ)+1}

theorem measurableSet_region (m : ℕ) : MeasurableSet (region m) :=
  (measurableSet_le measurable_const continuous_norm.measurable).inter
    (measurableSet_lt continuous_norm.measurable measurable_const)

theorem isClosed_support (m : ℕ) : IsClosed (support m) :=
  (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

theorem region_subset_support (m : ℕ) : region m⊆support m :=
  fun _ hz ↦ ⟨hz.1,hz.2.le⟩

instance (m : ℕ) : PolishSpace (support m) := (isClosed_support m).polishSpace

theorem area_ne_top (m : ℕ) : volume (region m)≠⊤ := by
  have h : region m⊆closedBall (0:ℂ) ((m:ℝ)+1) := fun z hz ↦ by
    rw [mem_closedBall,dist_zero_right]
    exact hz.2.le
  have hCompact : IsCompact (closedBall (0:ℂ) ((m:ℝ)+1)) := isCompact_closedBall _ _
  have hh : volume (closedBall (0:ℂ) ((m:ℝ)+1))<⊤ := hCompact.measure_lt_top
  exact ne_top_of_le_ne_top hh.ne (measure_mono h)

theorem area_ne_zero (m : ℕ) : volume (region m)≠0 := by
  let V : Set ℂ := {z | (m:ℝ)<‖z‖ ∧ ‖z‖<(m:ℝ)+1}
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hNE : V.Nonempty := by
    refine ⟨(((m:ℝ)+1/2:ℝ):ℂ),?_⟩
    change (m:ℝ)<‖(((m:ℝ)+1/2:ℝ):ℂ)‖ ∧ ‖(((m:ℝ)+1/2:ℝ):ℂ)‖<(m:ℝ)+1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    constructor <;> linarith
  have hSub : V⊆region m := fun _ hz ↦ ⟨hz.1.le,hz.2⟩
  exact ((IsOpen.measure_pos (volume : Measure ℂ) hV hNE).trans_le (measure_mono hSub)).ne'

def positions (m : ℕ) : Measure (support m) :=
  (volume (region m))⁻¹ • (volume.restrict (region m)).comap Subtype.val

theorem map_positions (m : ℕ) :
    (positions m).map Subtype.val=(volume (region m))⁻¹ • volume.restrict (region m) := by
  rw [positions,Measure.map_smul _ measurable_subtype_coe.aemeasurable,
    map_comap_subtype_coe (isClosed_support m).measurableSet,
    Measure.restrict_restrict (isClosed_support m).measurableSet,
    Set.inter_eq_right.mpr (region_subset_support m)]

instance (m : ℕ) : IsProbabilityMeasure (positions m) := by
  constructor
  have hh := congrArg (fun μ : Measure ℂ ↦ μ univ) (map_positions m)
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ,
    Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,univ_inter,smul_eq_mul,
    ENNReal.inv_mul_cancel (area_ne_zero m) (area_ne_top m)] at hh
  exact hh

def rate (m : ℕ) : ℝ≥0 := (volume (region m)).toNNReal

abbrev State (m : ℕ) := ℕ × (ℕ → support m)

def law (m : ℕ) : Measure (State m) :=
  (poissonMeasure (rate m)).prod (Measure.infinitePi (fun _ : ℕ ↦ positions m))

instance (m : ℕ) : IsProbabilityMeasure (law m) := inferInstanceAs
  (IsProbabilityMeasure ((poissonMeasure (rate m)).prod (Measure.infinitePi (fun _ : ℕ ↦ positions m))))

def sumTest {m : ℕ} (f : C_c(ℂ, ℝ)) (p : State m) : ℝ :=
  ∑ i ∈ Finset.range p.1,f (p.2 i : ℂ)

theorem continuous_sumTest {m : ℕ} (f : C_c(ℂ, ℝ)) : Continuous (sumTest (m:=m) f) := by
  apply continuous_prod_of_discrete_left.mpr
  intro n
  change Continuous (fun x : ℕ → support m ↦ ∑ i ∈ Finset.range n,f (x i : ℂ))
  exact continuous_finsetSum _ fun i _ ↦ f.continuous.comp (continuous_subtype_val.comp (continuous_apply i))

def atoms {m : ℕ} (p : State m) : Measure ℂ :=
  ∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i : ℂ)

instance {m : ℕ} (p : State m) : IsFiniteMeasure (atoms p) :=
  inferInstanceAs (IsFiniteMeasure (∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i : ℂ)))

theorem integral_atoms {m : ℕ} (p : State m) (f : C_c(ℂ, ℝ)) :
    (∫ z,f z ∂atoms p)=sumTest f p := by
  unfold atoms sumTest
  rw [integral_finsetSum_measure (fun _ _ ↦ f.integrable)]
  exact Finset.sum_congr rfl (fun i _ ↦ integral_dirac f (p.2 i : ℂ))

theorem atoms_apply_eq_zero_of_disjoint {m : ℕ} (p : State m) {S : Set ℂ}
    (hS : MeasurableSet S) (h : Disjoint S (support m)) : atoms p S=0 := by
  rw [atoms,Measure.finsetSum_apply _ _ S]
  apply Finset.sum_eq_zero
  intro i _
  rw [Measure.dirac_apply' _ hS,Set.indicator_of_notMem (fun hi ↦ disjoint_left.mp h hi (p.2 i).property)]

private theorem integral_positions {m : ℕ} {g : ℂ → ℝ} (hg : Measurable g) :
    (∫ x : support m,g (x : ℂ) ∂positions m)=
      ((volume (region m)).toReal)⁻¹*(∫ z in region m,g z) := by
  rw [← integral_map measurable_subtype_coe.aemeasurable hg.aestronglyMeasurable,map_positions,
    integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]

private theorem integral_iid_exp_sum (m n : ℕ) (f : C_c(ℂ, ℝ)) :
    (∫ x : ℕ → support m,Real.exp (-(sumTest f (n,x))) ∂Measure.infinitePi (fun _ ↦ positions m))=
      (∫ x : support m,Real.exp (-f (x : ℂ)) ∂positions m)^n := by
  let g (x : support m) := Real.exp (-f (x : ℂ))
  let s := Finset.range n
  let G (x : s → support m) := ∏ i : s,g (x i)
  have hG : Continuous G := continuous_finsetProd _
    (fun i _ ↦ (Real.continuous_exp.comp (f.continuous.comp continuous_subtype_val).neg).comp (continuous_apply i))
  have hPoint (x : ℕ → support m) : Real.exp (-(sumTest f (n,x)))=G (s.restrict x) := by
    unfold sumTest G g
    rw [← Finset.sum_neg_distrib,Real.exp_sum]
    exact (Finset.prod_coe_sort s (fun i ↦ Real.exp (-f (x i : ℂ)))).symm
  simp_rw [hPoint]
  rw [integral_restrict_infinitePi (fun _ : ℕ ↦ positions m) (s:=s) hG.measurable.aestronglyMeasurable]
  exact (integral_fintype_prod_eq_pow g).trans (by simp [s,g])

theorem integral_poisson_pow (rate₀ : ℝ≥0) (u : ℝ) :
    (∫ n : ℕ,u^n ∂poissonMeasure rate₀)=Real.exp ((rate₀:ℝ)*(u-1)) := by
  rw [integral_poissonMeasure]
  have h := (NormedSpace.expSeries_div_hasSum_exp ((rate₀:ℝ)*u)).mul_left (Real.exp (-(rate₀:ℝ)))
  have hTerm (n : ℕ) :
      (Real.exp (-(rate₀:ℝ))*(rate₀:ℝ)^n/(n.factorial : ℕ)) • u^n=
        Real.exp (-(rate₀:ℝ))*(((rate₀:ℝ)*u)^n/(n.factorial : ℕ)) := by
    rw [smul_eq_mul,mul_pow]
    ring
  simp_rw [hTerm]
  rw [h.tsum_eq,← Real.exp_eq_exp_ℝ,← Real.exp_add]
  congr 1
  ring

/-- The Laplace functional of the Poisson sample in one annulus. -/
theorem integral_exp_neg_sumTest (m : ℕ) (f : PlanarLaplaceTest) :
    (∫ p,Real.exp (-(sumTest f.val p)) ∂law m)=
      Real.exp (-(∫ z in region m,1-Real.exp (-f.val z))) := by
  let g (z : ℂ) := Real.exp (-f.val z)
  have hg : Continuous g := Real.continuous_exp.comp f.val.continuous.neg
  have hg₁ (z : ℂ) : g z≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (f.property z))
  have hg₀ (z : ℂ) : 0≤g z := Real.exp_nonneg _
  let u : ℝ := ∫ x : support m,g (x : ℂ) ∂positions m
  have hu : Integrable (fun x : support m ↦ g (x : ℂ)) (positions m) :=
    Integrable.of_bound (hg.comp continuous_subtype_val).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hg₀ _)]; exact hg₁ _)
  have hF : Integrable (fun p : State m ↦ Real.exp (-(sumTest f.val p))) (law m) :=
    Integrable.of_bound (Real.continuous_exp.comp (continuous_sumTest f.val).neg).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff]
        exact neg_nonpos.mpr (Finset.sum_nonneg (fun _ _ ↦ f.property _)))
  change (∫ p,Real.exp (-(sumTest f.val p)) ∂(poissonMeasure (rate m)).prod
    (Measure.infinitePi (fun _ : ℕ ↦ positions m)))=_
  rw [integral_prod _ hF]
  simp_rw [integral_iid_exp_sum m,show (∫ x : support m,Real.exp (-f.val (x : ℂ)) ∂positions m)=u from rfl]
  rw [integral_poisson_pow]
  let a := (volume (region m)).toReal
  have ha : a≠0 := ENNReal.toReal_ne_zero.mpr ⟨area_ne_zero m,area_ne_top m⟩
  have hA : 1-u=a⁻¹*(∫ z in region m,1-g z) := by
    have h := integral_positions (m:=m) (g:=fun z ↦ 1-g z) (measurable_const.sub hg.measurable)
    change (∫ x : support m,1-g (x : ℂ) ∂positions m)=a⁻¹*(∫ z in region m,1-g z) at h
    rw [← h,integral_sub (integrable_const _) hu]
    simp [u]
  have hrate₀ : ((rate m:ℝ≥0):ℝ)=a := rfl
  rw [hrate₀]
  congr 1
  have hB : a*(1-u)=∫ z in region m,1-g z := by rw [hA,← mul_assoc,mul_inv_cancel₀ ha,one_mul]
  change a*(u-1)=-(∫ z in region m,1-g z)
  linarith only [hB]

end

end NHBandPoisson.PlanarPoissonWindow
