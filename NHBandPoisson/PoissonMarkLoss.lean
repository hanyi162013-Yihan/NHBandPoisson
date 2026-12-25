module

public import NHBandPoisson.PoissonMarkSpectral

/-! Failure of the half-mass test implies a unit loss. We keep the
threshold a on the aggregate mark separate from the threshold bW on
the derivative, so the limit in (7.3) needs no quantitative rate. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology Matrix

namespace NHBandPoisson

variable {W l : ℕ}

def poissonDerivativeWeight (p : OpenSpectralSample W l) (b : ℝ) : ℝ :=
  ∑ i,if (Real.sqrt (poissonSampleMark p i))⁻¹<b*W then poissonSampleMark p i else 0

def poissonDerivativeShare (p : OpenSpectralSample W l) (b : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (poissonDerivativeWeight p b/(∑ i,poissonSampleMark p i))

theorem measurable_poissonDerivativeShare (b : ℝ) :
    Measurable (fun p : OpenSpectralSample W l ↦ poissonDerivativeShare p b) := by
  have hm : Measurable (fun p : OpenSpectralSample W l ↦ poissonDerivativeWeight p b) := by
    refine Finset.measurable_fun_sum _ fun i _ ↦ ?_
    have hi := measurable_poissonSampleMark i
    exact Measurable.ite (measurableSet_lt hi.sqrt.inv measurable_const) hi measurable_const
  exact ENNReal.measurable_ofReal.comp
    (hm.div (Finset.measurable_fun_sum _ fun i _ ↦ measurable_poissonSampleMark i))

def poissonMarkLoss (core : Finset (Site W l)) (a b : ℝ) (p : OpenSpectralSample W l) : ℝ≥0∞ :=
  ENNReal.ofReal a*(openSpectralAggregateRowMark p)⁻¹+
    ENNReal.ofReal (2/a)*ENNReal.ofReal (∑ i ∈ coreᶜ,poissonSampleMark p i)+
    ENNReal.ofReal 2*poissonDerivativeShare p b

theorem measurable_poissonMarkLoss (core : Finset (Site W l)) (a b : ℝ) :
    Measurable (poissonMarkLoss core a b) :=
  ((measurable_const.mul measurable_openSpectralAggregateRowMark.inv).add
    (measurable_const.mul (ENNReal.measurable_ofReal.comp (Finset.measurable_fun_sum _ fun i _ ↦
      measurable_poissonSampleMark i)))).add (measurable_const.mul (measurable_poissonDerivativeShare b))

theorem poisson_mark_mass_le (core : Finset (Site W l)) (p : OpenSpectralSample W l) (b : ℝ) :
    (∑ i,poissonSampleMark p i)≤(∑ i ∈ coreᶜ,poissonSampleMark p i)+poissonDerivativeWeight p b+
      ∑ i ∈ core.filter (fun i ↦ b*W≤(Real.sqrt (poissonSampleMark p i))⁻¹),poissonSampleMark p i := by
  classical
  let f := poissonSampleMark p
  have hdecomp : (∑ i,f i)=(∑ i ∈ coreᶜ,f i)+∑ i ∈ core,f i := (Finset.sum_compl_add_sum core f).symm
  rw [show (∑ i,poissonSampleMark p i)=(∑ i ∈ coreᶜ,f i)+∑ i ∈ core,f i from hdecomp,add_assoc]
  apply add_le_add (le_refl _)
  unfold poissonDerivativeWeight
  let g (i : Site W l) := if (Real.sqrt (f i))⁻¹<b*W then f i else 0
  have hg : ∑ i ∈ core,g i≤∑ i,g i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦
      ite_nonneg (poissonOpenMark_nonneg _ _ _) le_rfl
  apply le_trans _ (add_le_add hg (le_refl _))
  rw [Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : (Real.sqrt (poissonSampleMark p i))⁻¹<b*W
  · simp [g,f,h,not_le.mpr h]
  · simp [g,f,h,le_of_not_gt h]

theorem poissonMarkLoss_lt_one_good (core : Finset (Site W l)) (p : OpenSpectralSample W l)
    {a b : ℝ} (ha : 0<a)
    (hSep : p.1.charpoly.Separable)
    (hMin : ∀ i∈core,(principalMinor (shiftedBandMatrix p.1 (orderedEigenvalues p.1 p.2)) i).det≠0)
    (hΓ : openSpectralAggregateRowMark p≠0)
    (hLoss : poissonMarkLoss core a b p<1) :
    PoissonGoodRoot p.1 core (orderedEigenvalues p.1 p.2) (min a b) := by
  let Γ := ∑ i,poissonSampleMark p i
  let U := ∑ i ∈ coreᶜ,poissonSampleMark p i
  let D := poissonDerivativeWeight p b
  have hΓ₀ : 0<Γ := ENNReal.ofReal_pos.mp (by rw [poissonSampleMark_sum]; exact pos_iff_ne_zero.mpr hΓ)
  have hU : 0≤U := Finset.sum_nonneg fun i _ ↦ poissonOpenMark_nonneg _ _ i
  have hD : 0≤D := Finset.sum_nonneg fun i _ ↦ ite_nonneg (poissonOpenMark_nonneg _ _ i) le_rfl
  have hh : a/Γ+2/a*U+2*(D/Γ)<1 := by
    apply (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp
    rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_div_of_pos hΓ₀,ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_one,div_eq_mul_inv]
    unfold poissonMarkLoss at hLoss
    rw [← poissonSampleMark_sum] at hLoss
    exact hLoss
  have haΓ : a≤Γ := by
    have h : a/Γ≤1 := by linarith [show 0≤2/a*U by positivity,show 0≤2*(D/Γ) by positivity]
    exact (div_le_one hΓ₀).mp h
  let good := core.filter (fun i ↦ b*W≤(Real.sqrt (poissonSampleMark p i))⁻¹)
  refine ⟨hSep,hMin,(min_le_left a b).trans haΓ,good,Finset.filter_subset _ _,?_,?_⟩
  · have hu : 2/Γ*U≤2/a*U :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) ha haΓ) hU
    have hsmall : 2*(U+D)/Γ≤1 := by
      rw [show 2*(U+D)/Γ=2/Γ*U+2*(D/Γ) by ring]
      linarith [show 0≤a/Γ by positivity]
    have hMass : Γ≤U+D+∑ i ∈ good,poissonSampleMark p i := poisson_mark_mass_le core p b
    change Γ/2≤∑ i ∈ good,poissonSampleMark p i
    linarith [(div_le_one hΓ₀).mp hsmall]
  · exact fun i hi ↦ (mul_le_mul_of_nonneg_right (min_le_right a b) (Nat.cast_nonneg W)).trans
      (Finset.mem_filter.mp hi).2

end NHBandPoisson
