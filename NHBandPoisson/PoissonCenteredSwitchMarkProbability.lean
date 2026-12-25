module

public import NHBandPoisson.PoissonCenteredSwitchIntensityFactorization

/-! The mark of a switch sampled by intensity is a probability law
on two ordered displacements of equal, positive length. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

set_option synthInstance.maxSize 1024

def admissibleCenteredSwitchDisplacements : Set (ℂ × ℂ) :=
  {m | 0 < ‖m.1‖ ∧ ‖m.1‖ = ‖m.2‖ ∧ m.1.re < m.2.re}

theorem measurableSet_admissibleCenteredSwitchDisplacements : MeasurableSet admissibleCenteredSwitchDisplacements := by
  have h₀ : Measurable (fun m : ℂ × ℂ ↦ ‖m.1‖) := measurable_fst.norm
  have h₁ : Measurable (fun m : ℂ × ℂ ↦ ‖m.2‖) := measurable_snd.norm
  exact (measurableSet_lt measurable_const h₀).inter ((measurableSet_eq_fun h₀ h₁).inter
    (measurableSet_lt (Complex.continuous_re.measurable.comp measurable_fst)
      (Complex.continuous_re.measurable.comp measurable_snd)))

theorem centeredLineSwitchMarks_snd_mem {I : Type*} {x : I → ℂ} {p : SegmentSwitchMark}
    (hp : p ∈ centeredLineSwitchMarks x) : p.2 ∈ admissibleCenteredSwitchDisplacements := by
  obtain ⟨i,j,hRe,_,hEq,hMark⟩ := hp
  rw [hMark]
  have hN : ‖x i-(p.1:ℂ)‖ = ‖x j-(p.1:ℂ)‖ := by simpa only [dist_eq_norm] using hEq
  have hR : (x i-(p.1:ℂ)).re < (x j-(p.1:ℂ)).re := by
    simpa only [Complex.sub_re,sub_lt_sub_iff_right] using hRe
  refine ⟨lt_of_le_of_ne (norm_nonneg _) (fun he ↦ ?_),hN,hR⟩
  have hi : x i-(p.1:ℂ) = 0 := norm_eq_zero.mp he.symm
  have hj := norm_eq_zero.mp (hN.symm.trans he.symm)
  rw [hi,hj] at hR
  exact hR.false

namespace PlanarPoissonSample

def poissonCenteredSwitchMarkLaw : Measure (ℂ × ℂ) :=
  ENNReal.ofReal (Real.pi/4) • poissonCenteredSwitchMarkIntensity

theorem poissonCenteredSwitchMarkLaw_univ : poissonCenteredSwitchMarkLaw univ = 1 := by
  rw [poissonCenteredSwitchMarkLaw,Measure.smul_apply,smul_eq_mul,poissonCenteredSwitchMarkIntensity_univ,
    ← ENNReal.ofReal_mul (by positivity)]
  have h : (Real.pi/4)*(4/Real.pi) = 1 := by field_simp [Real.pi_ne_zero]
  rw [h,ENNReal.ofReal_one]

instance : IsProbabilityMeasure poissonCenteredSwitchMarkLaw := ⟨poissonCenteredSwitchMarkLaw_univ⟩

theorem poissonCenteredSwitchMarkIntensity_compl_admissible :
    poissonCenteredSwitchMarkIntensity admissibleCenteredSwitchDisplacementsᶜ = 0 := by
  let B := Ioo (0:ℝ) 1 ×ˢ admissibleCenteredSwitchDisplacementsᶜ
  have hB : MeasurableSet B := measurableSet_Ioo.prod measurableSet_admissibleCenteredSwitchDisplacements.compl
  rw [poissonCenteredSwitchMarkIntensity_apply measurableSet_admissibleCenteredSwitchDisplacements.compl,
    expectedPoissonCenteredLineSwitchMeasure_apply hB]
  have hZero (p : State) : poissonCenteredLineSwitchMeasure p B = 0 := by
    rw [poissonCenteredLineSwitchMeasure,centeredLineSwitchCountingMeasure,Measure.restrict_apply hB,Measure.count_eq_zero_iff]
    apply eq_empty_of_forall_notMem
    intro q hq
    exact hq.1.2 (centeredLineSwitchMarks_snd_mem hq.2)
  simp_rw [hZero,lintegral_zero]

theorem ae_poissonCenteredSwitchMarkLaw_admissible :
    ∀ᵐ m ∂poissonCenteredSwitchMarkLaw, m ∈ admissibleCenteredSwitchDisplacements := by
  rw [ae_iff]
  change poissonCenteredSwitchMarkLaw admissibleCenteredSwitchDisplacementsᶜ = 0
  rw [poissonCenteredSwitchMarkLaw,Measure.smul_apply,smul_eq_mul,
    poissonCenteredSwitchMarkIntensity_compl_admissible,mul_zero]

end PlanarPoissonSample

end NHBandPoisson
