module

public import NHBandPoisson.ExpandedPartitionLaplaceProduct
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Approximation of a nonnegative Borel test at the level of its
Laplace factors. The supports are bounded. The values of the original
test need not be bounded or integrable. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson
namespace ExpandedBorelLaplace

variable {f g : ℂ → ℝ}

theorem integrable_bounded (hf : Measurable f) (hc : HasCompactSupport f)
    (h₀ : ∀ x, 0 ≤ f x) {M : ℝ} (hM : ∀ x, f x ≤ M) :
    Integrable f := by
  have hK : IsCompact (tsupport f) := hc
  have hI : Integrable ((tsupport f).indicator (fun _ ↦ M)) (volume : Measure ℂ) :=
    (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)
  apply hI.mono' hf.aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Real.norm_of_nonneg (h₀ x)]
  by_cases hx : x ∈ tsupport f
  · rw [Set.indicator_of_mem hx]
    exact hM x
  · rw [Set.indicator_of_notMem hx,image_eq_zero_of_notMem_tsupport hx]

def discrepancy (f g : ℂ → ℝ) (x : ℂ) := |Real.exp (-f x) - Real.exp (-g x)|

theorem discrepancy_le_one (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) (x : ℂ) :
    discrepancy f g x ≤ 1 := by
  rw [discrepancy,abs_le]
  have hf := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf₀ x))
  have hg := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hg₀ x))
  constructor <;> linarith [Real.exp_nonneg (-f x),Real.exp_nonneg (-g x)]

theorem discrepancy_measurable (hf : Measurable f) (hg : Measurable g) :
    Measurable (discrepancy f g) := by
  unfold discrepancy
  simpa only [Real.norm_eq_abs,Pi.sub_apply,Pi.neg_apply] using (hf.neg.exp.sub hg.neg.exp).norm

theorem discrepancy_compact (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport (discrepancy f g) := by
  have hK : IsCompact (tsupport f ∪ tsupport g) := IsCompact.union hf hg
  apply hK.of_isClosed_subset isClosed_closure
  refine closure_minimal ?_ hK.isClosed
  intro x hx
  by_contra h
  simp only [mem_union,not_or] at h
  exact (Function.mem_support.mp hx) (by
    simp only [discrepancy,image_eq_zero_of_notMem_tsupport h.1,
      image_eq_zero_of_notMem_tsupport h.2,sub_self,abs_zero])

theorem discrepancy_integrable (hf : Measurable f) (hg : Measurable g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) : Integrable (discrepancy f g) :=
  integrable_bounded (discrepancy_measurable hf hg) (discrepancy_compact hfc hgc)
    (fun _ ↦ abs_nonneg _) (discrepancy_le_one hf₀ hg₀)

/-- Truncation controls the error on the original compact support by
the exponential of the negative cutoff. A continuous L¹ approximation
of the truncated function supplies the remaining error. -/
theorem exists_approximation (hf : Measurable f) (hfc : HasCompactSupport f)
    (hf₀ : ∀ x, 0 ≤ f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → ℝ, Continuous g ∧ HasCompactSupport g ∧ (∀ x, 0 ≤ g x) ∧
      (∫ x, discrepancy f g x) ≤ ε := by
  let K := tsupport f
  have hK : IsCompact K := hfc
  have hT : Tendsto (fun m : ℝ ↦ Real.exp (-m) * volume.real K) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (volume.real K)
  obtain ⟨M,hM,hM'⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (hT.eventually (gt_mem_nhds (half_pos hε)))).exists
  let u (x : ℂ) := min (f x) M
  have hu₀ x : 0 ≤ u x := le_min (hf₀ x) hM
  have huc : HasCompactSupport u := by
    apply hK.of_isClosed_subset isClosed_closure
    apply closure_mono
    intro x hx
    exact Function.mem_support.mpr fun h ↦ Function.mem_support.mp hx (by simp [u,h,hM])
  have hu : Integrable u := integrable_bounded (hf.min measurable_const) huc hu₀
    (fun _ ↦ min_le_right _ _)
  obtain ⟨v,hvc,hv,hv',hvi⟩ := hu.exists_hasCompactSupport_integral_sub_le (half_pos hε)
  let g (x : ℂ) := |v x|
  have hgc : HasCompactSupport g := hvc.abs
  have hg₀ x : 0 ≤ g x := abs_nonneg _
  have hI : Integrable (K.indicator (1:ℂ → ℝ)) (volume : Measure ℂ) :=
    (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)
  have hI' : Integrable (fun x ↦ ‖u x-v x‖) := (hu.sub hvi).norm
  refine ⟨g,hv'.abs,hgc,hg₀,?_⟩
  calc
    _ ≤ ∫ x, Real.exp (-M) * K.indicator (1:ℂ → ℝ) x + ‖u x - v x‖ := by
      apply integral_mono (discrepancy_integrable hf hv'.abs.measurable hfc hgc hf₀ hg₀)
        ((hI.const_mul _).add hI')
      intro x
      refine (abs_sub_le _ (Real.exp (-u x)) _).trans (add_le_add ?_ ?_)
      · dsimp only
        by_cases hx : x ∈ K
        · rw [Set.indicator_of_mem hx,Pi.one_apply,mul_one]
          rcases le_total (f x) M with hx' | hx'
          · simpa [u,min_eq_left hx'] using Real.exp_nonneg (-M)
          · rw [show u x = M from min_eq_right hx',abs_sub_comm,
              abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hx')))]
            exact sub_le_self _ (Real.exp_nonneg _)
        · have he : f x = 0 := image_eq_zero_of_notMem_tsupport hx
          simp [u,he,min_eq_left hM,Set.indicator_of_notMem hx]
      · refine (abs_exp_neg_sub_exp_neg_le (hu₀ x) (hg₀ x)).trans ?_
        simpa only [Real.norm_eq_abs,abs_of_nonneg (hu₀ x),g] using
          abs_abs_sub_abs_le_abs_sub (u x) (v x)
    _ ≤ ε := by
      rw [integral_add (hI.const_mul _) hI',integral_const_mul,
        integral_indicator_one hK.measurableSet]
      exact (add_le_add hM'.le hv).trans_eq (add_halves ε)

end ExpandedBorelLaplace
end NHBandPoisson
