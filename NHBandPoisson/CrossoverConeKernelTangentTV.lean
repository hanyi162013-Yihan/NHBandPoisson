module

public import NHBandPoisson.MeasureKernelTotalVariation
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Conditional kernels can be frozen at a limiting deterministic
parameter when they vary continuously in total variation there. -/

public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology

namespace NHBandPoisson

theorem tvDist_compProd_le_of_bound_on {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (K L : Kernel X Y) [IsMarkovKernel K] [IsMarkovKernel L]
    {ε : ℝ} (hε : 0 ≤ ε) {U : Set X} (hU : MeasurableSet U)
    (h : ∀ x ∈ U, tvDist (K x) (L x) ≤ ε) :
    tvDist (μ ⊗ₘ K) (μ ⊗ₘ L) ≤ ε + 2*μ.real Uᶜ := by
  refine (tvDist_le_two_mul_of_forall_probReal_sub_le (μ ⊗ₘ K) (μ ⊗ₘ L)
    (ε := ε/2 + μ.real Uᶜ) ?_).trans_eq (by ring)
  intro S hS
  let A (x : X) := Prod.mk x ⁻¹' S
  let f (x : X) := (K x).real (A x)
  let g (x : X) := (L x).real (A x)
  have hInt (J : Kernel X Y) [IsMarkovKernel J] : Integrable (fun x ↦ (J x).real (A x)) μ := by
    have hJ : Measurable (fun x ↦ (J x).real (A x)) := ENNReal.measurable_toReal.comp
      (Kernel.measurable_kernel_prodMk_left hS)
    refine integrable_of_measurable_abs_le (M := (1:ℝ)) hJ (fun x ↦ ?_)
    rw [abs_of_nonneg measureReal_nonneg,← probReal_univ (μ := J x)]
    exact measureReal_mono (subset_univ _)
  let b := Uᶜ.indicator (fun _ : X ↦ (1:ℝ))
  have hb : Integrable b μ := (integrable_const (1:ℝ)).indicator hU.compl
  rw [measureReal_compProd_eq_integral μ K hS,measureReal_compProd_eq_integral μ L hS]
  change |(∫ x, f x ∂μ)-(∫ x, g x ∂μ)| ≤ ε/2 + μ.real Uᶜ
  rw [← integral_sub (hInt K) (hInt L),← Real.norm_eq_abs]
  have hPt (x : X) : ‖f x-g x‖ ≤ ε/2 + b x := by
    rw [Real.norm_eq_abs]
    have hA : MeasurableSet (A x) := hS.preimage (measurable_const.prodMk measurable_id)
    apply (abs_probReal_sub_le_half_tvDist (K x) (L x) hA).trans
    by_cases hx : x ∈ U
    · have hx' : x ∉ Uᶜ := by simpa using hx
      have h₁ := h x hx
      simp only [b,indicator_of_notMem hx',add_zero]
      linarith
    · have hx' : x ∈ Uᶜ := hx
      have h₁ := tvDist_le_add (μ := K x) (ν := L x)
      rw [probReal_univ,probReal_univ] at h₁
      simp only [b,indicator_of_mem hx']
      linarith
  calc
    _ ≤ ∫ x, ‖f x-g x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ε/2 + b x ∂μ := integral_mono ((hInt K).sub (hInt L)).norm
      ((integrable_const _).add hb) hPt
    _ = _ := by
      rw [integral_add (integrable_const _) hb,integral_const]
      simp only [probReal_univ,one_smul]
      congr 1
      unfold b
      rw [integral_indicator hU.compl,integral_const,smul_eq_mul,mul_one,measureReal_def,measureReal_def,Measure.restrict_apply_univ]

theorem tendsto_tvDist_compProd_comap_const_of_tendsto_dirac {X Y Z J : Type*}
    [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z] [HasOuterApproxClosed Z]
    [MeasurableSpace X] [MeasurableSpace Y] {l : Filter J} {x₀ : Z} {P : J → ProbabilityMeasure X}
    (g : X → Z) (hg : Measurable g)
    (hP : Tendsto (fun j ↦ (P j).map g) l (𝓝 (diracProba x₀))) (K : Kernel Z Y) [IsMarkovKernel K]
    (hK : Tendsto (fun x ↦ tvDist (K x) (K x₀)) (𝓝 x₀) (𝓝 0)) :
    Tendsto (fun j ↦ tvDist ((P j : Measure X) ⊗ₘ (K.comap g hg))
      ((P j : Measure X) ⊗ₘ (Kernel.const X (K x₀)))) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨U,hUS,hU,hx₀⟩ := mem_nhds_iff.mp (hK.eventually (gt_mem_nhds (by positivity : 0 < ε/2)))
  have hNull : (diracProba x₀ : Measure Z) Uᶜ = 0 := by
    change Measure.dirac x₀ Uᶜ = 0
    rw [Measure.dirac_apply' _ hU.measurableSet.compl]
    simp [hx₀]
  have hBd : (diracProba x₀ : Measure Z) (frontier Uᶜ) = 0 :=
    measure_mono_null ((hU.isClosed_compl).frontier_subset) hNull
  have hMass := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hP hBd
  rw [hNull] at hMass
  have hReal : Tendsto (fun j ↦ (P j : Measure X).real (g ⁻¹' U)ᶜ) l (𝓝 0) := by
    simpa only [measureReal_def,ENNReal.toReal_zero,Function.comp_def,ProbabilityMeasure.toMeasure_map,
      Measure.map_apply hg hU.measurableSet.compl,preimage_compl] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hMass
  filter_upwards [hReal.eventually (gt_mem_nhds (by positivity : 0 < ε/4))] with j hj
  have hLe := tvDist_compProd_le_of_bound_on (P j : Measure X) (K.comap g hg) (Kernel.const X (K x₀))
    (le_of_lt (half_pos hε)) (hg hU.measurableSet)
    (fun x hx ↦ le_of_lt (show tvDist (K (g x)) (K x₀) < ε/2 from hUS hx))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg tvDist_nonneg]
  linarith only [hLe,hj]

end NHBandPoisson
