module

public import NHBandPoisson.IntegrableFromTailBound
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! An inverse-fourth tail majorant lets convergence of nonnegative
tail probabilities imply convergence of the first two moments. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem tendsto_integral_of_tendsto_nonnegative_tails
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure Ω') [IsFiniteMeasure ν]
    {Y : ℕ → Ω → ℝ} {X : Ω' → ℝ} (hY : ∀ n, AEMeasurable (Y n) μ) (hX : AEMeasurable X ν)
    (hY₀ : ∀ n, 0 ≤ᵐ[μ] Y n) (hX₀ : 0 ≤ᵐ[ν] X)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0))
    (hBound : ∀ n t, 0 < t → μ.real {ω | t < Y n ω} ≤ g t)
    (hTail : ∀ t > 0, Tendsto (fun n ↦ μ.real {ω | t < Y n ω}) atTop
      (𝓝 (ν.real {ω | t < X ω}))) :
    Tendsto (fun n ↦ ∫ ω, Y n ω ∂μ) atTop (𝓝 (∫ ω, X ω ∂ν)) := by
  have hI n := integrable_of_nonnegative_tail_le μ (hY n) (hY₀ n) hg (hBound n)
  have hJ := integrable_of_nonnegative_tail_le ν hX hX₀ hg (fun t ht ↦
    le_of_tendsto (hTail t ht) (Eventually.of_forall fun n ↦ hBound n t ht))
  simp_rw [(hI _).integral_eq_integral_meas_lt (hY₀ _),hJ.integral_eq_integral_meas_lt hX₀]
  apply tendsto_integral_of_dominated_convergence g ?_ hg ?_ ?_
  · intro n
    have hM : Antitone (fun t : ℝ ↦ μ {ω | t < Y n ω}) :=
      fun _ _ h ↦ measure_mono (fun _ ht ↦ h.trans_lt ht)
    exact hM.measurable.ennreal_toReal.aestronglyMeasurable
  · intro n
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with t ht
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact hBound n t ht
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with t ht
    exact hTail t ht

def inverseSquareTailMajorant (K t : ℝ) : ℝ :=
  if t ≤ 1 then 1 else K/t^2

theorem integrableOn_inverseSquareTailMajorant (K : ℝ) :
    IntegrableOn (inverseSquareTailMajorant K) (Ioi 0) := by
  have h₁ : IntegrableOn (inverseSquareTailMajorant K) (Ioc 0 1) := by
    apply (integrableOn_const (C:=(1:ℝ)) (μ:=volume) (s:=Ioc (0:ℝ) 1) (by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).congr_fun _ measurableSet_Ioc
    intro t ht
    simp [inverseSquareTailMajorant,ht.2]
  have h₂ : IntegrableOn (inverseSquareTailMajorant K) (Ioi 1) := by
    have h : IntegrableOn (fun t : ℝ ↦ K*t^(-2:ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (a:=(-2:ℝ)) (by norm_num) (by norm_num : (0:ℝ) < 1)).const_mul K
    apply h.congr_fun _ measurableSet_Ioi
    intro t ht
    have ht' : 1 < t := ht
    have ht₀ : 0 ≤ t := by linarith
    change K*t^(-2:ℝ) = inverseSquareTailMajorant K t
    rw [inverseSquareTailMajorant,ite_eq_right ht'.not_ge,show (-2:ℝ) = -((2:ℕ):ℝ) by norm_num,
      Real.rpow_neg ht₀,Real.rpow_natCast,div_eq_mul_inv]
  have he : Ioc (0:ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext t
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (ht | ht)
      · exact ht.1
      · linarith
    · intro ht
      rcases le_or_gt t 1 with h | h
      · exact Or.inl ⟨ht,h⟩
      · exact Or.inr h
  rw [← he]
  exact h₁.union h₂

theorem measureReal_sq_gt_eq_of_nonnegative {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → ℝ} (hY : 0 ≤ᵐ[μ] Y) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t < (Y ω)^2} = μ.real {ω | Real.sqrt t < Y ω} := by
  apply measureReal_congr
  filter_upwards [hY] with ω hω
  apply propext
  rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) hω,Real.sq_sqrt ht]

theorem tendsto_integral_and_sq_of_tendsto_nonnegative_tails_of_invFourth
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ω') [IsProbabilityMeasure ν]
    {Y : ℕ → Ω → ℝ} {X : Ω' → ℝ} (hY : ∀ n, AEMeasurable (Y n) μ) (hX : AEMeasurable X ν)
    (hY₀ : ∀ n, 0 ≤ᵐ[μ] Y n) (hX₀ : 0 ≤ᵐ[ν] X) {K : ℝ} (hK : 0 ≤ K)
    (hBound : ∀ n t, 0 < t → μ.real {ω | t < Y n ω} ≤ K/t^4)
    (hTail : ∀ t > 0, Tendsto (fun n ↦ μ.real {ω | t < Y n ω}) atTop
      (𝓝 (ν.real {ω | t < X ω}))) :
    Tendsto (fun n ↦ ∫ ω, Y n ω ∂μ) atTop (𝓝 (∫ ω, X ω ∂ν)) ∧
      Tendsto (fun n ↦ ∫ ω, (Y n ω)^2 ∂μ) atTop (𝓝 (∫ ω, (X ω)^2 ∂ν)) := by
  have hG := integrableOn_inverseSquareTailMajorant K
  have hB (n : ℕ) (t : ℝ) (ht : 0 < t) : μ.real {ω | t < Y n ω} ≤ inverseSquareTailMajorant K t := by
    unfold inverseSquareTailMajorant
    split_ifs with h
    · exact measureReal_le_one
    · refine (hBound n t ht).trans (div_le_div_of_nonneg_left hK (by positivity) ?_)
      exact pow_le_pow_right₀ (le_of_lt (lt_of_not_ge h)) (by decide)
  have hSq (n : ℕ) (t : ℝ) (ht : 0 < t) : μ.real {ω | t < (Y n ω)^2} ≤ inverseSquareTailMajorant K t := by
    unfold inverseSquareTailMajorant
    split_ifs with h
    · exact measureReal_le_one
    · rw [measureReal_sq_gt_eq_of_nonnegative (hY₀ n) ht.le]
      have hh := hBound n (Real.sqrt t) (Real.sqrt_pos.mpr ht)
      rwa [show (Real.sqrt t)^4 = t^2 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt ht.le]] at hh
  refine ⟨tendsto_integral_of_tendsto_nonnegative_tails μ ν hY hX hY₀ hX₀ hG hB hTail,?_⟩
  apply tendsto_integral_of_tendsto_nonnegative_tails μ ν
    (fun n ↦ (hY n).pow_const 2) (hX.pow_const 2)
    (fun n ↦ ae_of_all _ fun ω ↦ sq_nonneg (Y n ω)) (ae_of_all _ fun ω ↦ sq_nonneg (X ω)) hG hSq
  intro t ht
  simp_rw [measureReal_sq_gt_eq_of_nonnegative (hY₀ _) ht.le,measureReal_sq_gt_eq_of_nonnegative hX₀ ht.le]
  exact hTail (Real.sqrt t) (Real.sqrt_pos.mpr ht)

end NHBandPoisson
