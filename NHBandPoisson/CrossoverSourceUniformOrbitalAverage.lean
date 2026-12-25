module

public import NHBandPoisson.CrossoverSourceAngularPathLimit

/-! The complex left Riemann averages converge uniformly for scalar
readouts on compact sets of continuous crossover paths. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

local notation "P" => C(unitInterval, ℂ)

def crossoverSourceGridAverage (l : ℕ) (f : P) : ℂ :=
  (∑ i : Fin (l + 1), f (crossoverGridEndpoint l i.castSucc)) / (l + 1 : ℂ)

def crossoverSourcePathIntegral (f : P) : ℂ :=
  ∫ s : ℝ in (0 : ℝ)..1, f (projIcc 0 1 zero_le_one s)

private theorem norm_crossoverSourceGridAverage_sub_le (l : ℕ) (f g : P) :
    ‖crossoverSourceGridAverage l f - crossoverSourceGridAverage l g‖ ≤ ‖f - g‖ := by
  have hSum : ‖∑ i : Fin (l + 1), (f - g) (crossoverGridEndpoint l i.castSucc)‖ ≤
      (l + 1 : ℝ) * ‖f-g‖ := by
    refine (norm_sum_le _ _).trans ?_
    exact (Finset.sum_le_sum fun i _ ↦ ContinuousMap.norm_coe_le_norm (f-g) _).trans_eq
      (by simp [nsmul_eq_mul, Nat.cast_add])
  unfold crossoverSourceGridAverage
  rw [← sub_div, norm_div, show (l + 1 : ℂ) = ((l + 1 : ℕ) : ℂ) by simp, Complex.norm_natCast,
    ← Finset.sum_sub_distrib]
  change ‖∑ i : Fin (l + 1), (f - g) (crossoverGridEndpoint l i.castSucc)‖ / ((l + 1 : ℕ) : ℝ) ≤ _
  exact (div_le_iff₀ (by positivity)).mpr (by simpa only [Nat.cast_add, Nat.cast_one, mul_comm] using hSum)

private theorem norm_crossoverSourcePathIntegral_sub_le (f g : P) :
    ‖crossoverSourcePathIntegral f - crossoverSourcePathIntegral g‖ ≤ ‖f - g‖ := by
  let p := projIcc (0 : ℝ) 1 zero_le_one
  have hf : IntervalIntegrable (fun s ↦ f (p s)) volume 0 1 :=
    (f.continuous.comp continuous_projIcc).intervalIntegrable _ _
  have hg : IntervalIntegrable (fun s ↦ g (p s)) volume 0 1 :=
    (g.continuous.comp continuous_projIcc).intervalIntegrable _ _
  change ‖(∫ s in (0 : ℝ)..1, f (p s)) - ∫ s in (0 : ℝ)..1, g (p s)‖ ≤ ‖f - g‖
  rw [← intervalIntegral.integral_sub hf hg]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s : ℝ ↦ (f - g) (p s)) (a := 0) (b := 1)
    (fun s _ ↦ ContinuousMap.norm_coe_le_norm (f - g) (p s))
  simpa using h

theorem eventually_norm_crossoverSourceGridAverage_sub_le_on_compact
    (K : Set P) (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ f ∈ K, ‖crossoverSourceGridAverage l f - crossoverSourcePathIntegral f‖ ≤ ε := by
  obtain ⟨R, hR, hCover⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded (ε/3) (by positivity)
  have hExact (g : P) : Tendsto (fun l ↦ crossoverSourceGridAverage l g) atTop (𝓝 (crossoverSourcePathIntegral g)) :=
    tendsto_crossoverGrid_complex_leftAverage_integral g
  have hNear : ∀ᶠ l in atTop, ∀ g ∈ R, ‖crossoverSourceGridAverage l g - crossoverSourcePathIntegral g‖ < ε / 3 :=
    hR.eventually_all.mpr fun g _ ↦ by
      simpa only [Metric.mem_ball, dist_eq_norm] using (hExact g).eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε/3))
  filter_upwards [hNear] with l hl f hf
  obtain ⟨g, hg⟩ := mem_iUnion.mp (hCover hf)
  obtain ⟨hgR, hgDist⟩ := mem_iUnion.mp hg
  have hfg : ‖f-g‖ < ε/3 := by simpa only [Metric.mem_ball, dist_eq_norm] using hgDist
  have hgf : ‖g-f‖ < ε/3 := by simpa only [norm_sub_rev] using hfg
  have hA := (norm_crossoverSourceGridAverage_sub_le l f g).trans_lt hfg
  have hB := hl g hgR
  have hC := (norm_crossoverSourcePathIntegral_sub_le g f).trans_lt hgf
  have hLin : crossoverSourceGridAverage l f - crossoverSourcePathIntegral f =
      (crossoverSourceGridAverage l f - crossoverSourceGridAverage l g) +
      (crossoverSourceGridAverage l g - crossoverSourcePathIntegral g) +
      (crossoverSourcePathIntegral g - crossoverSourcePathIntegral f) := by abel
  rw [hLin]
  refine (norm_add_le _ _).trans (((add_le_add (norm_add_le _ _) le_rfl).trans ?_))
  linarith only [hA, hB, hC]

end NHBandPoisson
