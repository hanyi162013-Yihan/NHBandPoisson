module

public import NHBandPoisson.AlmostSureEventDiagonal
public import Mathlib.Topology.Metrizable.Uniformity

/-! A deterministic diagonal preserves almost-sure convergence
when each fixed readout converges to a successively improving target. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal

namespace NHBandPoisson

theorem exists_ae_tendsto_diagonal_observations {Ω Y : Type*} [MeasurableSpace Ω]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [PseudoMetrizableSpace Y] [SecondCountableTopology Y]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : ℕ → ℕ → Ω → Y} {Z : ℕ → Ω → Y} {F : Ω → Y}
    (hX : ∀ k n, Measurable (X k n)) (hZ : ∀ k, Measurable (Z k))
    (hNear : ∀ k, ∀ᵐ p ∂μ, Tendsto (fun n ↦ X k n p) atTop (𝓝 (Z k p)))
    (hF : ∀ᵐ p ∂μ, Tendsto (fun k ↦ Z k p) atTop (𝓝 (F p)))
    {Q : ℕ → ℕ → Prop} (hQ : ∀ k, ∀ᶠ n in atTop, Q k n) :
    ∃ d : ℕ → ℕ, Tendsto d atTop atTop ∧ (∀ᶠ n in atTop, Q (d n) n) ∧
      ∀ᵐ p ∂μ, Tendsto (fun n ↦ X (d n) n p) atTop (𝓝 (F p)) := by
  letI : PseudoMetricSpace Y := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Y
  let η (k : ℕ) : ℝ := 1/((k:ℝ)+1)
  have hη (k : ℕ) : 0 < η k := by dsimp [η]; positivity
  let E (k n : ℕ) := {p | η k ≤ dist (X k n p) (Z k p)}
  have hE (k n : ℕ) : MeasurableSet (E k n) :=
    measurableSet_le measurable_const ((hX k n).dist (hZ k))
  have hClose (k : ℕ) : ∀ᵐ p ∂μ, ∀ᶠ n in atTop, p ∉ E k n := by
    filter_upwards [hNear k] with p hp
    exact (Metric.tendsto_nhds.mp hp (η k) (hη k)).mono fun _ hn ↦ hn.not_ge
  obtain ⟨d,hd,hQd,hGood⟩ := exists_ae_eventually_event_diagonal_of_ae_eventually μ E hE hClose hQ
  refine ⟨d,hd,hQd,?_⟩
  have hηZero : Tendsto η atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 1)
    refine h.congr fun k ↦ ?_
    change 1/((k+1:ℕ):ℝ) = 1/((k:ℝ)+1)
    rw [Nat.cast_add,Nat.cast_one]
  filter_upwards [hGood,hF] with p hp hZp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/2 := by positivity
  filter_upwards [hp,(hηZero.comp hd).eventually (gt_mem_nhds he),
    Metric.tendsto_nhds.mp (hZp.comp hd) (ε/2) he] with n hn hSmall hNear
  change η (d n) < ε/2 at hSmall
  change dist (Z (d n) p) (F p) < ε/2 at hNear
  have hD : dist (X (d n) n p) (Z (d n) p) < η (d n) := lt_of_not_ge hn
  exact (dist_triangle _ _ _).trans_lt (by linarith)

theorem exists_ae_tendsto_growing_observations {Ω Y : Type*} [MeasurableSpace Ω]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [PseudoMetrizableSpace Y] [SecondCountableTopology Y]
    (μ : Measure Ω) [IsFiniteMeasure μ] (s : ℕ → ℝ) (hS : Tendsto s atTop atTop) (hS₀ : ∀ n, 0 ≤ s n)
    {X : ℝ → ℕ → Ω → Y} {Z : ℝ → Ω → Y} {F : Ω → Y}
    (hX : ∀ r n, Measurable (X r n)) (hZ : ∀ r, Measurable (Z r))
    (hNear : ∀ r > 0, ∀ᵐ p ∂μ, Tendsto (fun n ↦ X r n p) atTop (𝓝 (Z r p)))
    (hF : ∀ᵐ p ∂μ, Tendsto (fun r ↦ Z r p) atTop (𝓝 (F p))) :
    ∃ r : ℕ → ℕ, (∀ n, 0 < r n) ∧ Tendsto r atTop atTop ∧
      Tendsto (fun n ↦ (r n:ℝ)/s n) atTop (𝓝 0) ∧
      ∀ᵐ p ∂μ, Tendsto (fun n ↦ X (r n:ℝ) n p) atTop (𝓝 (F p)) := by
  let t (k : ℕ) := ((k+1:ℕ):ℝ)
  have ht : Tendsto t atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hPos k : 0 < t k := by dsimp [t]; positivity
  let Q (k n : ℕ) := t k/s n < 1/t k
  have hQ (k : ℕ) : ∀ᶠ n in atTop, Q k n := by
    have h := (tendsto_inv_atTop_zero.comp hS).const_mul (t k)
    rw [mul_zero] at h
    refine (h.eventually (gt_mem_nhds (div_pos zero_lt_one (hPos k)))).mono fun n hn ↦ ?_
    change t k*(s n)⁻¹ < 1/t k at hn
    change t k/s n < 1/t k
    rwa [div_eq_mul_inv]
  obtain ⟨d,hd,hSlow,hLimit⟩ := exists_ae_tendsto_diagonal_observations μ
    (fun k n ↦ hX (t k) n) (fun k ↦ hZ (t k)) (fun k ↦ hNear (t k) (hPos k))
    (hF.mono fun _ hp ↦ hp.comp ht) hQ
  let r (n : ℕ) := d n+1
  have hR : Tendsto r atTop atTop := (tendsto_add_atTop_nat 1).comp hd
  have hRReal : Tendsto (fun n ↦ (r n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hR
  have hPhys : Tendsto (fun n ↦ (r n:ℝ)/s n) atTop (𝓝 0) := by
    have hUpper : Tendsto (fun n ↦ 1/(r n:ℝ)) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp hRReal).congr fun n ↦ (one_div (r n:ℝ)).symm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (Eventually.of_forall fun n ↦ div_nonneg (Nat.cast_nonneg _) (hS₀ n))
      (hSlow.mono fun n h ↦ h.le)
  exact ⟨r,fun _ ↦ Nat.succ_pos _,hR,hPhys,hLimit⟩

end NHBandPoisson
