module

public import NHBandPoisson.CrossoverCompactBridgeGaugePath
public import NHBandPoisson.WeakConvergenceVaryingReadout
public import Mathlib.Topology.Algebra.Order.Field

/-! Interpolation from an increasingly fine grid preserves convergence
of continuous paths in the uniform metric. -/

@[expose] public noncomputable section

open Filter Metric MeasureTheory
open scoped Topology

namespace NHBandPoisson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "P" => C(unitInterval,E)

def crossoverPathResample (l : ℕ) (f : P) : P :=
  crossoverLatticeInterpolatedPath l (fun j ↦ f (crossoverGridEndpoint l j))

theorem dist_crossoverPathResample_le (l : ℕ) (f g : P) :
    dist (crossoverPathResample l f) (crossoverPathResample l g)≤dist f g := by
  exact dist_crossoverLatticeInterpolatedPath_le_of_grid l _ _ dist_nonneg
    (fun j ↦ ContinuousMap.dist_apply_le_dist (f:=f) (g:=g) _)

theorem continuous_crossoverPathResample (l : ℕ) : Continuous (crossoverPathResample (E:=E) l) :=
  (LipschitzWith.of_dist_le_mul fun f g ↦ by
    simpa only [NNReal.coe_one,one_mul] using dist_crossoverPathResample_le l f g :
    LipschitzWith 1 (crossoverPathResample (E:=E) l)).continuous

set_option maxHeartbeats 3900000 in
theorem tendsto_crossoverPathResample_fixed (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (f : P) :
    Tendsto (fun n ↦ crossoverPathResample (l n) f) atTop (𝓝 f) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hU⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε/3) (by positivity)
  have hStep : Tendsto (fun n ↦ (l n+1:ℝ)⁻¹) atTop (𝓝 0) := by
    have hL : Tendsto (fun n ↦ l n+1) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ Nat.le_succ (l n)) hl
    simpa only [Function.comp_def,Nat.cast_succ] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hL) :
        Tendsto (fun n ↦ (((l n+1:ℕ):ℝ))⁻¹) atTop (𝓝 0))
  filter_upwards [hStep.eventually_lt_const hδ] with n hn
  apply lt_of_le_of_lt ((ContinuousMap.dist_le (by positivity : 0≤2*(ε/3))).mpr ?_)
    (by linarith only [hε])
  intro t
  let j := crossoverLatticeCell (l n) t
  let a := crossoverGridEndpoint (l n) j.castSucc
  let b := crossoverGridEndpoint (l n) j.succ
  let L := (l n+1:ℝ)
  have hL : 0<L := by unfold L; positivity
  have hcell := (crossoverLatticeCell_bounds (l n) t).2
  have hAt : (a:ℝ)≤t := by
    change (j.val:ℝ)/L≤(t:ℝ)
    exact (div_le_iff₀ hL).mpr (by rw [mul_comm]; exact hcell.1)
  have hTb : (t:ℝ)≤b := by
    change (t:ℝ)≤((j.val+1:ℕ):ℝ)/L
    rw [Nat.cast_succ,le_div_iff₀ hL,mul_comm]
    exact hcell.2
  have hGap : (b:ℝ)-(a:ℝ)=L⁻¹ := by
    change ((j.val+1:ℕ):ℝ)/L-(j.val:ℝ)/L=L⁻¹
    rw [Nat.cast_succ,← sub_div,add_sub_cancel_left,one_div]
  have hBA : dist b a<δ := by
    change |(b:ℝ)-(a:ℝ)|<δ
    rw [abs_of_nonneg (sub_nonneg.mpr (hAt.trans hTb)),hGap]
    exact hn
  have hTa : dist t a<δ := by
    change |(t:ℝ)-(a:ℝ)|<δ
    rw [abs_of_nonneg (sub_nonneg.mpr hAt)]
    exact (sub_le_sub_right hTb _).trans_lt (hGap.trans_lt hn)
  have h := dist_crossoverLatticeInterpolatedPath_left_le (l n)
    (fun j ↦ f (crossoverGridEndpoint (l n) j)) t
  change dist (crossoverPathResample (l n) f t) (f a)≤dist (f b) (f a) at h
  have hA : dist (f a) (f t)≤ε/3 := by
    rw [dist_comm]
    exact (hU hTa).le
  calc
    _ ≤ dist (crossoverPathResample (l n) f t) (f a)+dist (f a) (f t) := dist_triangle _ _ _
    _ ≤ ε/3+ε/3 := add_le_add (h.trans (hU hBA).le) hA
    _ = _ := by ring

theorem tendsto_crossoverPathResample_of_tendsto (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    {f : ℕ→P} {g : P} (hf : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n ↦ crossoverPathResample (l n) (f n)) atTop (𝓝 g) := by
  have h := tendsto_crossoverPathResample_fixed l hl g
  rw [Metric.tendsto_nhds] at hf h ⊢
  intro ε hε
  filter_upwards [hf (ε/2) (half_pos hε),h (ε/2) (half_pos hε)] with n hn hn'
  have h₁ := (dist_crossoverPathResample_le (l n) (f n) g).trans_lt hn
  exact (dist_triangle _ (crossoverPathResample (l n) g) _).trans_lt
    ((add_lt_add h₁ hn').trans_le (le_of_eq (by ring)))

theorem tendsto_crossoverPathResample_law_of_tendsto
    [CompleteSpace E] [SecondCountableTopology E] (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    {μ : ℕ→ProbabilityMeasure P} {μ₀ : ProbabilityMeasure P} (hμ : Tendsto μ atTop (𝓝 μ₀)) :
    Tendsto (fun n ↦ (μ n).map (crossoverPathResample (l n))) atTop (𝓝 μ₀) := by
  have h := tendsto_probabilityMeasure_map_of_varying_readout hμ
    (fun n ↦ crossoverPathResample (E:=E) (l n))
    (fun n ↦ (continuous_crossoverPathResample (l n)).measurable) id continuous_id
    (fun ψ hψ _ _ h ↦ tendsto_crossoverPathResample_of_tendsto (l∘ψ) (hl.comp hψ) h)
  have hId : μ₀.map id=μ₀ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_id]
  rwa [hId] at h

end NHBandPoisson
