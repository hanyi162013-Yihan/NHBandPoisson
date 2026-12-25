module

public import NHBandPoisson.GinibreFrameTangentGaussian
public import NHBandPoisson.QuadraticRingPathExponentialMoments
public import NHBandPoisson.RingIncrementPathCell

/-! Uniform Gaussian bounds for all tangent prefixes in fixed matrix rank. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace NHBandPoisson

variable {k n : ℕ}
local notation "K" => GinibreHermitianComponent k
local notation "T" => RingIncrements (n+1)
local notation "P" => C(unitInterval, ℝ)

def ginibreTangentComponentPath (W : ℝ) (p : K) (x : K → T) : P :=
  ringIncrementPathReadout (n+1) (Real.sqrt (W/((n+1:ℕ):ℝ))) (x p)

theorem continuous_ginibreTangentComponentPath (W : ℝ) (p : K) :
    Continuous (ginibreTangentComponentPath (n:=n) W p) :=
  (continuous_ringIncrementPathReadout _ _).comp (continuous_apply p)

theorem map_ginibreTangentComponentPath (q W : ℝ) (p : K) :
    (ginibrePositiveFrameTangentGaussian k n q W).map (ginibreTangentComponentPath W p) =
      (quadraticRingInterpolatedPathLaw q W (n+1) : Measure P) := by
  let F := ringIncrementPathReadout (n+1) (Real.sqrt (W/((n+1:ℕ):ℝ)))
  have hF : Measurable F := (continuous_ringIncrementPathReadout _ _).measurable
  change (Measure.pi (fun _ : K ↦ (quadraticRingGaussianIncrementLaw q W n : Measure T))).map
      (F ∘ fun x : K → T ↦ x p) = _
  rw [← Measure.map_map hF (measurable_pi_apply p),
    (measurePreserving_eval (fun _ : K ↦ (quadraticRingGaussianIncrementLaw q W n : Measure T)) p).map_eq]
  have h := congrArg (fun law : ProbabilityMeasure P ↦ (law : Measure P))
    (quadraticRingGaussianIncrementLaw_map_path q W n)
  rw [ProbabilityMeasure.toMeasure_map] at h
  exact h

theorem eventually_measureReal_ginibreTangentPrefix_gt_le_exp
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∀ {q W : ℝ}, 0≤q → q≤1-δ → 0<W → ∀ n : ℕ,
      (ginibrePositiveFrameTangentGaussian k n q W).real
        {x | ∃ (p : GinibreHermitianComponent k) (j : Fin (n+1)),
          b < |Real.sqrt (W/((n+1:ℕ):ℝ))*(∑ i ∈ prefixBonds j, (x p).val i)|} ≤
        (Fintype.card (GinibreHermitianComponent k):ℝ)*(12*Real.exp (-(δ/288)*b^2)) := by
  filter_upwards [eventually_measureReal_quadraticRingInterpolatedPath_norm_gt_le_exp hδ hδ'] with b hb
  intro q W hq hq' hW n
  let μ := ginibrePositiveFrameTangentGaussian k n q W
  let V (p : GinibreHermitianComponent k) :=
    {x | b < ‖ginibreTangentComponentPath (n:=n) W p x‖}
  have hSub : {x | ∃ (p : GinibreHermitianComponent k) (j : Fin (n+1)),
      b < |Real.sqrt (W/((n+1:ℕ):ℝ))*(∑ i ∈ prefixBonds j, (x p).val i)|} ⊆ ⋃ p, V p := by
    rintro x ⟨p,j,h⟩
    apply Set.mem_iUnion.mpr
    refine ⟨p,h.trans_le ?_⟩
    rw [← ringIncrementPathReadout_at_site,← Real.norm_eq_abs]
    exact ContinuousMap.norm_coe_le_norm (ginibreTangentComponentPath W p x) _
  have hV (p : GinibreHermitianComponent k) :
      μ.real (V p) ≤ 12*Real.exp (-(δ/288)*b^2) := by
    let E : Set P := {f | b < ‖f‖}
    have hE : MeasurableSet E := measurableSet_lt measurable_const continuous_norm.measurable
    have hmap := Measure.map_apply (μ:=μ) (continuous_ginibreTangentComponentPath (n:=n) W p).measurable hE
    have hEq : μ.real (V p) = (quadraticRingInterpolatedPathLaw q W (n+1) : Measure P).real E := by
      unfold Measure.real
      rw [← map_ginibreTangentComponentPath q W p]
      exact congrArg ENNReal.toReal hmap.symm
    rw [hEq]
    exact hb hq hq' hW (Nat.succ_pos n)
  calc
    _ ≤ μ.real (⋃ p, V p) := measureReal_mono hSub
    _ ≤ ∑ p, μ.real (V p) := measureReal_iUnion_fintype_le V
    _ ≤ ∑ _p : GinibreHermitianComponent k, 12*Real.exp (-(δ/288)*b^2) :=
      Finset.sum_le_sum fun _ _ ↦ hV _
    _ = _ := by simp [nsmul_eq_mul]

end NHBandPoisson
