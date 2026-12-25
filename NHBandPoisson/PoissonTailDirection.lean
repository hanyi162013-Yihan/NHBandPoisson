module

public import NHBandPoisson.PoissonTailBlock
public import NHBandPoisson.OpenEigenlineSiteParticipationMean

/-! To integrate the contribution of individual coordinates under the
ordinary spectral law we use profile weights proportional to the square
root of each block mass. Their sum is bounded by one for every profile. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

def probeDirectionScale (t : Fin n → ℝ) (k : Fin n) :=
  Real.sqrt (Real.sqrt (t k) / ∑ j, Real.sqrt (t j))

theorem measurable_probeDirectionScale : Measurable (probeDirectionScale (n:=n)) :=
  Measurable.of_eval fun k ↦ ((measurable_pi_apply k).sqrt.div
    (Finset.measurable_fun_sum _ fun j _ ↦ (measurable_pi_apply j).sqrt)).sqrt

theorem probeDirectionScale_sum (t : Fin n → ℝ) :
    (∑ k, (probeDirectionScale t k)^2) ≤ 1 := by
  unfold probeDirectionScale
  have hp (k : Fin n) : 0 ≤ Real.sqrt (t k) / ∑ j, Real.sqrt (t j) := by positivity
  simp_rw [fun k ↦ Real.sq_sqrt (hp k)]
  rw [← Finset.sum_div]
  exact div_self_le_one _

theorem probeDirectionScale_lower (hW : 0<W) (k : Fin n)
    {u : BandVector W n} (hu : 0<blockMass u k) {T : ℝ} (h : probeTailCost k u ≤ T) :
    1 ≤ T * W * (probeDirectionScale (blockMass u) k)^2 := by
  have ht : 0 < ∑ j, Real.sqrt (blockMass u j) :=
    Finset.sum_pos' (fun _ _ ↦ Real.sqrt_nonneg _)
      ⟨k,Finset.mem_univ _,Real.sqrt_pos.mpr hu⟩
  have hs : (∑ j,Real.sqrt (blockMass u j / blockMass u k)) ≤ T * W := by
    apply (div_le_iff₀ (show (0:ℝ)<W by exact_mod_cast hW)).mp
    unfold probeTailCost at h
    exact le_trans (le_add_of_nonneg_left (by positivity)) h
  have hm (j : Fin n) : 0 ≤ blockMass u j := by unfold blockMass; positivity
  simp_rw [fun j ↦ Real.sqrt_div (hm j),← Finset.sum_div] at hs
  rw [probeDirectionScale,Real.sq_sqrt (by positivity),← mul_div_assoc,one_le_div ht]
  exact (div_le_iff₀ (Real.sqrt_pos.mpr hu)).mp hs

def probeDirectionCost (P : BandMatrix W n) : ℝ :=
  W * siteIPRFromBlockShares (probeDirectionScale (markedBlockMass P)) (eigenlineCoordinateShares P)

theorem probeDirectionCost_nonneg (P : BandMatrix W n) : 0 ≤ probeDirectionCost P := by
  unfold probeDirectionCost siteIPRFromBlockShares
  positivity

theorem measurable_probeDirectionCost : Measurable (probeDirectionCost (W:=W) (n:=n)) :=
  measurable_const.mul (measurable_siteIPRFromBlockShares.comp
    ((measurable_probeDirectionScale.comp (Measurable.of_eval fun k ↦
      (continuous_markedBlockMass k).measurable)).prodMk measurable_eigenlineCoordinateShares))

theorem probeDirectionCost_eq (u : BandVector W n) :
    probeDirectionCost (lineProjector u) =
      ∑ k, W * (probeDirectionScale (blockMass u) k)^2 *
        ∑ i : Fin W, (‖u (k,i)‖^2 / blockMass u k)^2 := by
  have he : markedBlockMass (lineProjector u) = blockMass u :=
    funext (markedBlockMass_lineProjector u)
  simp only [probeDirectionCost,siteIPRFromBlockShares,eigenlineCoordinateShares,
    lineProjector_apply_diag,he,Finset.mul_sum,mul_assoc]

end NHBandPoisson

