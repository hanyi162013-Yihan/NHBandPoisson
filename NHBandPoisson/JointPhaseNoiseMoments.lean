module

public import NHBandPoisson.JointPhaseProjectedNoise
public import NHBandPoisson.GaussianProductPowerMoments

/-! The determinant prefactor of the projected Gaussian has finite moments
for every fixed mean. -/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal ENNReal

namespace NHBandPoisson

variable {W n : ℕ}

noncomputable def pathPhaseNoiseLaw (W n : ℕ) (σ : ℝ≥0) : Measure (PathPhaseNoiseSample W n) :=
  Measure.pi fun _ ↦ circularGaussian σ

instance (σ : ℝ≥0) : IsProbabilityMeasure (pathPhaseNoiseLaw W n σ) := by
  unfold pathPhaseNoiseLaw
  infer_instance

theorem continuous_pathPhaseNoiseMatrix : Continuous (pathPhaseNoiseMatrix (W := W) (n := n)) := by
  apply continuous_matrix
  intro p q
  exact continuous_apply (p,q)

theorem pathPhaseProjectNoise_entry_memLp (σ d : ℝ≥0) (u t : Fin (n+1) → ℝ) (p q : PathPhaseSite W n) :
    MemLp (fun x ↦ pathPhaseProjectNoise u t (pathPhaseNoiseMatrix x) p q) d
      (pathPhaseNoiseLaw W n σ) := by
  have h (p q : PathPhaseSite W n) : MemLp (fun x : PathPhaseNoiseSample W n ↦ x (p,q)) d
      (pathPhaseNoiseLaw W n σ) := memLp_eval_circularGaussian_pi σ d (p,q)
  have hC : MemLp (fun x ↦ pathPhaseNoiseColumnCorrection u (pathPhaseNoiseMatrix x) p q) d
      (pathPhaseNoiseLaw W n σ) := by
    unfold pathPhaseNoiseColumnCorrection
    exact (memLp_finsetSum _ (fun i _ ↦ (h (i,0) q).const_mul _)).const_mul _
  have hR : MemLp (fun x ↦ pathPhaseNoiseRowCorrection t (pathPhaseNoiseMatrix x) p q) d
      (pathPhaseNoiseLaw W n σ) := by
    unfold pathPhaseNoiseRowCorrection
    exact (memLp_finsetSum _ (fun i _ ↦ (h p (i,0)).const_mul _)).const_mul _
  unfold pathPhaseProjectNoise
  by_cases ha : OpenAdjacent p.1 q.1
  · by_cases hp : p.2=0
    · by_cases hq : q.2=0
      · simp only [Matrix.of_apply,ha,hp,hq,ite_true]
        exact memLp_const _
      · simp only [Matrix.of_apply,ha,hp,hq,ite_true,ite_false]
        change MemLp ((fun x : PathPhaseNoiseSample W n ↦ x (p,q))-
          fun x ↦ pathPhaseNoiseColumnCorrection u (pathPhaseNoiseMatrix x) p q) _ _
        exact (h p q).sub hC
    · by_cases hq : q.2=0
      · simp only [Matrix.of_apply,ha,hp,hq,ite_true,ite_false]
        change MemLp ((fun x : PathPhaseNoiseSample W n ↦ x (p,q))-
          fun x ↦ pathPhaseNoiseRowCorrection t (pathPhaseNoiseMatrix x) p q) _ _
        exact (h p q).sub hR
      · simpa only [pathPhaseNoiseMatrix,Matrix.of_apply,ha,hp,hq,ite_true,ite_false,Pi.sub_apply] using h p q
  · simp only [Matrix.of_apply,ha,ite_false]
    exact memLp_const _

theorem integrable_det_pow_pathPhaseProjectNoise (σ : ℝ≥0) (u t : Fin (n+1) → ℝ)
    (M : Matrix (PathPhaseSite W n) (PathPhaseSite W n) ℂ) (k : ℕ) :
    Integrable (fun x ↦ ‖(M+pathPhaseProjectNoise u t (pathPhaseNoiseMatrix x)).det‖^k)
      (pathPhaseNoiseLaw W n σ) := by
  apply integrable_norm_det_pow_of_entry_memLp
  · exact (continuous_const.add ((continuous_pathPhaseProjectNoise u t).comp
      continuous_pathPhaseNoiseMatrix)).measurable
  · intro p q
    let d := Fintype.card (PathPhaseSite W n)*k
    have h := pathPhaseProjectNoise_entry_memLp σ (d:ℝ≥0) u t p q
    rw [← show ((d:ℝ≥0):ℝ≥0∞)=(↑(Fintype.card (PathPhaseSite W n)*k):ℝ≥0∞) by
      simp only [d,ENNReal.coe_natCast]]
    change MemLp ((fun _ : PathPhaseNoiseSample W n ↦ M p q)+
      fun x ↦ pathPhaseProjectNoise u t (pathPhaseNoiseMatrix x) p q) _ _
    exact (memLp_const (M p q)).add h

end NHBandPoisson
