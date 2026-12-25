module

public import NHBandPoisson.JointPhaseReflection
public import NHBandPoisson.SpectralRotation

/-! The nonamplitude Gaussian coordinates are obtained by projecting
each supported mixed row or column off its local profile line. -/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal

namespace NHBandPoisson

variable {W n : ℕ}

noncomputable def pathPhaseNoiseColumnCorrection (u : Fin (n+1) → ℝ)
    (H : Matrix (PathPhaseSite W n) (PathPhaseSite W n) ℂ) (p q : PathPhaseSite W n) : ℂ :=
  ((Real.sqrt (u p.1):ℂ)/(pathProfileWindow u q.1:ℂ))*
    ∑ i∈Finset.univ.filter (fun i ↦ OpenAdjacent i q.1), (Real.sqrt (u i):ℂ)*H (i,0) q

noncomputable def pathPhaseNoiseRowCorrection (t : Fin (n+1) → ℝ)
    (H : Matrix (PathPhaseSite W n) (PathPhaseSite W n) ℂ) (p q : PathPhaseSite W n) : ℂ :=
  ((Real.sqrt (t q.1):ℂ)/(pathProfileWindow t p.1:ℂ))*
    ∑ i∈Finset.univ.filter (fun i ↦ OpenAdjacent i p.1), (Real.sqrt (t i):ℂ)*H p (i,0)

noncomputable def pathPhaseProjectNoise (u t : Fin (n+1) → ℝ)
    (H : Matrix (PathPhaseSite W n) (PathPhaseSite W n) ℂ) :
    Matrix (PathPhaseSite W n) (PathPhaseSite W n) ℂ :=
  Matrix.of fun p q ↦
    if OpenAdjacent p.1 q.1 then
      if p.2=0 then
        if q.2=0 then 0 else H p q-pathPhaseNoiseColumnCorrection u H p q
      else if q.2=0 then H p q-pathPhaseNoiseRowCorrection t H p q else H p q
    else 0

theorem pathPhaseNoiseColumnCorrection_reflect (u : Fin (n+1) → ℝ) (j : Fin (n+1))
    (H : Matrix (PathPhaseSite W n) (PathPhaseSite W n) ℂ) (p q : PathPhaseSite W n) :
    pathPhaseNoiseColumnCorrection u (pathPhaseReflect j H) p q=
      pathPhaseNoiseColumnCorrection u H p q*pathPhaseSpecialSign j q := by
  have hAmp (i : Fin (n+1)) : pathPhaseSpecialSign (W := W) j (i,0)=1 :=
    pathPhaseSpecialSign_amplitude j (i,0) rfl
  unfold pathPhaseNoiseColumnCorrection
  simp_rw [pathPhaseReflect_apply,hAmp,one_mul,← mul_assoc,
    ← Finset.sum_mul]
  ring

theorem pathPhaseNoiseRowCorrection_reflect (t : Fin (n+1) → ℝ) (j : Fin (n+1))
    (H : Matrix (PathPhaseSite W n) (PathPhaseSite W n) ℂ) (p q : PathPhaseSite W n) :
    pathPhaseNoiseRowCorrection t (pathPhaseReflect j H) p q=
      pathPhaseSpecialSign j p*pathPhaseNoiseRowCorrection t H p q := by
  have hAmp (i : Fin (n+1)) : pathPhaseSpecialSign (W := W) j (i,0)=1 :=
    pathPhaseSpecialSign_amplitude j (i,0) rfl
  unfold pathPhaseNoiseRowCorrection
  simp_rw [pathPhaseReflect_apply,hAmp,mul_one,
    mul_left_comm (↑(Real.sqrt (t _))) (pathPhaseSpecialSign j p),← Finset.mul_sum]
  ring

theorem pathPhaseProjectNoise_reflect (u t : Fin (n+1) → ℝ) (j : Fin (n+1))
    (H : Matrix (PathPhaseSite W n) (PathPhaseSite W n) ℂ) :
    pathPhaseProjectNoise u t (pathPhaseReflect j H)=pathPhaseReflect j (pathPhaseProjectNoise u t H) := by
  ext p q
  rw [pathPhaseReflect_apply]
  by_cases ha : OpenAdjacent p.1 q.1
  all_goals
    by_cases hp : p.2=0 <;> by_cases hq : q.2=0 <;>
      simp only [pathPhaseProjectNoise,Matrix.of_apply,ha,hp,hq,ite_true,ite_false,pathPhaseReflect_apply,
        pathPhaseNoiseColumnCorrection_reflect,pathPhaseNoiseRowCorrection_reflect,
        pathPhaseSpecialSign_amplitude,
        zero_mul,mul_zero,one_mul,mul_one,mul_sub,sub_mul]
  all_goals first | assumption | rfl

theorem continuous_pathPhaseProjectNoise (u t : Fin (n+1) → ℝ) :
    Continuous (pathPhaseProjectNoise (W := W) u t) := by
  apply continuous_matrix
  intro p q
  unfold pathPhaseProjectNoise pathPhaseNoiseColumnCorrection pathPhaseNoiseRowCorrection
  by_cases ha : OpenAdjacent p.1 q.1 <;> by_cases hp : p.2=0 <;> by_cases hq : q.2=0 <;>
    simp only [Matrix.of_apply,ha,hp,hq,ite_true,ite_false] <;> fun_prop

abbrev PathPhaseNoiseSample (W n : ℕ) := PathPhaseSite W n × PathPhaseSite W n → ℂ

def pathPhaseNoiseMatrix (x : PathPhaseNoiseSample W n) :
    Matrix (PathPhaseSite W n) (PathPhaseSite W n) ℂ :=
  Matrix.of fun p q ↦ x (p,q)

def pathPhaseNoiseSampleReflect (j : Fin (n+1)) (x : PathPhaseNoiseSample W n) : PathPhaseNoiseSample W n :=
  fun pq ↦ x pq*(pathPhaseSpecialSign j pq.1*pathPhaseSpecialSign j pq.2)

theorem pathPhaseNoiseMatrix_sampleReflect (j : Fin (n+1)) (x : PathPhaseNoiseSample W n) :
    pathPhaseNoiseMatrix (pathPhaseNoiseSampleReflect j x)=pathPhaseReflect j (pathPhaseNoiseMatrix x) := by
  ext p q
  simp only [pathPhaseNoiseMatrix,pathPhaseNoiseSampleReflect,Matrix.of_apply,pathPhaseReflect_apply]
  ring

theorem measurePreserving_pathPhaseNoiseSampleReflect (σ : ℝ≥0) (j : Fin (n+1)) :
    MeasurePreserving (pathPhaseNoiseSampleReflect (W := W) j)
      (Measure.pi fun _ ↦ circularGaussian σ) (Measure.pi fun _ ↦ circularGaussian σ) := by
  have hSign (p : PathPhaseSite W n) : ‖pathPhaseSpecialSign j p‖₊=1 := by
    unfold pathPhaseSpecialSign
    split <;> simp
  unfold pathPhaseNoiseSampleReflect
  refine measurePreserving_pi (fun _ ↦ circularGaussian σ) (fun _ ↦ circularGaussian σ)
    (f := fun (pq : PathPhaseSite W n × PathPhaseSite W n) (x : ℂ) ↦
      x*(pathPhaseSpecialSign j pq.1*pathPhaseSpecialSign j pq.2)) ?_
  intro pq
  let c : ℂ := pathPhaseSpecialSign j pq.1*pathPhaseSpecialSign j pq.2
  refine ⟨continuous_id.mul continuous_const |>.measurable,
    circularGaussian_map_mul_unit σ c ?_⟩
  simp only [c,nnnorm_mul,hSign,one_mul]

end NHBandPoisson
