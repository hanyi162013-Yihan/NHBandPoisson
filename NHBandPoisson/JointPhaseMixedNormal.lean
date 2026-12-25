module

public import NHBandPoisson.JointPhaseAlignedKernel

/-! The mixed Gaussian residuals lie in the orthogonal complement of
the two aligned line constraints. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate

namespace NHBandPoisson

variable {W n : ℕ}

noncomputable def pathPhaseMixedColumnNormal (u : Fin (n+1) → ℝ) (H : PathPhaseMatrix W n) :
    PathPhaseMatrix W n :=
  Matrix.of fun p q ↦ if OpenAdjacent p.1 q.1 ∧ p.2=0 ∧ q.2≠0 then
    pathPhaseNoiseColumnCorrection u H p q else 0

noncomputable def pathPhaseMixedRowNormal (t : Fin (n+1) → ℝ) (H : PathPhaseMatrix W n) :
    PathPhaseMatrix W n := (pathPhaseMixedColumnNormal t Hᵀ)ᵀ

theorem pathPhaseMixedRowNormal_apply (t : Fin (n+1) → ℝ) (H : PathPhaseMatrix W n)
    (p q : PathPhaseSite W n) :
    pathPhaseMixedRowNormal t H p q=if OpenAdjacent p.1 q.1 ∧ p.2≠0 ∧ q.2=0 then
      pathPhaseNoiseRowCorrection t H p q else 0 := by
  simp only [pathPhaseMixedRowNormal,pathPhaseMixedColumnNormal,Matrix.transpose_apply,Matrix.of_apply,
    pathPhaseNoiseColumnCorrection,pathPhaseNoiseRowCorrection]
  by_cases ha : OpenAdjacent p.1 q.1
  · have ha' := openAdjacent_comm.mp ha
    simp [ha,ha',and_comm]
  · have ha' : ¬OpenAdjacent q.1 p.1 := fun h ↦ ha (openAdjacent_comm.mp h)
    simp [ha,ha']

theorem pathPhase_eq_amplitude_add_noise_add_mixedNormal (u t : Fin (n+1) → ℝ)
    (H : PathPhaseMatrix W n) (hS : ∀ p q,¬OpenAdjacent p.1 q.1 → H p q=0) :
    H=pathPhaseLiftMatrix W (pathPhaseAmplitudePart H)+pathPhaseProjectNoise u t H+
      pathPhaseMixedColumnNormal u H+pathPhaseMixedRowNormal t H := by
  ext p q
  rw [Matrix.add_apply,Matrix.add_apply,Matrix.add_apply,pathPhaseMixedRowNormal_apply]
  by_cases ha : OpenAdjacent p.1 q.1 <;> by_cases hp : p.2=0 <;> by_cases hq : q.2=0 <;>
    simp [pathPhaseLiftMatrix,pathPhaseAmplitudePart,pathPhaseProjectNoise,pathPhaseMixedColumnNormal,
      ha,hp,hq,hS _ _]
  have hp' : p=(p.1,0) := Prod.ext rfl hp
  have hq' : q=(q.1,0) := Prod.ext rfl hq
  conv_lhs => rw [hp',hq']

theorem pathPhaseMixedColumnNormal_orthogonal (u : Fin (n+1) → ℝ)
    (A H : PathPhaseMatrix W n) (hS : ∀ p q,¬OpenAdjacent p.1 q.1 → A p q=0)
    (hL : pathPhaseLiftVector W (pathPhaseAlignedAmplitude u) ᵥ*A=0)
    (q : PathPhaseSite W n) :
    (∑ p, conj (A p q)*pathPhaseMixedColumnNormal u H p q)=0 := by
  by_cases hq : q.2=0
  · simp [pathPhaseMixedColumnNormal,hq]
  rw [Fintype.sum_prod_type]
  have h (i : Fin (n+1)) :
      (∑ a : Fin (W+2), conj (A (i,a) q)*pathPhaseMixedColumnNormal u H (i,a) q)=
        conj (A (i,0) q)*pathPhaseMixedColumnNormal u H (i,0) q := by
    rw [Fin.sum_univ_succ]
    simp only [pathPhaseMixedColumnNormal,Matrix.of_apply,Fin.succ_ne_zero,false_and,and_false,
      ite_false,mul_zero,Finset.sum_const_zero,add_zero]
  simp_rw [h]
  let d : ℂ := (∑ i∈Finset.univ.filter (fun i ↦ OpenAdjacent i q.1),
    (Real.sqrt (u i):ℂ)*H (i,0) q)/(pathProfileWindow u q.1:ℂ)
  have hA (i : Fin (n+1)) :
      conj (A (i,0) q)*pathPhaseMixedColumnNormal u H (i,0) q=
        conj ((Real.sqrt (u i):ℂ)*A (i,0) q)*d := by
    by_cases hi : OpenAdjacent i q.1
    · have hN : pathPhaseMixedColumnNormal u H (i,0) q=pathPhaseNoiseColumnCorrection u H (i,0) q := by
        simp [pathPhaseMixedColumnNormal,hi,hq]
      rw [hN,pathPhaseNoiseColumnCorrection,map_mul,Complex.conj_ofReal]
      unfold d
      ring
    · simp [pathPhaseMixedColumnNormal,hi,hS (i,0) q hi]
  have hZ := congrFun hL q
  rw [pathPhase_aligned_vecMul,Pi.zero_apply] at hZ
  change (∑ i,(Real.sqrt (u i):ℂ)*A (i,0) q)=0 at hZ
  simp_rw [hA]
  rw [← Finset.sum_mul,← map_sum,hZ,map_zero,zero_mul]

theorem pathPhaseMixedRowNormal_orthogonal (t : Fin (n+1) → ℝ)
    (A H : PathPhaseMatrix W n) (hS : ∀ p q,¬OpenAdjacent p.1 q.1 → A p q=0)
    (hR : A*ᵥpathPhaseLiftVector W (pathPhaseAlignedAmplitude t)=0)
    (p : PathPhaseSite W n) :
    (∑ q, conj (A p q)*pathPhaseMixedRowNormal t H p q)=0 := by
  have hSt (p q : PathPhaseSite W n) (h : ¬OpenAdjacent p.1 q.1) : Aᵀ p q=0 :=
    hS q p (fun hn ↦ h (openAdjacent_comm.mp hn))
  have hLt : pathPhaseLiftVector W (pathPhaseAlignedAmplitude t) ᵥ*Aᵀ=0 := by
    rwa [Matrix.vecMul_transpose]
  exact pathPhaseMixedColumnNormal_orthogonal t Aᵀ Hᵀ hSt hLt p

theorem pathPhaseMixedNormals_orthogonal (u t : Fin (n+1) → ℝ)
    (A H : PathPhaseMatrix W n) (hS : ∀ p q,¬OpenAdjacent p.1 q.1 → A p q=0)
    (hL : pathPhaseLiftVector W (pathPhaseAlignedAmplitude u) ᵥ*A=0)
    (hR : A*ᵥpathPhaseLiftVector W (pathPhaseAlignedAmplitude t)=0) :
    (∑ p,∑ q, conj (A p q)*(pathPhaseMixedColumnNormal u H+pathPhaseMixedRowNormal t H) p q)=0 := by
  simp only [Matrix.add_apply,mul_add,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun p q ↦ conj (A p q)*pathPhaseMixedColumnNormal u H p q)]
  simp only [pathPhaseMixedColumnNormal_orthogonal u A H hS hL,
    pathPhaseMixedRowNormal_orthogonal t A H hS hR,Finset.sum_const_zero,add_zero]

end NHBandPoisson
