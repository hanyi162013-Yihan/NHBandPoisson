module

public import NHBandPoisson.PhaseTensorProduct

/-! The deformed prefix operator applied to a fixed input is a polynomial
in the dilation parameter of the same degree as the single-phase space. -/

@[expose] public section

open scoped TensorProduct

namespace NHBandPoisson

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem map_vectorPolynomialEval (L : E →ₗ[ℂ] F) {D : ℕ}
    (p : Fin (D+1) → E) (z : ℂ) :
    L (vectorPolynomialEval p z)=vectorPolynomialEval (fun k ↦ L (p k)) z := by
  simp only [vectorPolynomialEval,map_sum,map_smul]

theorem vectorPolynomialEval_add {D : ℕ} (p q : Fin (D+1) → E) (t : ℂ) :
    vectorPolynomialEval (p+q) t=vectorPolynomialEval p t+vectorPolynomialEval q t := by
  simp only [vectorPolynomialEval,Pi.add_apply,smul_add,Finset.sum_add_distrib]

theorem phaseDilationCoefficients_eq_vectorPolynomialEval (D : ℕ) (t : ℂ) (p : Fin (D+1) → ℂ) :
    phaseDilationCoefficients D t p=vectorPolynomialEval (fun k ↦ Pi.single k (p k)) t := by
  classical
  funext k
  change t^k.val*p k=(∑ j : Fin (D+1), t^j.val • Pi.single j (p j)) k
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · simp [smul_eq_mul]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj.symm]

theorem exists_phaseDilationOperator_eq_vectorPolynomialEval (D : ℕ) {a : ℝ} (ha : 0≤a)
    (x : MeasureTheory.Lp ℂ 2 (phaseAngleLaw a)) :
    ∃ p : Fin (D+1) → MeasureTheory.Lp ℂ 2 (phaseAngleLaw a),
      ∀ t : ℂ, phaseDilationOperator D ha t x=vectorPolynomialEval p t := by
  classical
  let q := (phasePolynomialEquiv D ha).symm ((phasePolynomialRange D a).orthogonalProjectionOnto x)
  let Q := phasePolynomialToLp D a
  refine ⟨fun k ↦ Q (Pi.single k (q k)),fun t ↦ ?_⟩
  change Q (phaseDilationCoefficients D t q)=_
  rw [phaseDilationCoefficients_eq_vectorPolynomialEval,map_vectorPolynomialEval]

theorem exists_phaseTensorPrefixMaps_eq_vectorPolynomialEval (D n : ℕ)
    (a : Fin n → ℝ) (ha : ∀ j, 0≤a j) (j : Fin n) (x : phaseTensorProduct n a) :
    ∃ p : Fin (D+1) → phaseTensorProduct n a,
      ∀ t : ℂ, phaseTensorPrefixMaps D t n a ha j x=vectorPolynomialEval p t := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    let B := phaseTensorProduct n (fun i ↦ a i.succ)
    let A := MeasureTheory.Lp ℂ 2 (phaseAngleLaw (a 0))
    let P (t : ℂ) := phaseTensorPrefixMaps D t (n+1) a ha j
    change ∃ p : Fin (D+1) → (A ⊗[ℂ] B), ∀ t, P t x=vectorPolynomialEval p t
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0,fun t ↦ by simp [vectorPolynomialEval]⟩
    | tmul u v =>
      revert P
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · intro P
        obtain ⟨p,hp⟩ := exists_phaseDilationOperator_eq_vectorPolynomialEval D (ha 0) u
        let L := ((TensorProduct.mk ℂ A B).flip v).comp (phaseAngleMulUnitary (a 0)).toLinearMap
        refine ⟨fun k ↦ L (p k),fun t ↦ ?_⟩
        change phaseTensorPrefixMaps D t (n+1) a ha 0 (u ⊗ₜ[ℂ] v)=_
        rw [phaseTensorPrefixMaps,phasePrefixTensorMaps_zero,TensorProduct.mapL_tmul,
          ContinuousLinearMap.id_apply,phaseDilationWithPhase_apply,hp,← map_vectorPolynomialEval]
        rfl
      · intro P
        obtain ⟨q,hq⟩ := ih (fun i ↦ a i.succ) (fun i ↦ ha i.succ) i v
        let L := TensorProduct.mk ℂ A B (phaseAngleMulUnitary (a 0) u)
        refine ⟨fun k ↦ L (q k),fun t ↦ ?_⟩
        change phaseTensorPrefixMaps D t (n+1) a ha i.succ (u ⊗ₜ[ℂ] v)=_
        rw [phaseTensorPrefixMaps,phasePrefixTensorMaps_succ,TensorProduct.mapL_tmul,
          hq,← map_vectorPolynomialEval]
        rfl
    | add x y hx hy =>
      obtain ⟨p,hp⟩ := hx
      obtain ⟨q,hq⟩ := hy
      exact ⟨p+q,fun t ↦ by rw [map_add,hp,hq,vectorPolynomialEval_add]⟩

theorem exists_sum_phaseTensorPrefixMaps_eq_vectorPolynomialEval (D n : ℕ)
    (a : Fin n → ℝ) (ha : ∀ j, 0≤a j) (v : Fin n → ℂ) (x : phaseTensorProduct n a) :
    ∃ p : Fin (D+1) → phaseTensorProduct n a,
      ∀ t : ℂ, (∑ i, v i • phaseTensorPrefixMaps D t n a ha i x)=vectorPolynomialEval p t := by
  choose P hP using fun j ↦ exists_phaseTensorPrefixMaps_eq_vectorPolynomialEval D n a ha j x
  refine ⟨fun k ↦ ∑ i, v i • P i k,fun t ↦ ?_⟩
  simp only [hP,vectorPolynomialEval,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_congr rfl (fun _ _ ↦ by rw [mul_comm]))

end NHBandPoisson
