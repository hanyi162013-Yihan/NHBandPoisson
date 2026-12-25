module

public import NHBandPoisson.PhaseTensorL2

/-! Monomials realize the prefix operators at dilation one as multiplication
by the corresponding prefix of unit phases. -/

@[expose] public section

open MeasureTheory
open scoped TensorProduct ENNReal

namespace NHBandPoisson

theorem memLp_phasePower (a : ℝ) (k : ℕ) : MemLp (fun x ↦ phaseAtAngle x^k) 2 (phaseAngleLaw a) := by
  haveI := isProbabilityMeasure_phaseAngleLaw a
  apply MemLp.of_bound (continuous_phaseAtAngle.pow k).aestronglyMeasurable 1
  exact ae_of_all _ (fun x ↦ by simp [norm_pow])

noncomputable def phasePowerToLp (a : ℝ) (k : ℕ) : Lp ℂ 2 (phaseAngleLaw a) :=
  (memLp_phasePower a k).toLp _

theorem phasePowerToLp_ae (a : ℝ) (k : ℕ) :
    ⇑(phasePowerToLp a k)=ᵐ[phaseAngleLaw a] fun x ↦ phaseAtAngle x^k :=
  (memLp_phasePower a k).coeFn_toLp

theorem phasePolynomialToLp_single (D : ℕ) (a : ℝ) (k : Fin (D+1)) :
    phasePolynomialToLp D a (Pi.single k 1)=phasePowerToLp a k.val := by
  classical
  apply Lp.ext
  filter_upwards [phasePowerToLp_ae a k.val,phasePolynomialToLp_ae D a (Pi.single k 1)] with x h₁ h₂
  change phasePolynomialToLp D a (Pi.single k 1) x=phasePowerToLp a k.val x
  rw [h₁,h₂]
  unfold phasePolynomialFun vectorPolynomialEval
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · simp [smul_eq_mul]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]

theorem phaseAngleMulUnitary_power (a : ℝ) (k : ℕ) :
    phaseAngleMulUnitary a (phasePowerToLp a k)=phasePowerToLp a (k+1) := by
  apply Lp.ext
  filter_upwards [phaseAngleMulUnitary_ae a (phasePowerToLp a k),
    phasePowerToLp_ae a k,phasePowerToLp_ae a (k+1)] with x h₀ h₁ h₂
  change phaseAngleMulUnitary a (phasePowerToLp a k) x=phasePowerToLp a (k+1) x
  rw [h₀,h₁,h₂,pow_succ']

theorem phaseDilationWithPhase_one_power (D : ℕ) {a : ℝ} (ha : 0≤a) {k : ℕ} (hk : k≤D) :
    phaseDilationWithPhase D ha 1 (phasePowerToLp a k)=phasePowerToLp a (k+1) := by
  let i : Fin (D+1) := ⟨k,by omega⟩
  have hSingle : phasePolynomialToLp D a (Pi.single i 1)=phasePowerToLp a k :=
    phasePolynomialToLp_single D a i
  rw [phaseDilationWithPhase_apply,← hSingle,phaseDilationOperator_one_phasePolynomialToLp,
    hSingle,phaseAngleMulUnitary_power]

noncomputable def phaseTensorMonomial :
    (n : ℕ) → (a : Fin n → ℝ) → (Fin n → ℕ) → phaseTensorProduct n a
  | 0, _, _ => 1
  | n+1, a, k => phasePowerToLp (a 0) (k 0) ⊗ₜ[ℂ]
      phaseTensorMonomial n (fun j ↦ a j.succ) (fun j ↦ k j.succ)

theorem phaseTensorMonomial_mem_positiveRange (D n : ℕ) (a : Fin n → ℝ) (k : Fin n → ℕ)
    (hk : ∀ j, 0<k j ∧ k j≤D) :
    phaseTensorMonomial n a k∈phaseTensorPositivePolynomialRange D n a := by
  induction n with
  | zero => exact Submodule.mem_top
  | succ n ih =>
    rw [phaseTensorMonomial,phaseTensorPositivePolynomialRange]
    apply Submodule.subset_span
    refine ⟨_,?_,_,ih _ _ (fun j ↦ hk j.succ),rfl⟩
    apply (mem_phasePositivePolynomialRange_iff _ _ _).mpr
    let i : Fin (D+1) := ⟨k 0,by have := (hk 0).2; omega⟩
    refine ⟨Pi.single i 1,?_,phasePolynomialToLp_single D (a 0) i⟩
    apply Pi.single_eq_of_ne
    intro h
    have hi := congrArg Fin.val h
    change 0=k 0 at hi
    exact (hk 0).1.ne' hi.symm

theorem phaseTensorToProductL2_monomial_ae (n : ℕ) (a : Fin n → ℝ) (k : Fin n → ℕ) :
    ⇑(phaseTensorToProductL2 n a (phaseTensorMonomial n a k))=ᵐ[phaseProductAngleLaw a]
      fun p ↦ ∏ i, phaseAtAngle (p i)^(k i) := by
  induction n with
  | zero =>
    rw [phaseTensorMonomial]
    simpa using phaseTensorToProductL2_zero_ae a 1
  | succ n ih =>
    rw [phaseTensorMonomial]
    let a' (j : Fin n) := a j.succ
    let k' (j : Fin n) := k j.succ
    letI := isProbabilityMeasure_phaseAngleLaw (a 0)
    let Q := phaseTensorToProductL2 n a' (phaseTensorMonomial n a' k')
    have hE := measurePreserving_phaseAngleHeadEquiv a
    have hF := (Measure.quasiMeasurePreserving_fst (μ := phaseAngleLaw (a 0))
      (ν := phaseProductAngleLaw a')).comp hE.quasiMeasurePreserving
    have hG := (Measure.quasiMeasurePreserving_snd (μ := phaseAngleLaw (a 0))
      (ν := phaseProductAngleLaw a')).comp hE.quasiMeasurePreserving
    have hf := hF.ae_eq_comp (phasePowerToLp_ae (a 0) (k 0))
    have hg := hG.ae_eq_comp (ih a' k')
    filter_upwards [phaseTensorToProductL2_tmul_ae a (phasePowerToLp (a 0) (k 0))
      (phaseTensorMonomial n a' k'),hf,hg] with p hp hf' hg'
    change phaseTensorToProductL2 (n+1) a (phasePowerToLp (a 0) (k 0) ⊗ₜ[ℂ]
      phaseTensorMonomial n a' k') p=_
    rw [hp]
    simp only [Function.comp_apply,phaseAngleHeadEquiv_apply] at hf' hg'
    rw [hf',hg',Fin.prod_univ_succ]

def phasePrefixRaise {n : ℕ} (k : Fin n → ℕ) (j : Fin n) (i : Fin n) : ℕ :=
  k i+if i≤j then 1 else 0

theorem phaseTensorPrefixMaps_one_monomial (D n : ℕ) (a : Fin n → ℝ) (ha : ∀ i, 0≤a i)
    (j : Fin n) (k : Fin n → ℕ) (hk : ∀ i, k i≤D) :
    phaseTensorPrefixMaps D 1 n a ha j (phaseTensorMonomial n a k)=
      phaseTensorMonomial n a (phasePrefixRaise k j) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    revert hk
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · intro hk
      rw [phaseTensorPrefixMaps,phasePrefixTensorMaps_zero,phaseTensorMonomial,
        TensorProduct.mapL_tmul,ContinuousLinearMap.id_apply,
        phaseDilationWithPhase_one_power D (ha 0) (hk 0),phaseTensorMonomial]
      have hHead : phasePrefixRaise k (0 : Fin (n+1)) 0=k 0+1 := by simp [phasePrefixRaise]
      have hTail : (fun i : Fin n ↦ phasePrefixRaise k (0 : Fin (n+1)) i.succ)=fun i ↦ k i.succ := by
        funext i
        simp [phasePrefixRaise]
      rw [hHead,hTail]
    · intro hk
      rw [phaseTensorPrefixMaps,phasePrefixTensorMaps_succ,phaseTensorMonomial,
        TensorProduct.mapL_tmul,LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry,phaseAngleMulUnitary_power,
        ih _ _ j _ (fun i ↦ hk i.succ),phaseTensorMonomial]
      have hHead : phasePrefixRaise k j.succ 0=k 0+1 := by simp [phasePrefixRaise]
      have hTail : (fun i : Fin n ↦ phasePrefixRaise k j.succ i.succ)=
          phasePrefixRaise (fun i ↦ k i.succ) j := by
        funext i
        simp [phasePrefixRaise]
      rw [hHead,hTail]

end NHBandPoisson
