module

public import NHBandPoisson.CrossoverWickFilteredCovariance

/-! For a symmetric cubic tensor and independent Gaussian channels,
the covariance separates into the squared tensor norm and the three
time covariance factors associated with each crossing matching. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace NHBandPoisson

variable {J K : Type*} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

def crossoverColoredWickReadout (A : Fin 3→J→ℝ) (c : Fin 3→K) (i : Fin 3) (p : J×K) : ℝ :=
  if p.2=c i then A i p.1 else 0

def crossoverColoredWickTriple (T : (Fin 3→K)→ℝ) (A : Fin 3→J→ℝ) (x : J×K→ℝ) : ℝ :=
  ∑ c,T c*crossoverFilteredWickTriple (crossoverColoredWickReadout A c) x

omit [DecidableEq J] in
private theorem sum_crossoverColoredWickReadout_pair (A B : Fin 3→J→ℝ) (c d : Fin 3→K)
    (i j : Fin 3) :
    (∑ p : J×K,crossoverColoredWickReadout A c i p*crossoverColoredWickReadout B d j p)=
      if d j=c i then ∑ t,A i t*B j t else 0 := by
  rw [Fintype.sum_prod_type]
  by_cases h : d j=c i
  · simp [crossoverColoredWickReadout,h,ite_mul]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro t _
    apply Finset.sum_eq_zero
    intro p _
    by_cases hc : p=c i
    · have hd : p≠d j := fun e ↦ h (e.symm.trans hc)
      simp only [crossoverColoredWickReadout,ite_eq_left hc,ite_eq_right hd,mul_zero]
    · simp [crossoverColoredWickReadout,hc]

omit [DecidableEq J] in
private theorem prod_crossoverColoredWickReadout_matches (A B : Fin 3→J→ℝ) (c d : Fin 3→K)
    (σ : Equiv.Perm (Fin 3)) :
    (∏ i,∑ p : J×K,crossoverColoredWickReadout A c i p*
      crossoverColoredWickReadout B d (σ i) p)=
      if ∀ i,d (σ i)=c i then ∏ i,∑ t,A i t*B (σ i) t else 0 := by
  classical
  simp_rw [sum_crossoverColoredWickReadout_pair]
  by_cases h : ∀ i,d (σ i)=c i
  · rw [ite_eq_left h]
    simp only [h,ite_eq_left]
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

set_option maxHeartbeats 7000000 in
theorem integrable_and_integral_crossoverColoredWickTriple_mul (T : (Fin 3→K)→ℝ)
    (hT : ∀ (c : Fin 3→K) (σ : Equiv.Perm (Fin 3)),T (c ∘ σ)=T c)
    (A B : Fin 3→J→ℝ) :
    let μ := Measure.pi (fun _ : J×K ↦ gaussianReal 0 1)
    Integrable (fun x ↦ crossoverColoredWickTriple T A x*crossoverColoredWickTriple T B x) μ ∧
    (∫ x,crossoverColoredWickTriple T A x*crossoverColoredWickTriple T B x ∂μ)=
      (∑ c,(T c)^2)*(∑ σ : Equiv.Perm (Fin 3),∏ i,∑ t,A i t*B (σ i) t) := by
  classical
  intro μ
  let F (c : Fin 3→K) := crossoverFilteredWickTriple (crossoverColoredWickReadout A c)
  let G (d : Fin 3→K) := crossoverFilteredWickTriple (crossoverColoredWickReadout B d)
  let V (σ : Equiv.Perm (Fin 3)) := ∏ i,∑ t,A i t*B (σ i) t
  let Q (c d : Fin 3→K) (σ : Equiv.Perm (Fin 3)) :=
    T c*T d*(if ∀ i,d (σ i)=c i then V σ else 0)
  let f (c d : Fin 3→K) (x : J×K→ℝ) := (T c*T d)*(F c x*G d x)
  have hFun (x : J×K→ℝ) : crossoverColoredWickTriple T A x*crossoverColoredWickTriple T B x=
      ∑ c,∑ d,f c d x := by
    change (∑ c,T c*F c x)*(∑ d,T d*G d x)=_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    unfold f
    ring
  have hI (c d : Fin 3→K) : Integrable (f c d) μ :=
    (integrable_crossoverFilteredWickTriple_mul _ _).const_mul _
  have hMoment (c d : Fin 3→K) : (∫ x,f c d x ∂μ)=∑ σ,Q c d σ := by
    change (∫ x,(T c*T d)*(F c x*G d x) ∂μ)=_
    rw [integral_const_mul]
    have h := integral_crossoverFilteredWickTriple_mul
      (crossoverColoredWickReadout A c) (crossoverColoredWickReadout B d)
    change (∫ x,F c x*G d x ∂μ)=_ at h
    rw [h,Finset.mul_sum]
    simp only [prod_crossoverColoredWickReadout_matches,Q,V]
  refine ⟨(integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun d _ ↦ hI c d).congr
    (ae_of_all _ fun x ↦ (hFun x).symm),?_⟩
  have hRead : (∫ x,crossoverColoredWickTriple T A x*crossoverColoredWickTriple T B x ∂μ)=
      ∑ c,∑ d,∑ σ,Q c d σ := by
    calc
      _ = ∫ x,(∑ c,∑ d,f c d x) ∂μ := integral_congr_ae (ae_of_all _ hFun)
      _ = ∑ c,∫ x,(∑ d,f c d x) ∂μ :=
        integral_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun d _ ↦ hI c d
      _ = ∑ c,∑ d,∫ x,f c d x ∂μ :=
        Finset.sum_congr rfl fun c _ ↦ integral_finsetSum _ fun d _ ↦ hI c d
      _ = _ := Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ hMoment c d
  rw [hRead]
  change (∑ c,∑ d,∑ σ,Q c d σ)=(∑ c,(T c)^2)*(∑ σ,V σ)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hMatch (d : Fin 3→K) : (∀ i,d (σ i)=c i) ↔ d=c ∘ σ.symm := by
    constructor
    · intro h
      funext j
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h (σ.symm j)
    · rintro rfl i
      simp
  simp only [Q,hMatch,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,hT,pow_two]

end NHBandPoisson
