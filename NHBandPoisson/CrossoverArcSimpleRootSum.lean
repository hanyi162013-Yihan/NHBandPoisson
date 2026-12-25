module

public import NHBandPoisson.CrossoverArcWindowMeasurability
public import NHBandPoisson.ParameterizedRegularFiberArea
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Norm.Transitivity

/-! A jointly analytic polynomial family has measurable weighted
root sums on its simple root set. -/

@[expose] public noncomputable section

open MeasureTheory Polynomial Set
open scoped ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

def crossoverArcSimpleRoots (p : ℂ[X]) : Set ℂ :=
  {u | p.eval u=0 ∧ p.derivative.eval u≠0}

theorem finite_crossoverArcSimpleRoots (p : ℂ[X]) : (crossoverArcSimpleRoots p).Finite := by
  by_cases hp : p=0
  · simp [hp,crossoverArcSimpleRoots]
  · apply (Polynomial.finite_setOfPred_isRoot hp).subset
    exact fun _ h ↦ h.1

theorem crossoverArcSimpleRoots_eq_roots (p : ℂ[X]) (hp : p.Separable) :
    crossoverArcSimpleRoots p=(p.roots.toFinset : Set ℂ) := by
  classical
  ext u
  change (p.IsRoot u ∧ p.derivative.eval u≠0) ↔ u∈(p.roots.toFinset : Set ℂ)
  rw [Finset.mem_coe,Multiset.mem_toFinset,Polynomial.mem_roots hp.ne_zero]
  exact ⟨And.left,fun h ↦ ⟨h,eval_derivative_ne_zero_of_root_separable hp h⟩⟩

theorem measurable_crossoverArcSimpleRootSum {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℂ P] [NormedSpace ℝ P] [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P]
    (p : P→ℂ[X]) (hp : ∀ z : ℂ × P,AnalyticAt ℂ (fun x : ℂ × P ↦ (p x.2).eval x.1) z)
    (g : ℂ × P→ℝ≥0∞) (hg : Measurable g) :
    Measurable (fun a ↦ ∑' u : crossoverArcSimpleRoots (p a),g (u,a)) := by
  let F (z : ℂ × P) := (p z.2).eval z.1
  let D (z : ℂ × P) := fderiv ℝ F z
  let J (z : ℂ × P) := (p z.2).derivative.eval z.1
  have hEval (z : ℂ × P) : (fderiv ℂ F z).comp (ContinuousLinearMap.inl ℂ ℂ P)=
      J z • ContinuousLinearMap.id ℂ ℂ := by
    have hh := (hp z).differentiableAt.hasFDerivAt.comp z.1
      (hasFDerivAt_prodMk_left (𝕜:=ℂ) z.1 z.2)
    have h : HasDerivAt (F ∘ fun u ↦ (u,z.2)) (J z) z.1 := (p z.2).hasDerivAt _
    rw [← hh.fderiv,h.hasFDerivAt.fderiv]
    ext
    simp [smul_eq_mul,mul_comm]
  have hJ : Continuous J := by
    have hF : ContDiff ℂ 1 F := contDiff_iff_contDiffAt.mpr
      (fun z ↦ (hp z).contDiffAt)
    have hC : Continuous (fun z : ℂ × P ↦ fderiv ℂ F z (1,0)) :=
      (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hEq (z : ℂ × P) : fderiv ℂ F z (1,0)=J z := by
      have := congrArg (fun L : ℂ→L[ℂ] ℂ ↦ L 1) (hEval z)
      simpa [smul_eq_mul] using this
    simpa only [hEq] using hC
  let S := {z : ℂ × P | J z≠0}
  have hS : MeasurableSet S := (measurableSet_eq_fun hJ.measurable measurable_const).compl
  have hD (z : ℂ × P) (_ : z∈S) : HasStrictFDerivAt F (D z) z := by
    have h : HasStrictFDerivAt F ((fderiv ℂ F z).restrictScalars ℝ) z :=
      (hp z).hasStrictFDerivAt.restrictScalars ℝ
    change HasStrictFDerivAt F (fderiv ℝ F z) z
    rw [h.hasFDerivAt.fderiv]
    exact h
  have hI (z : ℂ × P) (hz : z∈S) : ((D z).comp (ContinuousLinearMap.inl ℝ ℂ P)).det≠0 := by
    have hP := (hD z hz).hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left (𝕜:=ℝ) z.1 z.2)
    have h : HasDerivAt (F ∘ fun u ↦ (u,z.2)) (J z) z.1 := (p z.2).hasDerivAt _
    have he : (D z).comp (ContinuousLinearMap.inl ℝ ℂ P)=
        (J z • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ := by
      rw [← hP.fderiv,(h.hasFDerivAt.restrictScalars ℝ).fderiv]
      ext u
      simp [smul_eq_mul,mul_comm]
    rw [he]
    change LinearMap.det ((J z • LinearMap.id : ℂ→ₗ[ℂ] ℂ).restrictScalars ℝ)≠0
    rw [LinearMap.det_restrictScalars,LinearMap.det_smul,Module.finrank_self,pow_one,
      LinearMap.det_id,mul_one,Algebra.norm_complex_eq]
    change Complex.normSq (J z)≠0
    rw [Complex.normSq_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hz)
  let μ := (Module.finBasis ℝ (ℂ × P)).addHaar
  obtain ⟨hM,_⟩ := parameterized_regular_fiber_area μ hS hD hI g hg
  have hMap := hM.comp ((measurable_const (a:=(0:ℂ))).prodMk (measurable_id (α:=P)))
  let M (a : P) := ∑' u : {u : ℂ | (u,a)∈S ∧ F (u,a)=0}, g (u,a)
  have hEq (a : P) : (∑' u : crossoverArcSimpleRoots (p a),g (u,a))=M a := by
    let e : crossoverArcSimpleRoots (p a) ≃ {u : ℂ | (u,a)∈S ∧ F (u,a)=0} :=
      Equiv.subtypeEquivRight (fun _ ↦ and_comm)
    exact e.tsum_eq (fun u ↦ g (u,a))
  simp_rw [hEq]
  exact hMap

theorem analyticAt_eval_crossoverRingArcPencil_joint {W l : ℕ} (arc : Finset (Fin l))
    (a : Fin l→ℂ) (ε : ℂ) (z : ℂ × BandMatrix W l) :
    AnalyticAt ℂ (fun x : ℂ × BandMatrix W l ↦ (crossoverRingArcPencilPolynomial arc x.2 a ε).eval x.1) z := by
  classical
  simp only [eval_crossoverRingArcPencilPolynomial,Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply analyticAt_const.mul
  apply Finset.analyticAt_fun_prod
  intro i _
  have hEntry : AnalyticAt ℂ (fun x : ℂ × BandMatrix W l ↦ x.2 (σ i) i) z :=
    ((ContinuousLinearMap.proj (R:=ℂ) i).comp ((ContinuousLinearMap.proj (R:=ℂ) (σ i)).comp
      (ContinuousLinearMap.snd ℂ ℂ (BandMatrix W l)))).analyticAt z
  by_cases h : σ i=i
  · have hz : AnalyticAt ℂ (fun x : ℂ × BandMatrix W l ↦ x.1) z :=
      (ContinuousLinearMap.fst ℂ ℂ (BandMatrix W l)).analyticAt z
    by_cases hi : i.1∈arc
    · convert hEntry.sub ((analyticAt_const (v:=ε)).mul ((analyticAt_const (v:=a i.1)).add hz)) using 1
      funext x
      simp [Matrix.sub_apply,h,hi]
    · convert hEntry.sub (analyticAt_const (v:=ε*a i.1)) using 1
      funext x
      simp [Matrix.sub_apply,h,hi]
  · simpa only [Matrix.sub_apply,Matrix.smul_apply,Matrix.diagonal_apply_ne _ h,smul_zero,sub_zero]
      using hEntry

end NHBandPoisson
