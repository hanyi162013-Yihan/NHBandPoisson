module

public import NHBandPoisson.CrossoverArcEndpointTrace
public import NHBandPoisson.CrossoverArcSimpleRootComplexSum

/-! The endpoint trace is jointly measurable in the band matrix and the
spatial profile. Repeated roots have zero weight in the totalized formula. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Polynomial Set
open scoped Matrix.Norms.Elementwise BigOperators

namespace NHBandPoisson

variable {W L : ℕ}
local notation "I" => Site W L
local notation "M" => BandMatrix W L

theorem tsum_crossoverArcSimpleRootComplexSum_eq_finset
    (p : ℂ[X]) (f : ℂ → ℂ) (hf : ∀ z,p.derivative.eval z=0 → f z=0) :
    (∑' z : crossoverArcSimpleRoots p,f z)=∑ z∈p.roots.toFinset,f z := by
  classical
  by_cases hp : p=0
  · subst p
    have hS : crossoverArcSimpleRoots (0:ℂ[X])=∅ := by simp [crossoverArcSimpleRoots]
    rw [hS]
    simp
  · let S := p.roots.toFinset.filter (fun z ↦ p.derivative.eval z≠0)
    have hS : crossoverArcSimpleRoots p=(S : Set ℂ) := by
      ext z
      simp only [crossoverArcSimpleRoots,mem_ofPred_eq,S,Finset.mem_coe,Finset.mem_filter,Multiset.mem_toFinset,
        Polynomial.mem_roots hp,Polynomial.IsRoot]
    let e : crossoverArcSimpleRoots p ≃ S := Equiv.subtypeEquivRight fun z ↦ Set.ext_iff.mp hS z
    have he : (∑' z : crossoverArcSimpleRoots p,f (z:ℂ))=∑' z : S,f (z:ℂ) :=
      e.tsum_eq (fun z ↦ f (z:ℂ))
    rw [he,tsum_fintype,Finset.sum_coe_sort]
    simp only [S,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : p.derivative.eval z=0
    · simp [hz,hf z hz]
    · simp [hz]

theorem measurable_crossoverArcEndpointTrace (U : Finset I) (H η : I → ℂ) (ε : ℂ)
    {f : ℂ → ℂ} (hf : Measurable f) :
    Measurable (fun X : M ↦ crossoverArcEndpointTrace U X H η ε f) := by
  let p (X : M) := crossoverArcRestrictionPencilPolynomial U U X H η ε 0 0
  let T (z : ℂ × M) : ℂ × (M × (ℂ × ℂ)) := (z.1,(z.2,(0,0)))
  have hT (z : ℂ × M) : AnalyticAt ℂ T z :=
    ((ContinuousLinearMap.fst ℂ ℂ M).analyticAt z).prod
      (((ContinuousLinearMap.snd ℂ ℂ M).analyticAt z).prod analyticAt_const)
  have hp (z : ℂ × M) : AnalyticAt ℂ (fun x : ℂ × M ↦ (p x.2).eval x.1) z :=
    (analyticAt_eval_crossoverArcRestrictionPencil_joint U U (Finset.Subset.refl _) H η ε (T z)).comp (hT z)
  have hTm : Measurable T := measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  let g (z : ℂ × M) := crossoverArcRestrictionRootWeight U U z.2 H η ε 0 0 z.1*f z.1
  have hg : Measurable g :=
    (((measurable_crossoverArcRestriction_joint_rootVelocities U U (Finset.Subset.refl _) H η ε).1).comp
      hTm).mul (hf.comp measurable_fst)
  have hEq (X : M) : crossoverArcEndpointTrace U X H η ε f =
      ∑' z : crossoverArcSimpleRoots (p X),g (z,X) := by
    symm
    change (∑' z : crossoverArcSimpleRoots (p X),g (z,X))=∑ z∈(p X).roots.toFinset,g (z,X)
    refine tsum_crossoverArcSimpleRootComplexSum_eq_finset (p X) (fun z ↦ g (z,X)) ?_
    intro z hz
    change (crossoverArcRestrictionPencilPolynomial U U X H η ε 0 0).derivative.eval z=0 at hz
    simp [g,crossoverArcRestrictionRootWeight,hz]
  simp_rw [hEq]
  let hBorel : BorelSpace M := inferInstanceAs (BorelSpace (I→I→ℂ))
  exact @measurable_crossoverArcSimpleRootComplexSum M _ _ _ _ _ _ hBorel p hp g hg

theorem crossoverArcEndpointTrace_eq_shifted (U : Finset I) (X : M) (H η : I → ℂ)
    (ε : ℂ) (f : ℂ → ℂ) :
    crossoverArcEndpointTrace U X H η ε f =
      crossoverArcEndpointTrace U
        (X+Matrix.diagonal (fun i ↦ ε*(H i*crossoverArcSiteIndicator U i))) 0 η ε f := by
  let Y := X+Matrix.diagonal (fun i ↦ ε*(H i*crossoverArcSiteIndicator U i))
  have hP (z : ℂ) :
      crossoverArcRestrictionPencilPolynomial U U X H η ε 0 z=
        crossoverArcRestrictionPencilPolynomial U U Y 0 η ε 0 z := by
    apply Polynomial.funext
    intro u
    rw [eval_crossoverArcRestrictionPencilPolynomial U U (Finset.Subset.refl _),
      eval_crossoverArcRestrictionPencilPolynomial U U (Finset.Subset.refl _)]
    congr 1
    ext i j
    by_cases h : i=j
    · subst j
      simp [Y,crossoverArcRestrictionMatrix,crossoverArcRestrictionWeight_zero U U (Finset.Subset.refl _)]
      ring
    · simp [Y,crossoverArcRestrictionMatrix,Matrix.diagonal_apply_ne _ h]
  simp only [crossoverArcEndpointTrace,crossoverArcRestrictionTrace,crossoverArcRestrictionRootWeight,hP,Y]

theorem measurable_crossoverArcEndpointTrace_jointProfile (U : Finset I) (η : I→ℂ) (ε : ℂ)
    {f : ℂ→ℂ} (hf : Measurable f) :
    Measurable (fun p : M × (I→ℂ) ↦ crossoverArcEndpointTrace U p.1 p.2 η ε f) := by
  let F (p : M × (I→ℂ)) := p.1+Matrix.diagonal (fun i ↦ ε*(p.2 i*crossoverArcSiteIndicator U i))
  have hF : Measurable F := by
    apply Measurable.of_eval_matrix
    intro i j
    have hX : Measurable (fun p : M × (I→ℂ) ↦ p.1 i j) := measurable_fst.eval_matrix
    by_cases h : i=j
    · subst j
      simp only [F,Matrix.add_apply,Matrix.diagonal_apply_eq]
      exact hX.add ((((measurable_pi_apply i).comp measurable_snd).mul_const _).const_mul _)
    · simpa only [F,Matrix.add_apply,Matrix.diagonal_apply_ne _ h,add_zero] using hX
  have hEq : (fun p : M × (I→ℂ) ↦ crossoverArcEndpointTrace U p.1 p.2 η ε f) =
      fun p ↦ crossoverArcEndpointTrace U (F p) 0 η ε f :=
    funext fun p ↦ crossoverArcEndpointTrace_eq_shifted U p.1 p.2 η ε f
  rw [hEq]
  exact (measurable_crossoverArcEndpointTrace U 0 η ε hf).comp hF

end NHBandPoisson
