module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Instances.Complex
public import Mathlib.Topology.Algebra.Order.Archimedean

/-! Rational polynomials in the real and imaginary coordinates are
uniformly dense on compact planar sets. -/

@[expose] public section

noncomputable section

open Set Metric
open scoped Topology

namespace NHBandPoisson

def planarCoordinate (j : Fin 2) : C(ℂ, ℝ) :=
  if j=0 then ⟨Complex.re,Complex.continuous_re⟩ else ⟨Complex.im,Complex.continuous_im⟩

def rationalPlanarPolynomial : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] C(ℂ, ℝ) :=
  MvPolynomial.aeval planarCoordinate

set_option maxHeartbeats 1600000 in
theorem exists_rationalPlanarPolynomial_uniformApproximation {K : Set ℂ} (hK : IsCompact K)
    (f : C(K, ℝ)) {ε : ℝ} (hε : 0<ε) :
    ∃ p : MvPolynomial (Fin 2) ℚ, ∀ z : K, |rationalPlanarPolynomial p z.val-f z|<ε := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let inc : C(K, ℂ) := ⟨Subtype.val,continuous_subtype_val⟩
  let E := (ContinuousMap.compRightAlgHom ℚ ℝ inc).comp rationalPlanarPolynomial
  let A := E.range
  let const : ℝ → C(K,ℝ) := algebraMap ℝ C(K,ℝ)
  have hConst : Continuous const := by
    change Continuous (fun r : ℝ ↦ algebraMap ℝ C(K,ℝ) r)
    simp_rw [Algebra.algebraMap_eq_smul_one]
    exact continuous_id.smul continuous_const
  have hConsts (r : ℝ) : const r ∈ A.topologicalClosure := by
    change const r ∈ closure (A : Set C(K,ℝ))
    have hRat : const r ∈ const '' closure (Set.range (fun q : ℚ ↦ (q:ℝ))) :=
      ⟨r,Rat.denseRange_cast r,rfl⟩
    apply closure_mono ?_ (image_closure_subset_closure_image hConst hRat)
    rintro _ ⟨_ ,⟨q,rfl⟩,rfl⟩
    change algebraMap ℝ C(K,ℝ) (algebraMap ℚ ℝ q) ∈ A
    rw [← IsScalarTower.algebraMap_apply ℚ ℝ C(K,ℝ)]
    exact A.algebraMap_mem q
  let B : Subalgebra ℝ C(K,ℝ) :=
    { A.topologicalClosure.toSubsemiring with
      algebraMap_mem' := hConsts }
  have hBClosed : IsClosed (B : Set C(K,ℝ)) := A.isClosed_topologicalClosure
  have hSep : B.SeparatesPoints := by
    intro x y hxy
    have hxy' : x.val ≠ y.val := fun h ↦ hxy (Subtype.ext h)
    have hEval (j : Fin 2) (z : K) : E (MvPolynomial.X j) z = planarCoordinate j z.val := by
      change (rationalPlanarPolynomial (MvPolynomial.X j)) z.val = _
      rw [rationalPlanarPolynomial,MvPolynomial.aeval_X]
    have hGen (j : Fin 2) : E (MvPolynomial.X j) ∈ B :=
      A.le_topologicalClosure ⟨_,rfl⟩
    by_cases hr : x.val.re = y.val.re
    · have hi : x.val.im ≠ y.val.im := fun he ↦ hxy' (Complex.ext hr he)
      refine ⟨E (MvPolynomial.X (1:Fin 2)),⟨_,hGen _,rfl⟩,?_⟩
      change E (MvPolynomial.X (1:Fin 2)) x ≠ E (MvPolynomial.X (1:Fin 2)) y
      rw [hEval,hEval,planarCoordinate,ite_eq_right (show (1:Fin 2) ≠ 0 by decide)]
      exact hi
    · refine ⟨E (MvPolynomial.X (0:Fin 2)),⟨_,hGen _,rfl⟩,?_⟩
      change E (MvPolynomial.X (0:Fin 2)) x ≠ E (MvPolynomial.X (0:Fin 2)) y
      rw [hEval,hEval,planarCoordinate,ite_eq_left rfl]
      exact hr
  have hf := ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints B hSep f
  change f ∈ closure (B : Set C(K,ℝ)) at hf
  rw [hBClosed.closure_eq] at hf
  change f ∈ closure (Set.range E) at hf
  obtain ⟨g,⟨p,rfl⟩,hNear⟩ := Metric.mem_closure_iff.mp hf ε hε
  refine ⟨p,fun z ↦ ?_⟩
  have hNorm : ‖E p-f‖<ε := by
    rw [dist_eq_norm, norm_sub_rev] at hNear
    exact hNear
  have hPoint := (ContinuousMap.norm_coe_le_norm (E p-f) z).trans_lt hNorm
  rw [ContinuousMap.sub_apply,Real.norm_eq_abs] at hPoint
  exact hPoint

end NHBandPoisson
