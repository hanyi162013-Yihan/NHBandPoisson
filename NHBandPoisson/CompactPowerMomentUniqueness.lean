module

public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! On a compact real interval, all power moments determine a
finite measure. Polynomial functions separate points and are dense. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Topology NNReal

namespace NHBandPoisson

private theorem continuous_integral_continuousMap_arg {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] :
    Continuous (fun f : C(X, ℝ) ↦ ∫ x, f x ∂μ) := by
  apply (show LipschitzWith (μ.real univ).toNNReal (fun f : C(X, ℝ) ↦ ∫ x, f x ∂μ) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro f g
  have hI (h : C(X, ℝ)) : Integrable (fun x ↦ h x) μ :=
    Integrable.of_bound h.continuous.measurable.aestronglyMeasurable ‖h‖
      (ae_of_all _ fun x ↦ ContinuousMap.norm_coe_le_norm h x)
  rw [dist_eq_norm,dist_eq_norm,Real.coe_toNNReal _ measureReal_nonneg,← integral_sub (hI f) (hI g)]
  have h := norm_integral_le_of_norm_le_const (μ:=μ) (C:=‖f-g‖) (ae_of_all _ fun x ↦
    ContinuousMap.norm_coe_le_norm (f-g) x)
  exact h.trans_eq (mul_comm _ _)

theorem measure_eq_of_interval_power_moments {a b : ℝ}
    {P Q : Measure (Icc a b)} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : ∀ n : ℕ, (∫ x : Icc a b, (x:ℝ)^n ∂P) = ∫ x : Icc a b, (x:ℝ)^n ∂Q) :
    P = Q := by
  haveI : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let A := polynomialFunctions (Icc a b)
  let S : Set C(Icc a b, ℝ) := {f | (∫ x, f x ∂P) = ∫ x, f x ∂Q}
  have hC : IsClosed S := isClosed_eq (continuous_integral_continuousMap_arg P)
    (continuous_integral_continuousMap_arg Q)
  have hI (R : Measure (Icc a b)) [IsFiniteMeasure R] (p : Polynomial ℝ) :
      Integrable (fun x : Icc a b ↦ p.eval (x:ℝ)) R := by
    let f := p.toContinuousMapOn (Icc a b)
    exact Integrable.of_bound f.continuous.measurable.aestronglyMeasurable ‖f‖
      (ae_of_all _ fun x ↦ ContinuousMap.norm_coe_le_norm f x)
  have hPoly (p : Polynomial ℝ) :
      (∫ x : Icc a b, p.eval (x:ℝ) ∂P) = ∫ x : Icc a b, p.eval (x:ℝ) ∂Q := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp_rw [Polynomial.eval_add]
      rw [integral_add (hI P p) (hI P q),integral_add (hI Q p) (hI Q q),hp,hq]
    | monomial n c =>
      simp_rw [Polynomial.eval_monomial,integral_const_mul,h n]
  have hSub : (A : Set C(Icc a b, ℝ)) ⊆ S := by
    intro f hf
    change f ∈ (polynomialFunctions (Icc a b) : Set C(Icc a b, ℝ)) at hf
    rw [polynomialFunctions_coe] at hf
    obtain ⟨p,rfl⟩ := hf
    exact hPoly p
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g : C(Icc a b, ℝ) := ⟨f,f.continuous⟩
  have hg : g ∈ closure (A : Set C(Icc a b, ℝ)) :=
    ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A
      (polynomialFunctions_separatesPoints (Icc a b)) g
  exact (closure_minimal hSub hC hg : g ∈ S)

end NHBandPoisson
