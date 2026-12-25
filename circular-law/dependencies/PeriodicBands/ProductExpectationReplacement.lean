module

public import EllipticLaw.Appendix.ProductCouplingTransport

/-! # Replace independent coordinates using signed expectation cancellation

The local input is the difference of the two scalar expectations. Taylor
moment matching is therefore preserved when outside coordinates are
integrated, before taking the absolute value.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

theorem finite_product_expectation_replacement
    {N : ℕ} {E X : Fin N → Type*} [∀ i, MeasurableSpace (E i)] [∀ i, MeasurableSpace (X i)]
    (μ : (i : Fin N) → Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (L R : (i : Fin N) → E i → X i) (hL : ∀ i, Measurable (L i)) (hR : ∀ i, Measurable (R i))
    {F : ((i : Fin N) → X i) → ℝ} (hF : Measurable F)
    (hPrefix : ∀ k, Integrable (fun x => F (coupledPrefix L R k x)) (Measure.pi μ))
    (b : ℕ → ℝ)
    (hStep : ∀ (i : Fin N) (x : (j : Fin N) → X j),
      Integrable (fun y => F (Function.update x i (R i y))) (μ i) ∧
      Integrable (fun y => F (Function.update x i (L i y))) (μ i) ∧
      |(∫ y, F (Function.update x i (R i y)) ∂μ i) -
        (∫ y, F (Function.update x i (L i y)) ∂μ i)| ≤ b i.val) :
    |(∫ x, F (fun i => R i (x i)) ∂Measure.pi μ) -
      (∫ x, F (fun i => L i (x i)) ∂Measure.pi μ)| ≤ ∑ k ∈ Finset.range N, b k := by
  let H := fun k x => F (coupledPrefix L R k x)
  have hHm (k : ℕ) : Measurable (H k) := hF.comp (coupledPrefix_measurable L R hL hR k)
  have hLocal (i : Fin N) :
      |(∫ x, H (i.val + 1) x ∂Measure.pi μ) - (∫ x, H i.val x ∂Measure.pi μ)| ≤ b i.val := by
    let D := fun x => H (i.val + 1) x - H i.val x
    have hDi : Integrable D (Measure.pi μ) := (hPrefix (i.val + 1)).sub (hPrefix i.val)
    have hDm : Measurable D := (hHm (i.val + 1)).sub (hHm i.val)
    have hMP := coordinateResampling_measurePreserving μ i
    have hJi := hMP.integrable_comp_of_integrable hDi
    have hEval (x : (j : Fin N) → E j) (y : E i) : D (Function.update x i y) =
        F (Function.update (coupledPrefix L R i.val x) i (R i y)) -
          F (Function.update (coupledPrefix L R i.val x) i (L i y)) := by
      simp only [D, H, (coupledPrefix_update_step L R x i y).1, (coupledPrefix_update_step L R x i y).2]
    have hInner (x : (j : Fin N) → E j) : |∫ y, D (Function.update x i y) ∂μ i| ≤ b i.val := by
      simp_rw [hEval]
      rw [integral_sub (hStep i (coupledPrefix L R i.val x)).1 (hStep i (coupledPrefix L R i.val x)).2.1]
      exact (hStep i (coupledPrefix L R i.val x)).2.2
    have hEq : (∫ x, D x ∂Measure.pi μ) = ∫ x, (∫ y, D (Function.update x i y) ∂μ i) ∂Measure.pi μ := by
      calc
        _ = ∫ p, D (Function.update p.1 i p.2) ∂(Measure.pi μ).prod (μ i) :=
          (integral_comp_measurePreserving hMP hDm.aestronglyMeasurable).symm
        _ = _ := integral_prod _ hJi
    rw [← integral_sub (hPrefix (i.val + 1)) (hPrefix i.val)]
    change |∫ x, D x ∂Measure.pi μ| ≤ b i.val
    rw [hEq]
    have hNorm : |∫ x, (∫ y, D (Function.update x i y) ∂μ i) ∂Measure.pi μ| ≤
        ∫ x, |∫ y, D (Function.update x i y) ∂μ i| ∂Measure.pi μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun x => ∫ y, D (Function.update x i y) ∂μ i)
    have hBound := integral_mono hJi.integral_prod_left.abs (integrable_const (b i.val)) hInner
    have hBound' : (∫ x, |∫ y, D (Function.update x i y) ∂μ i| ∂Measure.pi μ) ≤ b i.val := by
      simpa only [Function.comp_def, integral_const, probReal_univ, one_smul] using hBound
    exact hNorm.trans hBound'
  have hTel : |(∫ x, H N x ∂Measure.pi μ) - (∫ x, H 0 x ∂Measure.pi μ)| ≤
      ∑ k ∈ Finset.range N, |(∫ x, H (k + 1) x ∂Measure.pi μ) - (∫ x, H k x ∂Measure.pi μ)| := by
    simpa only [Real.dist_eq, abs_sub_comm] using dist_le_range_sum_dist (fun k => ∫ x, H k x ∂Measure.pi μ) N
  have hSum : (∑ k ∈ Finset.range N, |(∫ x, H (k + 1) x ∂Measure.pi μ) -
      (∫ x, H k x ∂Measure.pi μ)|) ≤ ∑ k ∈ Finset.range N, b k := by
    apply Finset.sum_le_sum
    intro k hk
    exact hLocal ⟨k, Finset.mem_range.mp hk⟩
  simpa only [H, coupledPrefix_all, coupledPrefix_zero] using hTel.trans hSum

end PeriodicBands
