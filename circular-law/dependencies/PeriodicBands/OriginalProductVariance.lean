module

public import PeriodicBands.FiniteProductSquareConcentration
public import PeriodicBands.RealEntryCoupling

/-! # Coordinate Lipschitz observables of the actual original product law

The proof needs only finite second moments. Each resampling pair has mean
square at most four; future averaging and centered square iteration add the
coordinate costs. This is the independent-coordinate estimate for C.12.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

theorem original_product_coordinate_resampling_square {N : ℕ} (laws : Fin N → RealEntryLaw)
    {F : (Fin N → ℝ) → ℝ} (hF : Measurable F) (i : Fin N) (x : Fin N → ℝ)
    {b : ℝ} (hb : 0 ≤ b)
    (hLip : ∀ u v : ℝ, |F (Function.update x i u) - F (Function.update x i v)| ≤ b * |u - v|) :
    Integrable (fun p : ℝ × ℝ => (F (Function.update x i p.1) - F (Function.update x i p.2)) ^ 2)
      ((laws i).law.prod (laws i).law) ∧
      (∫ p : ℝ × ℝ, (F (Function.update x i p.1) - F (Function.update x i p.2)) ^ 2
        ∂(laws i).law.prod (laws i).law) ≤ 4 * b ^ 2 := by
  let C := independentRealEntryCoupling (laws i) (laws i)
  have hPoint (p : ℝ × ℝ) : (F (Function.update x i p.1) - F (Function.update x i p.2)) ^ 2 ≤
      b ^ 2 * (p.2 - p.1) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hLip p.2 p.1) 2
    rw [sq_abs, mul_pow, sq_abs] at h
    convert h using 1 <;> ring
  have hMeas : Measurable (fun p : ℝ × ℝ => (F (Function.update x i p.1) - F (Function.update x i p.2)) ^ 2) :=
    ((hF.comp ((coordinateResampling_measurable i).comp (measurable_const.prodMk measurable_fst))).sub
      (hF.comp ((coordinateResampling_measurable i).comp (measurable_const.prodMk measurable_snd)))).pow_const 2
  have hBound := C.difference_square_integrable.const_mul (b ^ 2)
  have hInt := hBound.mono_nonneg hMeas.aestronglyMeasurable
    (ae_of_all C.joint (fun p => sq_nonneg _)) (ae_of_all C.joint hPoint)
  refine ⟨hInt, ?_⟩
  have h := integral_mono hInt hBound hPoint
  rw [integral_const_mul] at h
  have hC := mul_le_mul_of_nonneg_left C.meanSquare_le_four (sq_nonneg b)
  exact (h.trans hC).trans_eq (by ring)

theorem original_product_centered_square_of_coordinate_lipschitz {N : ℕ}
    (laws : Fin N → RealEntryLaw) {F : (Fin N → ℝ) → ℝ} (hF : Measurable F)
    (hFib : ∀ k x, Integrable (fun y => F (fixedPrefix k x y)) (Measure.pi (fun i => (laws i).law)))
    (b : ℕ → ℝ) (hb : ∀ k < N, 0 ≤ b k)
    (hLip : ∀ (i : Fin N) (x : Fin N → ℝ) (u v : ℝ),
      |F (Function.update x i u) - F (Function.update x i v)| ≤ b i.val * |u - v|) :
    Integrable (fun x => (F x - ∫ y, F y ∂Measure.pi (fun i => (laws i).law)) ^ 2)
      (Measure.pi (fun i => (laws i).law)) ∧
      (∫ x, (F x - ∫ y, F y ∂Measure.pi (fun i => (laws i).law)) ^ 2
        ∂Measure.pi (fun i => (laws i).law)) ≤ ∑ k ∈ Finset.range N, 4 * b k ^ 2 := by
  apply finite_product_centered_square_of_resampling (fun i => (laws i).law) hF hFib
    (fun k => 4 * b k ^ 2) (fun k hk => by positivity)
  intro i x
  exact original_product_coordinate_resampling_square laws hF i x (hb i.val i.isLt) (hLip i x)

theorem original_product_variance_of_coordinate_lipschitz {N : ℕ}
    (laws : Fin N → RealEntryLaw) {F : (Fin N → ℝ) → ℝ} (hF : Measurable F)
    (hFib : ∀ k x, Integrable (fun y => F (fixedPrefix k x y)) (Measure.pi (fun i => (laws i).law)))
    (b : ℕ → ℝ) (hb : ∀ k < N, 0 ≤ b k)
    (hLip : ∀ (i : Fin N) (x : Fin N → ℝ) (u v : ℝ),
      |F (Function.update x i u) - F (Function.update x i v)| ≤ b i.val * |u - v|) :
    variance F (Measure.pi (fun i => (laws i).law)) ≤ ∑ k ∈ Finset.range N, 4 * b k ^ 2 := by
  rw [variance_eq_integral hF.aemeasurable]
  exact (original_product_centered_square_of_coordinate_lipschitz laws hF hFib b hb hLip).2

end PeriodicBands
