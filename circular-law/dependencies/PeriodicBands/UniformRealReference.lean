module

public import PeriodicBands.OriginalHybridEntryLaw
public import EllipticLaw.Appendix.NormalizedCubeSumConcentration

/-! # A fixed bounded independent reference law with an actual cube sampling map

The reference is uniform on [-sqrt(3),sqrt(3)]. Its centered variance-one law,
independent original array, and Euclidean cube realization are all explicit.
No symmetry of the variance profile is imposed.
-/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

def uniformRealEntryLaw : RealEntryLaw where
  law := uniformInterval (Real.sqrt 3)
  probability := uniformInterval_probability sqrt_three_pos
  memLp := uniformInterval_memLp sqrt_three_pos 2
  centered := uniformInterval_first_moment sqrt_three_pos
  variance := by rw [uniformInterval_second_moment sqrt_three_pos, Real.sq_sqrt (by norm_num)]; norm_num

theorem uniformRealEntryLaw_bounded :
    ∀ᵐ x ∂uniformRealEntryLaw.law, |x| ≤ Real.sqrt 3 := uniformInterval_ae_abs_le _

theorem standardizedCube_ofLp_measurePreserving (d : ℕ) :
    MeasurePreserving (WithLp.ofLp : Coordinates d → (Fin d → ℝ))
      (standardizedCube d) (Measure.pi (fun _ => uniformRealEntryLaw.law)) := by
  refine ⟨(PiLp.volume_preserving_ofLp (Fin d)).measurable, ?_⟩
  exact uniformCube_ofLp_map d sqrt_three_pos

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def uniformOriginalLabels (e : Fin (Fintype.card (ι × ι)) ≃ ι × ι)
    (x : Coordinates (Fintype.card (ι × ι))) : ι × ι → ℝ := fun p => x (e.symm p)

theorem uniformOriginalLabels_measurePreserving (e : Fin (Fintype.card (ι × ι)) ≃ ι × ι) :
    MeasurePreserving (uniformOriginalLabels e) (standardizedCube (Fintype.card (ι × ι)))
      (originalFlatEntryMeasure (fun _ => uniformRealEntryLaw)) := by
  exact (orderedOriginalLabels_measurePreserving (fun _ => uniformRealEntryLaw) e).comp
    (standardizedCube_ofLp_measurePreserving _)

def uniformProfileLinear (S : Matrix ι ι ℝ) (e : Fin (Fintype.card (ι × ι)) ≃ ι × ι) :
    Coordinates (Fintype.card (ι × ι)) →ₗ[ℝ] Matrix ι ι ℂ where
  toFun x := varianceProfileMatrix S 0 (uniformOriginalLabels e x)
  map_add' x y := by
    ext i j
    simp only [Matrix.add_apply, varianceProfileMatrix, Matrix.zero_apply, add_zero, uniformOriginalLabels,
      PiLp.add_apply, Complex.ofReal_add]
    push_cast
    ring
  map_smul' a x := by
    ext i j
    simp only [varianceProfileMatrix, Matrix.zero_apply, add_zero, uniformOriginalLabels,
      PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Complex.real_smul]
    push_cast
    ring

theorem uniform_profile_energy_bound (S : Matrix ι ι ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (e : Fin (Fintype.card (ι × ι)) ≃ ι × ι) {ε : ℝ} (hMax : ∀ i j, S i j ≤ ε)
    (x : Coordinates (Fintype.card (ι × ι))) :
    matrixFrobeniusSq (uniformProfileLinear S e x) ≤ ε * ‖x‖ ^ 2 := by
  have hEach (i j : ι) : ‖uniformProfileLinear S e x i j‖ ^ 2 =
      S i j * (x (e.symm (i, j))) ^ 2 := by
    simp only [uniformProfileLinear, LinearMap.coe_mk, AddHom.coe_mk, varianceProfileMatrix,
      uniformOriginalLabels, Matrix.zero_apply, add_zero, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, mul_pow, Real.sq_sqrt (hS i j)]
  unfold matrixFrobeniusSq
  simp_rw [hEach]
  calc
    _ ≤ ∑ i, ∑ j, ε * (x (e.symm (i, j))) ^ 2 :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_right (hMax i j) (sq_nonneg _)))
    _ = ε * ∑ p : ι × ι, (x (e.symm p)) ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.mul_sum]
    _ = ε * ∑ k : Fin (Fintype.card (ι × ι)), (x k) ^ 2 := by
      rw [e.symm.sum_comp (fun k => (x k) ^ 2)]
    _ = _ := by rw [EuclideanSpace.real_norm_sq_eq]

theorem uniform_profile_contDiff (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ)
    (e : Fin (Fintype.card (ι × ι)) ≃ ι × ι) (r : ℕ) :
    ContDiff ℝ r (fun x : Coordinates (Fintype.card (ι × ι)) =>
      uniformProfileLinear S e x + D) :=
  (uniformProfileLinear S e).toContinuousLinearMap.contDiff.add contDiff_const

end PeriodicBands
