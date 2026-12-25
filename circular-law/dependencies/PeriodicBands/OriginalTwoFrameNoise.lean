module

public import PeriodicBands.TestedRectangleSampling
public import PeriodicBands.TwoFrameFreshDeformation
public import PeriodicBands.AmbientBlockNormalization

/-! # Exact original noise readouts for the two-frame fresh-square argument -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators ComplexOrder
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

theorem offTestedRectangle_original_noise {n m r : ℕ} (θ x : Fin n → Fin m → ℝ)
    (I : Fin r ↪o Fin n) (J : Fin r ↪o Fin m) :
    offTestedRectangle (originalRectangularNoise θ x) I J = originalRectangularNoise θ (offTestedRectangle x I J) := by
  ext i j
  by_cases h : i ∈ testedColumnSupport I ∧ j ∈ testedColumnSupport J <;>
    simp [offTestedRectangle, originalRectangularNoise, h]

theorem original_noise_off_rectangle_readout {n m r : ℕ} (θ x : Fin n → Fin m → ℝ)
    (I : Fin r ↪o Fin n) (J : Fin r ↪o Fin m) :
    offTestedRectangle (originalRectangularNoise θ x) I J =
      originalRectangularNoise θ (assembleTestedRectangle I J (splitTestedRectangle I J x).1 0) := by
  rw [offTestedRectangle_original_noise, offTestedRectangle_eq_assembled_outside]

theorem original_noise_tested_rectangle_normalization {n m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (θ x : Fin n → Fin m → ℝ) (I : Fin r ↪o Fin n) (J : Fin r ↪o Fin m) :
    (originalRectangularNoise θ x).submatrix I J =
      originalRectangularNoise (ambientSquareWeights m r (fun i j => θ (I i) (J j)))
        (fun i j => x (I i) (J j)) := by
  rw [original_noise_ambient_normalization hr hm]
  rfl

theorem originalRectangularNoise_continuous {n m : ℕ} (θ : Fin n → Fin m → ℝ) :
    Continuous (originalRectangularNoise θ) := by
  unfold originalRectangularNoise
  fun_prop

theorem assembled_outside_rectangle_measurable {Ω : Type*} [MeasurableSpace Ω] [Zero Ω] {n m r : ℕ}
    (I : Fin r ↪o Fin n) (J : Fin r ↪o Fin m) :
    Measurable (fun outside : TestedRectangleOutside Ω n m r => assembleTestedRectangle I J outside 0) :=
  (assembleTestedRectangle_measurable I J).comp (measurable_id.prodMk measurable_const)

theorem twoFrameFreshDeformation_continuous {n m r : ℕ}
    (L : Matrix (Fin n) (Fin r) ℂ) (Q : Matrix (Fin m) (Fin r) ℂ) (D : Matrix (Fin r) (Fin r) ℂ)
    (I : Fin r ↪o Fin n) (J : Fin r ↪o Fin m) :
    Continuous (fun Zoff : Matrix (Fin n) (Fin m) ℂ => twoFrameFreshDeformation L Q D Zoff I J) := by
  unfold twoFrameFreshDeformation twoFrameOutsideDeformation
  fun_prop

theorem two_frame_original_outside_deformation_measurable {n m r : ℕ}
    (L : Matrix (Fin n) (Fin r) ℂ) (Q : Matrix (Fin m) (Fin r) ℂ) (D : Matrix (Fin r) (Fin r) ℂ)
    (θ : Fin n → Fin m → ℝ) (I : Fin r ↪o Fin n) (J : Fin r ↪o Fin m) :
    Measurable (fun outside : TestedRectangleOutside ℝ n m r => twoFrameFreshDeformation L Q D
      (originalRectangularNoise θ (assembleTestedRectangle I J outside 0)) I J) :=
  (twoFrameFreshDeformation_continuous L Q D I J).measurable.comp
    ((originalRectangularNoise_continuous θ).measurable.comp (assembled_outside_rectangle_measurable I J))

end PeriodicBands
