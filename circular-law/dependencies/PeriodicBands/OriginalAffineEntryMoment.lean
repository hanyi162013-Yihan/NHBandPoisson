module

public import PeriodicBands.OriginalShiftedEnergy

/-! # Exact original shifted second moments, without higher moments or density assumptions -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

theorem complex_affine_real_square (c x : ℝ) (d : ℂ) :
    ‖((c * x : ℝ) : ℂ) + d‖ ^ 2 = c ^ 2 * x ^ 2 + (2 * c * d.re) * x + ‖d‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_add]
  ring

theorem original_real_affine_square_moment (L : RealEntryLaw) (c : ℝ) (d : ℂ) :
    Integrable (fun x : ℝ => ‖((c * x : ℝ) : ℂ) + d‖ ^ 2) L.law ∧
      (∫ x : ℝ, ‖((c * x : ℝ) : ℂ) + d‖ ^ 2 ∂L.law) = c ^ 2 + ‖d‖ ^ 2 := by
  have hQ := L.square_integrable.const_mul (c ^ 2)
  have hLin := L.integrable.const_mul (2 * c * d.re)
  have hQL : Integrable (fun x : ℝ => c ^ 2 * x ^ 2 + (2 * c * d.re) * x) L.law := by
    convert hQ.add hLin using 1 <;> ext x <;> rfl
  have hPoly : Integrable (fun x : ℝ => c ^ 2 * x ^ 2 + (2 * c * d.re) * x + ‖d‖ ^ 2) L.law := by
    convert hQL.add (integrable_const (‖d‖ ^ 2)) using 1 <;> ext x <;> rfl
  refine ⟨?_, ?_⟩
  · simpa only [complex_affine_real_square] using hPoly
  · simp only [complex_affine_real_square]
    rw [integral_add hQL (integrable_const _), integral_add hQ hLin,
      integral_const_mul, integral_const_mul, L.variance, L.centered, mul_one, mul_zero, add_zero,
      integral_const, probReal_univ, one_smul]

theorem original_shifted_entry_second_moment {m w : ℕ}
    (laws : Fin m → Fin w → RealEntryLaw) (θ : Fin m → Fin w → ℝ)
    (D : Matrix (Fin m) (Fin w) ℂ) (i : Fin m) (j : Fin w) :
    (∫ x, ‖(originalRectangularNoise θ x + D) i j‖ ^ 2
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) = θ i j ^ 2 / w + ‖D i j‖ ^ 2 := by
  let c := θ i j / Real.sqrt (w : ℝ)
  let g := fun t : ℝ => ‖((c * t : ℝ) : ℂ) + D i j‖ ^ 2
  have hMP := (measurePreserving_eval (fun j => (laws i j).law) j).comp
    (measurePreserving_eval (fun i => Measure.pi (fun j => (laws i j).law)) i)
  have hComp := integral_comp_measurePreserving hMP (g := g) (by fun_prop)
  have hEntry (x : Fin m → Fin w → ℝ) : ‖(originalRectangularNoise θ x + D) i j‖ ^ 2 = g (x i j) := by
    have hR : θ i j * x i j / Real.sqrt (w : ℝ) = c * x i j := by dsimp only [c]; ring
    simp only [originalRectangularNoise, Matrix.add_apply, g, hR]
  calc
    _ = ∫ x, g (x i j) ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law)) :=
      integral_congr_ae (ae_of_all _ hEntry)
    _ = ∫ t, g t ∂(laws i j).law := hComp
    _ = c ^ 2 + ‖D i j‖ ^ 2 := (original_real_affine_square_moment (laws i j) c (D i j)).2
    _ = _ := by dsimp only [c]; rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg w)]

theorem original_shifted_energy_exact_mean {m w : ℕ}
    (laws : Fin m → Fin w → RealEntryLaw) (θ : Fin m → Fin w → ℝ) (D : Matrix (Fin m) (Fin w) ℂ) :
    (∫ x, (∑ i, ∑ j, ‖(originalRectangularNoise θ x + D) i j‖ ^ 2)
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) =
        (∑ i, ∑ j, θ i j ^ 2 / w) + (∑ i, ∑ j, ‖D i j‖ ^ 2) := by
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => original_shifted_entry_square_integrable laws θ D i j))]
  simp_rw [integral_finsetSum _ (fun j _ => original_shifted_entry_square_integrable laws θ D _ j)]
  simp only [original_shifted_entry_second_moment, Finset.sum_add_distrib]

end PeriodicBands
