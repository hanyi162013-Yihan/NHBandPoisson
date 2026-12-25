module

public import PeriodicBands.ComplexPhysicalRow
public import PeriodicBands.OriginalRowArrayLaw
public import PeriodicBands.RectangularOperatorEnergy

/-! # The exact finite-second-moment complex noise cutoff at a polynomial operator scale -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticLaw.Section4
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def complexRectangularNoise {m w : ℕ} (θ x : Fin m → Fin w → ℂ) : Matrix (Fin m) (Fin w) ℂ :=
  fun i j => θ i j * x i j / (Real.sqrt (w : ℝ) : ℂ)

theorem complex_physical_matrix_eq_noise_add {m w : ℕ} (hw : 0 < w)
    (θ D x : Matrix (Fin m) (Fin w) ℂ) :
    complexPhysicalMatrix (w : ℝ) θ D x = complexRectangularNoise θ x + D := by
  ext i j
  exact complex_physical_row_apply (by exact_mod_cast hw) (θ i) (D i) (x i) j

theorem complex_rectangular_noise_continuous {m w : ℕ} (θ : Matrix (Fin m) (Fin w) ℂ) :
    Continuous (complexRectangularNoise θ) := by
  unfold complexRectangularNoise
  fun_prop

theorem complex_noise_entry_square_integrable {m w : ℕ}
    (laws : Fin m → Fin w → CenteredUnitLaw) (θ : Fin m → Fin w → ℂ) (i : Fin m) (j : Fin w) :
    Integrable (fun x => ‖complexRectangularNoise θ x i j‖ ^ 2)
      (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) := by
  have hMP := (measurePreserving_eval (fun j => (laws i j).law) j).comp
    (measurePreserving_eval (fun i => Measure.pi (fun j => (laws i j).law)) i)
  have h := hMP.integrable_comp_of_integrable (laws i j).square_integrable
  have hScaled := h.const_mul (‖θ i j‖ ^ 2 / (w : ℝ))
  simpa only [complexRectangularNoise, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg w), Function.comp_def, Function.eval, div_mul_eq_mul_div] using hScaled

theorem complex_noise_entry_second_moment {m w : ℕ}
    (laws : Fin m → Fin w → CenteredUnitLaw) (θ : Fin m → Fin w → ℂ) (i : Fin m) (j : Fin w) :
    (∫ x, ‖complexRectangularNoise θ x i j‖ ^ 2
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) = ‖θ i j‖ ^ 2 / w := by
  have hMP := (measurePreserving_eval (fun j => (laws i j).law) j).comp
    (measurePreserving_eval (fun i => Measure.pi (fun j => (laws i j).law)) i)
  have h := EllipticLaw.integral_comp_measurePreserving hMP (g := fun x : ℂ => ‖x‖ ^ 2) (by fun_prop)
  simp only [Function.comp_def, Function.eval] at h
  simp only [complexRectangularNoise, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg w)]
  rw [integral_div, integral_const_mul, h, (laws i j).variance, mul_one]

theorem complex_noise_energy_expectation {m w : ℕ}
    (laws : Fin m → Fin w → CenteredUnitLaw) (θ : Fin m → Fin w → ℂ) :
    (∫ x, (∑ i, ∑ j, ‖complexRectangularNoise θ x i j‖ ^ 2)
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) = ∑ i, ∑ j, ‖θ i j‖ ^ 2 / w := by
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => complex_noise_entry_square_integrable laws θ i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => complex_noise_entry_square_integrable laws θ i j)]
  simp only [complex_noise_entry_second_moment]

theorem complex_noise_energy_expectation_bound {m w : ℕ} (hw : 0 < w)
    (laws : Fin m → Fin w → CenteredUnitLaw) (θ : Fin m → Fin w → ℂ)
    {B : ℝ} (hθ : ∀ i j, ‖θ i j‖ ^ 2 ≤ B) :
    (∫ x, (∑ i, ∑ j, ‖complexRectangularNoise θ x i j‖ ^ 2)
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) ≤ m * B := by
  rw [complex_noise_energy_expectation]
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  calc
    _ ≤ ∑ _i : Fin m, ∑ _j : Fin w, B / w :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => div_le_div_of_nonneg_right (hθ i j) hwR.le))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hwR.ne']

theorem complex_noise_polynomial_norm_cutoff {m w : ℕ} (hw : 0 < w) (hm : m ≤ w)
    (laws : Fin m → Fin w → CenteredUnitLaw) (θ : Fin m → Fin w → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hθ : ∀ i j, ‖θ i j‖ ^ 2 ≤ B) :
    (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))).real
      {x | (w : ℝ) ^ 2 < ‖complexRectangularNoise θ x‖} ≤ B / (w : ℝ) ^ 3 := by
  let ν := Measure.pi (fun i : Fin m => Measure.pi (fun j => (laws i j).law))
  let E := fun x : Fin m → Fin w → ℂ => ∑ i, ∑ j, ‖complexRectangularNoise θ x i j‖ ^ 2
  have hInt : Integrable E ν := integrable_finsetSum _
    (fun i _ => integrable_finsetSum _ (fun j _ => complex_noise_entry_square_integrable laws θ i j))
  have hMark := mul_meas_ge_le_integral_of_nonneg (ae_of_all ν (fun x =>
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _)))) hInt ((w : ℝ) ^ 4)
  have hMean : (∫ x, E x ∂ν) ≤ (w : ℝ) * B :=
    (complex_noise_energy_expectation_bound hw laws θ hθ).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hB)
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hSub : {x : Fin m → Fin w → ℂ | (w : ℝ) ^ 2 < ‖complexRectangularNoise θ x‖} ⊆
      {x | (w : ℝ) ^ 4 ≤ E x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have hOp := rectangular_l2_operator_le_sqrt_energy (complexRectangularNoise θ x)
    have hSq := pow_le_pow_left₀ (norm_nonneg _) hOp 2
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _)))] at hSq
    have hStrict := pow_lt_pow_left₀ hx (sq_nonneg (w : ℝ)) (by norm_num : (2 : ℕ) ≠ 0)
    nlinarith
  have hProb : ν.real {x | (w : ℝ) ^ 4 ≤ E x} ≤ B / (w : ℝ) ^ 3 := by
    apply (le_div_iff₀ (pow_pos hwR 3)).mpr
    have h := hMark.trans hMean
    have hCancel := (mul_le_mul_iff_of_pos_right hwR).mp
      (show (ν.real {x | (w : ℝ) ^ 4 ≤ E x} * (w : ℝ) ^ 3) * w ≤ B * w by nlinarith [h])
    exact hCancel
  exact (measureReal_mono (μ := ν) (h₂ := measure_ne_top _ _) hSub).trans hProb

end PeriodicBands
