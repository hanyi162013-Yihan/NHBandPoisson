module

public import NHBandPoisson.CrossoverSchurPinOrbitalContinuum
public import NHBandPoisson.CrossoverSchurPinBulkCoercivity
public import NHBandPoisson.CrossoverSourcePositiveDefectRelativeMass

/-! Full-plane integration of the translated pin on a collar sector.
The trace-free marks share a determinant bound at every upper pin and
every rotation. The inverse-precision factor is absorbed by a decrement
of one in width. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
local notation "U" => ComplexUnitary (Fin 2)
local notation "Y[" l "]" => (Fin l → HermitianMatrixCoordinates 2)

def crossoverSchurPinMicroScale (l W : ℕ) : ℝ := (Real.sqrt ((W:ℝ)*(l+1:ℝ)))⁻¹

def crossoverSchurPinBulkOrbitalHaarWeight (l W : ℕ) (a z : ℂ) (y : Y[l]) : ℝ≥0∞ :=
  ∫⁻ u : U, (∫⁻ v : ℂ, crossoverSourcePositiveTranslatedHaarWeight W a
    ((crossoverSchurPinMicroScale l W:ℂ) • crossoverSchurPinRotatedSource u z (-z) v) y) ∂complexUnitaryHaar (Fin 2)

theorem crossoverSchurPinMicroScale_sq {l W : ℕ} (hW : 0<W) :
    (W:ℝ)*(l+1:ℝ)*(crossoverSchurPinMicroScale l W)^2=1 := by
  have hw : 0<(W:ℝ) := by exact_mod_cast hW
  rw [crossoverSchurPinMicroScale,inv_pow,Real.sq_sqrt (by positivity),mul_inv_cancel₀ (by positivity)]

theorem crossoverSchurPinBulkOrbitalHaarWeight_le_of_envelope
    {l W : ℕ} (hW : 0<W) {δ θ : ℝ} (hθ : 0<θ) (a z : ℂ) (y : Y[l]) (g : ℝ≥0∞)
    (hBulk : ‖a‖^2≤1-δ) (hLong : (l+1:ℝ)⁻¹≤δ) :
    let ε := crossoverSchurPinMicroScale l (W+1)
    let B := |ε| * ‖z‖
    let x := crossoverSourcePositiveHaarChartBack y
    16*B^2≤δ/2 →
    (∀ C : M, C.trace=0 →
      (∃ r : ℝ, 0≤r ∧ ‖(a • (1:M)+C).det‖^2=r^Fintype.card (Fin 2) ∧ |r-‖a‖^2|≤16*B^2) →
      crossoverSourcePositiveTranslatedHaarWeight W a C y * ENNReal.ofReal
        (Real.exp ((W:ℝ)*θ*ginibreRingPhysicalSchurCost x C)) ≤ g) →
    crossoverSchurPinBulkOrbitalHaarWeight l (W+1) a z y ≤
      ENNReal.ofReal ((Real.pi/(θ/2))*Real.exp (16*B^2*((l+1:ℝ)*2))) * g := by
  intro ε B x hSmall hEnv
  let G := crossoverPositivePhysicalFrameAction x/(2*(l+1:ℝ))
  let K := 16*B^2*((l+1:ℝ)*2)
  let T (u : U) (v : ℂ) := crossoverSchurPinRotatedSource u z (-z) v
  let C (u : U) (v : ℂ) := (ε:ℂ) • T u v
  let w := ((W+1:ℕ):ℝ)
  have hw : 0<w := by dsimp only [w]; exact_mod_cast Nat.succ_pos W
  have hw' : (1:ℝ)≤W := by exact_mod_cast hW
  have hw2 : w/2≤W := by dsimp [w]; push_cast; linarith only [hw']
  let f (u : U) (v : ℂ) := ENNReal.ofReal (Real.exp (-((θ/2)*crossoverSourcePositiveFiniteCost w (T u v) x)))
  have hp (u : U) (v : ℂ) : crossoverSourcePositiveTranslatedHaarWeight w a (C u v) y ≤
      (ENNReal.ofReal (Real.exp (K-G))*g)*f u v := by
    obtain ⟨hTr,hS⟩ := crossoverSchurPinRotated_center u a z v ε
    have h₁ := crossoverPositiveTranslatedAction_absorbs_orbital x a (C u v) hBulk hSmall hLong hS
    have h₂ := hEnv (C u v) hTr hS
    let H := crossoverPositiveTranslatedAction x a (C u v)
    let P := ginibreRingPhysicalSchurCost x (C u v)
    have hP : 0≤P := ginibreRingPhysicalSchurCost_nonneg x _
    have hθP : (θ/2)*crossoverSourcePositiveFiniteCost w (T u v) x ≤ (W:ℝ)*θ*P := by
      change (θ/2)*(w*P) ≤ _
      have h := mul_le_mul_of_nonneg_right hw2 (mul_nonneg hθ.le hP)
      linarith only [h]
    have hG : G-K≤H := by simpa only [Nat.cast_one,one_add_one_eq_two] using h₁
    let hY := ∑ i, ginibreFrameHaarLogDensity (y i)
    have hE (s : ℝ) : crossoverSourcePositiveTranslatedHaarWeight s a (C u v) y =
        ENNReal.ofReal (Real.exp (hY-s*H)) := crossoverSourcePositiveTranslatedHaarWeight_eq_exp s a (C u v) y
    rw [hE] at h₂
    rw [hE]
    calc
      _ ≤ (ENNReal.ofReal (Real.exp (K-G))*(ENNReal.ofReal (Real.exp (hY-(W:ℝ)*H))*
          ENNReal.ofReal (Real.exp ((W:ℝ)*θ*P))))*f u v := by
        simp only [f,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        dsimp only [w] at *
        push_cast at hθP ⊢
        linarith only [hG,hθP]
      _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl h₂) le_rfl
  have hI := lintegral_haar_pin_crossoverSourcePositiveFiniteCost_scaled hw x z (-z) (half_pos hθ)
  change (∫⁻ u : U, ∫⁻ v : ℂ, f u v ∂volume ∂complexUnitaryHaar (Fin 2)) ≤ ENNReal.ofReal ((Real.pi/(θ/2))*Real.exp G) at hI
  by_cases hg : g = ⊤
  · rw [hg,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (mul_pos (div_pos Real.pi_pos (half_pos hθ)) (Real.exp_pos _))).ne']
    exact le_top
  have hconst : ENNReal.ofReal (Real.exp (K-G))*g ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg
  calc
    _ ≤ ∫⁻ u : U, ∫⁻ v : ℂ, (ENNReal.ofReal (Real.exp (K-G))*g)*f u v ∂volume ∂complexUnitaryHaar (Fin 2) :=
      lintegral_mono (fun u ↦ lintegral_mono (hp u))
    _ = (ENNReal.ofReal (Real.exp (K-G))*g)*(∫⁻ u : U, ∫⁻ v : ℂ, f u v ∂volume ∂complexUnitaryHaar (Fin 2)) := by
      exact (lintegral_congr (fun u ↦ lintegral_const_mul' _ (f u) hconst)).trans (lintegral_const_mul' _ _ hconst)
    _ ≤ _ := (mul_le_mul' le_rfl hI).trans_eq (by
      rw [ENNReal.ofReal_mul (div_pos Real.pi_pos (half_pos hθ)).le,
        ENNReal.ofReal_mul (div_pos Real.pi_pos (half_pos hθ)).le]
      have h : ENNReal.ofReal (Real.exp (K-G))*ENNReal.ofReal (Real.exp G) = ENNReal.ofReal (Real.exp K) := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,sub_add_cancel]
      change _ = (ENNReal.ofReal (Real.pi/(θ/2))*ENNReal.ofReal (Real.exp K))*g
      rw [← h]
      ac_rfl)

end NHBandPoisson
