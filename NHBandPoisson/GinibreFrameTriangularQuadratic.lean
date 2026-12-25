module

public import NHBandPoisson.GinibreQuadraticMatrixControl
public import NHBandPoisson.GinibreClosedFrameIncrementBounds
public import NHBandPoisson.GinibreMatrixExponentialTaylor
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! A second-order expansion of the actual triangular frame chart,
including its inverse, with a uniform cubic bound. -/

@[expose] public noncomputable section

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => Fin (k+1)
local notation "M" => Matrix I I ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)

private theorem norm_real_exp_sub_quadratic_le {a : ℝ} (ha : ‖a‖≤1) :
    ‖Real.exp a-1-a-a^2/2‖≤4*‖a‖^3 := by
  have h := norm_ginibreExp_sub_cubic_le a ha
  rw [← Real.exp_eq_exp_ℝ] at h
  simp only [smul_eq_mul] at h
  have hSplit : Real.exp a-1-a-a^2/2 =
      (Real.exp a-(1+a+(1/2)*a^2+(1/6)*a^3))+(1/6)*a^3 := by ring
  rw [hSplit]
  refine (norm_add_le _ _).trans ((add_le_add h le_rfl).trans ?_)
  rw [norm_mul,norm_pow]
  norm_num [Real.norm_of_nonneg]
  have h₀ : 0≤‖a‖^3 := by positivity
  have h₁ : ‖a‖^4≤‖a‖^3 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right h₀ ha
  have h₂ := mul_le_mul_of_nonneg_left h₁ (Real.exp_nonneg 1)
  have h₃ := mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le h₀
  simp only [Real.norm_eq_abs] at h₀ h₂ h₃
  nlinarith only [h₀,h₂,h₃]

def ginibreFrameQuadraticPart (x : X) : M :=
  let N := ginibreFrameShear x
  let E := Matrix.diagonal (fun i ↦ Complex.ofReal (x.1 i/2))
  N^2+N*E+(1/2:ℂ) • E^2

set_option maxHeartbeats 9500000 in
theorem ginibreFrameTriangular_quadratic (x : X) {r : ℝ} (hr : 0≤r) (hr₁ : r≤1/6)
    (hN : ‖ginibreFrameShear x‖≤r) (ha : ∀ i, |x.1 i/2|≤r) :
    GinibreQuadraticMatrixControl r 2600 (ginibreFrameTriangular x) 1
      (ginibreFrameLinearPart x) (ginibreFrameQuadraticPart x) := by
  let N := ginibreFrameShear x
  let a (i : I) := x.1 i/2
  let E := Matrix.diagonal (fun i ↦ Complex.ofReal (a i))
  let D := ginibreFrameDiagonal x
  have hOne : r≤1 := hr₁.trans (by norm_num)
  have hE : ‖E‖≤r := by
    dsimp only [E]
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hr).mpr fun i ↦ by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact ha i
  have hD : GinibreQuadraticMatrixControl r 4 D 1 E ((1/2:ℂ) • E^2) := by
    refine ⟨by norm_num,by rw [norm_one]; norm_num,hE.trans ?_,?_,?_⟩
    · linarith only [hr]
    · rw [norm_smul]
      have h := (norm_pow_le E 2).trans (pow_le_pow_left₀ (norm_nonneg _) hE 2)
      refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans ?_
      norm_num [norm_div]
      nlinarith only [sq_nonneg r]
    · have hDiag : D-1-E-(1/2:ℂ) • E^2 = Matrix.diagonal (fun i ↦
          Complex.ofReal (Real.exp (a i)-1-a i-(a i)^2/2)) := by
        unfold D E ginibreFrameDiagonal
        rw [pow_two,Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases h : i=j
        · subst j
          simp only [Matrix.sub_apply,Matrix.diagonal_apply_eq,Matrix.one_apply_eq,Matrix.smul_apply,
            smul_eq_mul,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_pow,
            Complex.ofReal_ofNat,a]
          ring
        · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
      rw [hDiag,Matrix.l2_opNorm_diagonal]
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      rw [Complex.norm_real]
      have hi : ‖a i‖≤r := by rw [Real.norm_eq_abs]; exact ha i
      exact (norm_real_exp_sub_quadratic_le (hi.trans hOne)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hi 3) (by norm_num))
  have hShear : GinibreQuadraticMatrixControl r 1 ((1:M)-N) 1 (-N) 0 := by
    refine ⟨zero_le_one,by simp,?_,by simpa using sq_nonneg r,?_⟩
    · simpa only [norm_neg,one_mul] using hN
    · rw [show (1:M)-N-1-(-N)-0=0 by abel,norm_zero,one_mul]
      positivity
  have hInv : GinibreQuadraticMatrixControl r 65 ((1:M)-N)⁻¹ 1 N (N^2) := by
    have h := hShear.inv_one hr hOne (by linarith only [hr₁])
    simpa only [show (1:ℝ)+1+9*1^2+54*1^3=65 by norm_num,neg_neg,neg_sq,sub_zero] using h
  have h := hInv.mul hD hr hOne
  have hQuad : ((1/2:ℂ) • E^2)+N*E+N^2=ginibreFrameQuadraticPart x := by
    unfold ginibreFrameQuadraticPart N E a
    abel
  simpa only [one_mul,mul_one,show (10:ℝ)*65*4=2600 by norm_num,add_comm E N,hQuad,
    ginibreFrameTriangular,ginibreFrameLinearPart,N,E,D,a] using h

theorem ginibreFrameTriangular_quadratic_of_size (x : X) {r : ℝ}
    (hr : 0≤r) (hr₁ : r≤1/6) (hx : ginibreFrameCoordinateSize x≤r) :
    GinibreQuadraticMatrixControl r 2600 (ginibreFrameTriangular x) 1
      (ginibreFrameLinearPart x) (ginibreFrameQuadraticPart x) := by
  refine ginibreFrameTriangular_quadratic x hr hr₁ ((norm_ginibreFrameShear_le_size x).trans hx) ?_
  intro i
  have h := (abs_ginibreHermitianTangentComponent_le_size x (.inl i)).trans hx
  change |x.1 i|≤r at h
  rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  linarith only [h,hr]

theorem ginibreFrameTriangular_inverse_quadratic (x : X) {r : ℝ}
    (hr : 0≤r) (hr₁ : r≤1/15600) (hx : ginibreFrameCoordinateSize x≤r) :
    GinibreQuadraticMatrixControl r (1+2600+9*2600^2+54*2600^3) ((ginibreFrameTriangular x)⁻¹) 1
      (-ginibreFrameLinearPart x) ((ginibreFrameLinearPart x)^2-ginibreFrameQuadraticPart x) := by
  have h := ginibreFrameTriangular_quadratic_of_size x hr (hr₁.trans (by norm_num)) hx
  exact h.inv_one hr (hr₁.trans (by norm_num)) (by linarith only [hr₁])

end NHBandPoisson
