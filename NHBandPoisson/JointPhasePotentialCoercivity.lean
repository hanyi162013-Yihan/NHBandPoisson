module

public import NHBandPoisson.JointPathAmplitudeNorm
public import NHBandPoisson.MatrixSquareMassProducts

/-! The positive vertex penalty and the edge-map lower bound control
the squared norm of the full amplitude vector, including its shift. -/

@[expose] public section

namespace NHBandPoisson

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem jointPhaseQuadratic_lower (Y P : H) {a b K vertex : ℝ} {z : ℂ}
    (ha : 0≤a) (hb : 0≤b) (hK : 0≤K)
    (hY : a≤‖Y‖) (hP : ‖P‖≤b) (hz : ‖z‖≤1) (hV : K*b^2≤vertex) :
    min (3/2) (K/3)*(a^2+b^2)≤3*‖Y+z • P‖^2+vertex := by
  let L := ‖Y+z • P‖
  let c := min (3/2) (K/3)
  have hL : 0≤L := norm_nonneg _
  have hc : 0≤c := by dsimp [c]; positivity
  have hp : ‖z • P‖≤b := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg P) hz).trans hP
  have hA : a≤L+b := by
    have hEq : Y=(Y+z • P)-z • P := by abel
    exact hY.trans (hEq ▸ (norm_sub_le (Y+z • P) (z • P)).trans (add_le_add le_rfl hp))
  have hSq : a^2+b^2≤2*L^2+3*b^2 := by
    have h₁ := pow_le_pow_left₀ ha hA 2
    linarith only [h₁,sq_nonneg (L-b)]
  have hc₁ : c≤3/2 := min_le_left _ _
  have hc₂ : c≤K/3 := min_le_right _ _
  have h₁ := mul_le_mul_of_nonneg_right hc₁ (sq_nonneg L)
  have h₂ := mul_le_mul_of_nonneg_right hc₂ (sq_nonneg b)
  change c*(a^2+b^2)≤3*L^2+vertex
  exact (mul_le_mul_of_nonneg_left hSq hc).trans (by linarith)

theorem jointPhaseQuadratic_upper (Y P : H) {a b K vertex : ℝ} {z : ℂ}
    (hY : ‖Y‖^2≤a) (hb : 0≤b) (hP : ‖P‖≤b) (hz : ‖z‖≤1) (hV : vertex≤K*b^2) :
    3*‖Y+z • P‖^2+vertex≤6*a+(6+K)*b^2 := by
  have hp : ‖z • P‖≤b := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg P) hz).trans hP
  have hUp : ‖Y+z • P‖≤‖Y‖+b := (norm_add_le _ _).trans (add_le_add le_rfl hp)
  have hSq := pow_le_pow_left₀ (norm_nonneg (Y+z • P)) hUp 2
  linarith only [hSq,sq_nonneg (‖Y‖-b),hY,hV]

open scoped Matrix.Norms.Frobenius in
theorem jointPathAmplitudeExpansion_quadratic_bounds {n : ℕ} (u t : Fin (n+1) → ℝ)
    (hu : ∀ i, 0<u i) (ht : ∀ i, 0<t i) {C K₀ K₁ b vertex : ℝ}
    (hRight : ∀ e : Fin n, t e.succ/t e.castSucc≤C ∧ t e.castSucc/t e.succ≤C)
    (y : Fin n → ℂ) (P : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) {z : ℂ}
    (hz : ‖z‖≤1) (hb : 0≤b) (hP : ‖P‖≤b) (hK : 0≤K₀)
    (hV₀ : K₀*b^2≤vertex) (hV₁ : vertex≤K₁*b^2) :
    let a := ∑ e, ‖y e‖^2
    let Q := 3*‖pathAmplitudeExpansion u t y+z • P‖^2+vertex
    min (3/2) (K₀/3)*(a+b^2)≤Q ∧ Q≤6*(1+4*C)*a+(6+K₁)*b^2 := by
  let Y := pathAmplitudeExpansion u t y
  let a := ∑ e, ‖y e‖^2
  have ha : 0≤a := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  obtain ⟨hL,hU⟩ := pathAmplitudeExpansion_sq_frobenius_bounds u t hu ht hRight y
  have hNorm : ‖Y‖^2=∑ i, ∑ j, ‖Y i j‖^2 := by
    rw [frobenius_norm_sq_eq_matrixSquareMass,matrixSquareMass,Finset.sum_comm]
  rw [← hNorm] at hL hU
  have hA : Real.sqrt a≤‖Y‖ := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp
    rw [Real.sq_sqrt ha]
    exact hL
  constructor
  · have h := jointPhaseQuadratic_lower Y P (Real.sqrt_nonneg a) hb hK hA hP hz hV₀
    rwa [Real.sq_sqrt ha] at h
  · have h := jointPhaseQuadratic_upper Y P hU hb hP hz hV₁
    simpa only [mul_assoc] using h

end NHBandPoisson
