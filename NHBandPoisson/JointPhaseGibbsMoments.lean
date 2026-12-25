module

public import NHBandPoisson.JointPhaseGramBounds
public import NHBandPoisson.GibbsLocalMoments

/-! Uniform local moments for the explicit interleaved phase potential,
with the polynomial degree of the prefactor as the remaining input. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {n : ℕ}

noncomputable def pathPhaseVertexMask (n : ℕ) : Finset (Fin (2*n+1)) :=
  Finset.univ.image pathPhaseVertexIndex

theorem sum_norm_pathPhaseGram_col_le (u t : Fin (n+1) → ℝ)
    (hu : ∀ i, 0<u i) (ht : ∀ i, 0<t i) {C K κ : ℝ} (hC : 0≤C) (hK : 0≤K)
    (hRight : ∀ e : Fin n, t e.succ/t e.castSucc≤C ∧ t e.castSucc/t e.succ≤C)
    {z : ℂ} (hz : ‖z‖≤1) (hPenalty : ∀ j, 0≤pathPhaseVertexPenalty t κ z j ∧ pathPhaseVertexPenalty t κ z j≤K)
    (j : Fin (2*n+1)) :
    (∑ i, ‖pathPhaseGram u t κ z i j‖)≤5*(3*(1+4*C)+K) := by
  let A := pathPhaseGram u t κ z
  have hEq (i : Fin (2*n+1)) : ‖A i j‖=‖A j i‖ := by
    have h := congrArg (fun B : Matrix (Fin (2*n+1)) (Fin (2*n+1)) ℂ ↦ B i j)
      (isHermitian_pathPhaseGram u t κ z).eq
    change star (A j i)=A i j at h
    rw [← h,norm_star]
  change (∑ i, ‖A i j‖)≤_
  simp only [hEq]
  exact sum_norm_pathPhaseGram_row_le u t hu ht hC hK hRight hz hPenalty j

theorem re_pathPhaseGram_diagonal_nonneg (u t : Fin (n+1) → ℝ) (κ : ℝ) (z : ℂ)
    (hPenalty : ∀ j, 0≤pathPhaseVertexPenalty t κ z j) (j : Fin (2*n+1)) :
    0≤(pathPhaseGram u t κ z j j).re := by
  have hP : 0≤pathPhaseIndexedPenalty t κ z j := by
    obtain ⟨i,rfl⟩ := (pathPhaseIndexEquiv n).surjective j
    rcases i with i | e
    · simpa using hPenalty i
    · simp
  unfold pathPhaseGram
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.diagonal_apply_eq,Complex.add_re,
    smul_eq_mul,Complex.re_ofReal_mul,Complex.ofReal_re]
  refine add_nonneg (mul_nonneg (by norm_num) ?_) hP
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum]
  exact Finset.sum_nonneg (fun p _ ↦ by
    rw [Complex.star_def,mul_comm (starRingEnd ℂ _) _,Complex.mul_conj]
    exact Complex.normSq_nonneg _)

theorem exists_pathPhaseGibbs_localMoment (D : ℕ) {δ C : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hC : 0≤C) :
    ∃ τ>0, ∃ K : ℝ≥0∞, K≠⊤ ∧
      ∀ n : ℕ, ∀ W : ℝ, 4/δ≤W →
      ∀ (u t : Fin (n+1) → ℝ), (∀ i, 0<u i) → (∀ i, 0<t i) →
      ∀ z : ℂ, ‖z‖≤1 →
      (∀ e : Fin n, t e.succ/t e.castSucc≤C ∧ t e.castSucc/t e.succ≤C) →
      (∀ j, 3*‖z‖^2*t j/pathProfileWindow t j≤1-δ) →
      ∀ (Φ : (Fin (2*n+1) → ℂ) → ℝ),
        (∀ g, 0≤Φ g) → Measurable Φ →
        (∀ i g, g∈phaseGibbsDomain (pathPhaseVertexMask n) →
          ∃ p : Fin (D+1) → ℂ, ∀ s∈Icc (0:ℝ) 1,
            vectorPolynomialEval p (s:ℂ)=(Φ (phaseScaleCoordinate i s g):ℂ)) →
        ∀ j : Fin (2*n+1),
          let F := phaseGibbsWeight (pathPhaseGram u t (1-2/W) z) (pathPhaseVertexMask n) (1-2/W) W Φ
          (∫⁻ g, F g*ENNReal.ofReal (Real.exp (τ*W*‖g j‖^2)))≤K*(∫⁻ g, F g) := by
  let c : ℝ := min (3/2) ((δ/2)/3)
  let M : ℝ := 5*(3*(1+4*C)+1)
  have hc : 0<c := by dsimp [c]; positivity
  have hM : 0≤M := by dsimp [M]; positivity
  obtain ⟨τ,hτ,K,hK,hLocal⟩ := exists_lintegral_exp_localSqNorm_le D 2 hc hM
  refine ⟨τ,hτ,K,hK,?_⟩
  intro n W hWd u t hu ht z hz hRatio hRegular Φ hΦ hMeas hP j
  have hW : 0<W := (show 0<4/δ by positivity).trans_le hWd
  have hW₀ : 2≤W := by
    have h := (div_le_iff₀ hδ).mp hWd
    nlinarith [mul_le_mul_of_nonneg_left hδ' hW.le]
  have hκ : 0≤1-2/W := sub_nonneg.mpr ((div_le_one hW).mpr hW₀)
  let A := pathPhaseGram u t (1-2/W) z
  have hPenalty := pathPhaseVertexPenalty_bounds t ht hW hWd hδ z hRegular
  have hPen (j : Fin (n+1)) : 0≤pathPhaseVertexPenalty t (1-2/W) z j ∧
      pathPhaseVertexPenalty t (1-2/W) z j≤1 :=
    ⟨(show 0≤δ/2 by positivity).trans (hPenalty j).1,(hPenalty j).2⟩
  exact hLocal (2*n) W (1-2/W) hW.le hκ A (isHermitian_pathPhaseGram u t _ z)
    (pathPhaseVertexMask n) Φ hΦ hMeas (re_pathPhaseGram_diagonal_nonneg u t _ z (fun j ↦ (hPen j).1))
    (pathPhaseGram_coercive u t hu ht (by positivity : 0≤δ/2) hRatio hz hPenalty)
    (sum_norm_pathPhaseGram_row_le u t hu ht hC zero_le_one hRatio hz hPen)
    (sum_norm_pathPhaseGram_col_le u t hu ht hC zero_le_one hRatio hz hPen)
    (pathPhaseGram_band u t _ z) hP j

end NHBandPoisson
