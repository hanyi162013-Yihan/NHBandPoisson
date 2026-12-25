module

public import NHBandPoisson.GinibreFrameJacobianTangentMoments

/-! The Jacobian has every fixed positive moment, uniformly at bounded frame scale. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

variable {k n : ℕ}
local notation "U" => (GinibreHermitianComponent (k+1) → RingIncrements (n+1))

theorem measurable_ginibreFrameDiagonalJacobian :
    Measurable (ginibreFrameDiagonalJacobian (k:=k) (n:=n)) := by
  have he (x : Fin n → HermitianMatrixCoordinates k) :
      ginibreFrameDiagonalJacobian x=Real.exp (Real.log (ginibreFrameDiagonalJacobian x)) :=
    (Real.exp_log (ginibreFrameDiagonalJacobian_pos x)).symm
  rw [funext he]
  exact Real.continuous_exp.measurable.comp measurable_log_ginibreFrameDiagonalJacobian

theorem exists_integral_pow_ginibreFrameJacobianTangent_le_of_ratio_le
    {δ H : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k p : ℕ) :
    ∃ C > (0:ℝ), ∀ {q W : ℝ}, 0≤q → q≤1-δ → 0<W → ∀ {n : ℕ}, (n+1:ℝ)/W≤H →
      let μ := ginibrePositiveFrameTangentGaussian (k+1) n q W
      let J (u : GinibreHermitianComponent (k+1) → RingIncrements (n+1)) :=
        ginibreFrameDiagonalJacobian (ginibreFrameTangentFreeCoordinates u)
      Integrable (fun u ↦ (J u)^p) μ ∧ (∫ u, (J u)^p ∂μ)≤C := by
  let b := 2*(Fintype.card (FlagLowerEntry (k+1)):ℝ)
  have hb : 0≤b := by unfold b; positivity
  obtain ⟨C,hC,hExp⟩ := exists_integral_exp_ginibreFrameDiagonalPathSize_le hδ hδ'
    (show 0<1+(p:ℝ)*(b*Real.sqrt H) by positivity) k
  refine ⟨C,hC,?_⟩
  intro q W hq hq' hW n hh μ J
  let a := Real.sqrt ((n+1:ℝ)/W)
  let X := ginibreFrameTangentFreeCoordinates (k:=k+1) (n:=n)
  let S := ginibreFrameDiagonalPathSize (k:=k) (n:=n) W
  let F (u : GinibreHermitianComponent (k+1) → RingIncrements (n+1)) :=
    Real.exp ((1+(p:ℝ)*(b*Real.sqrt H))*S u)
  have ha : 0≤a := Real.sqrt_nonneg _
  have ha' : a≤Real.sqrt H := Real.sqrt_le_sqrt hh
  have hS (u : GinibreHermitianComponent (k+1) → RingIncrements (n+1)) : 0≤S u :=
    ginibreFrameDiagonalPathSize_nonneg W u
  have hJ : Measurable J := measurable_ginibreFrameDiagonalJacobian.comp
    measurable_ginibreFrameTangentFreeCoordinates
  have hF : Integrable F μ ∧ (∫ u, F u ∂μ)≤C := hExp hq hq' hW n
  have hDom (u : GinibreHermitianComponent (k+1) → RingIncrements (n+1)) : (J u)^p≤F u := by
    have hPrefix (i : Fin (n+1)) (j : Fin (k+1)) :
        |ginibreFrameFreeDiagonalPrefix (X u) j i|≤(a/2)*S u := by
      rw [ginibreFrameFreeDiagonalPrefix_eq_prefixBonds,ginibreFrameAdditiveCloseCoordinates_tangent]
      exact abs_ginibreFrameDiagonalPrefix_le W hW u j i
    have hU (i : Fin (n+1)) (j : FlagLowerEntry (k+1)) :
        |ginibreFrameDiagonalDifference (X u) i j|≤a*S u := by
      unfold ginibreFrameDiagonalDifference
      exact (abs_sub _ _).trans ((add_le_add (hPrefix i _) (hPrefix i _)).trans_eq (by ring))
    have hLog : |Real.log (J u)|≤b*(a*S u) :=
      (ginibreFrameDiagonalJacobian_log_bounds (X u) (mul_nonneg ha (hS u)) hU).1
    unfold F
    have hPos : 0<J u := ginibreFrameDiagonalJacobian_pos (X u)
    rw [← Real.exp_log hPos,← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hL : Real.log (J u)≤(b*Real.sqrt H)*S u := (le_abs_self _).trans (hLog.trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha' (hS u)) hb).trans_eq (by ring)))
    have hP := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α:=ℝ) p)
    nlinarith only [hP,hS u]
  have hI : Integrable (fun u ↦ (J u)^p) μ := hF.1.mono' (hJ.pow_const p).aestronglyMeasurable
    (ae_of_all _ fun u ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (ginibreFrameDiagonalJacobian_pos (X u)).le _)]
      exact hDom u)
  exact ⟨hI,(integral_mono hI hF.1 hDom).trans hF.2⟩

theorem exists_integral_pow_ginibreFrameJacobianTangent_le
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k p : ℕ) :
    ∃ C > (0:ℝ), ∀ {q W : ℝ}, 0≤q → q≤1-δ → 0<W → ∀ {n : ℕ}, (n+1:ℝ)/W≤1 →
      let μ := ginibrePositiveFrameTangentGaussian (k+1) n q W
      let J (u : GinibreHermitianComponent (k+1) → RingIncrements (n+1)) :=
        ginibreFrameDiagonalJacobian (ginibreFrameTangentFreeCoordinates u)
      Integrable (fun u ↦ (J u)^p) μ ∧ (∫ u, (J u)^p ∂μ)≤C :=
  exists_integral_pow_ginibreFrameJacobianTangent_le_of_ratio_le (H := 1) hδ hδ' k p

end NHBandPoisson
