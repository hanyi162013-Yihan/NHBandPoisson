module

public import NHBandPoisson.GinibreFrameJacobianGaussianMean
public import NHBandPoisson.GinibreFrameJacobianMomentTransfer
public import NHBandPoisson.GinibreFrameDiagonalPathMoments

/-! The full closing Jacobian has mean 1 + O(L/W) and squared error O(L/W). -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

theorem exists_ginibreFrameDiagonalJacobianTangent_moments
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) :
    ∃ C > (0:ℝ), ∀ {q W : ℝ}, 0≤q → q≤1-δ → 0<W → ∀ {n : ℕ}, (n+1:ℝ)/W≤1 →
      let μ := ginibrePositiveFrameTangentGaussian (k+1) n q W
      let J (u : GinibreHermitianComponent (k+1) → RingIncrements (n+1)) :=
        ginibreFrameDiagonalJacobian (ginibreFrameTangentFreeCoordinates u)
      Integrable J μ ∧ |(∫ u, J u ∂μ)-1|≤C*((n+1:ℝ)/W) ∧
        Integrable (fun u ↦ (J u-1)^2) μ ∧ (∫ u, (J u-1)^2 ∂μ)≤C*((n+1:ℝ)/W) := by
  let d := (Fintype.card (FlagLowerEntry (k+1)):ℝ)
  let b := 2*d
  let c := 16*d
  have hb : 0≤b := by unfold b d; positivity
  have hc : 0≤c := by unfold c d; positivity
  obtain ⟨K,hK,hE⟩ := exists_integral_exp_ginibreFrameDiagonalPathSize_le hδ hδ'
    (show 0<1+2*b by positivity) k
  let C := 1+2*(3*b^2+c)*K+2*b^2*K
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro q W hq hq' hW n hh μ J
  let U := GinibreHermitianComponent (k+1) → RingIncrements (n+1)
  let P := ginibreFrameTangentFreeCoordinates (k:=k+1) (n:=n)
  let A := ginibreFrameDiagonalPathSize (k:=k) (n:=n) W
  let t (u : U) := Real.log (J u)
  let L := ginibreFrameJacobianFirstVariation (k+1) n
  let ℓ (u : U) := L (P u)
  let s := Real.sqrt ((n+1:ℝ)/W)
  have hs : 0≤s := Real.sqrt_nonneg _
  have hs' : s≤1 := (Real.sqrt_le_sqrt hh).trans_eq Real.sqrt_one
  have hS (u : U) : 0≤A u := ginibreFrameDiagonalPathSize_nonneg W u
  have hP : Measurable P := measurable_ginibreFrameTangentFreeCoordinates
  have ht : Measurable t := measurable_log_ginibreFrameDiagonalJacobian.comp hP
  have hℓ : Measurable ℓ := L.toContinuousLinearMap.continuous.measurable.comp hP
  have hB := hE hq hq' hW n
  have hPrefix (u : U) (i : Fin (n+1)) (j : Fin (k+1)) :
      |ginibreFrameFreeDiagonalPrefix (P u) j i|≤(s/2)*A u := by
    rw [ginibreFrameFreeDiagonalPrefix_eq_prefixBonds,ginibreFrameAdditiveCloseCoordinates_tangent]
    exact abs_ginibreFrameDiagonalPrefix_le W hW u j i
  have hU (u : U) (i : Fin (n+1)) (p : FlagLowerEntry (k+1)) :
      |ginibreFrameDiagonalDifference (P u) i p|≤s*A u := by
    unfold ginibreFrameDiagonalDifference
    exact (abs_sub _ _).trans ((add_le_add (hPrefix u i _) (hPrefix u i _)).trans_eq (by ring))
  have hL (u : U) : |ℓ u|≤b*(s*A u) :=
    abs_ginibreFrameJacobianFirstVariation_le (P u) (hU u)
  have hLI : Integrable ℓ μ := hB.1.mono' hℓ.aestronglyMeasurable
    (ae_of_all _ fun u ↦ by
      rw [Real.norm_eq_abs]
      refine (hL u).trans ?_
      have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs' (hS u)) hb
      have h₀ := mul_nonneg hb (hS u)
      have hM := Real.add_one_le_exp ((1+2*b)*A u)
      nlinarith only [h,h₀,hM,hS u])
  have hMean : ∫ u, ℓ u ∂μ=0 :=
    integral_ginibreFrameJacobianFirstVariation_tangent_eq_zero hq hδ hδ' hq' hW
  have hResult := ginibreJacobian_moments_of_centeredLog ht hS hLI hMean hb hc hs hs'
    hB.1 hB.2
    (fun u ↦ (ginibreFrameDiagonalJacobian_log_bounds (P u) (mul_nonneg hs (hS u)) (hU u)).1)
    (fun u ↦ (ginibreFrameDiagonalJacobian_log_bounds (P u) (mul_nonneg hs (hS u)) (hU u)).2)
  have hExp (u : U) : Real.exp (t u)=J u :=
    Real.exp_log (ginibreFrameDiagonalJacobian_pos (P u))
  simp_rw [hExp] at hResult
  have ha : s^2=(n+1:ℝ)/W := Real.sq_sqrt (by positivity)
  rw [ha] at hResult
  have hC₁ : 2*(3*b^2+c)*K≤C := by
    unfold C
    linarith only [show 0≤2*b^2*K by positivity]
  have hC₂ : 2*b^2*K≤C := by
    unfold C
    linarith only [show 0≤2*(3*b^2+c)*K by positivity]
  exact ⟨hResult.1,hResult.2.1.trans (mul_le_mul_of_nonneg_right hC₁ (by positivity)),
    hResult.2.2.1,hResult.2.2.2.trans (mul_le_mul_of_nonneg_right hC₂ (by positivity))⟩

end NHBandPoisson
