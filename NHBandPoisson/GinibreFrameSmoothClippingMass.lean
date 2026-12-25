module

public import NHBandPoisson.GinibreFrameClippingBox

/-! Uniform likelihood moments transfer the Gaussian clipping-box
probability bound to the smooth closed measure. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

open GinibreFrameBulkParameters

set_option maxHeartbeats 5400000 in
theorem exists_integral_ginibreFrameSmoothLikelihood_offBox_le
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) :
    ∃ ε₀ > (0:ℝ), ∀ {ε : ℝ}, 0<ε → ε≤ε₀ → ∀ m : ℕ,
      ∃ C > (0:ℝ), ∀ p : GinibreFrameBulkParameters δ, 3≤p.sitesMinusOne+1 →
        let μ := p.tangentLaw (k+1)
        let Y := ginibreFrameSmoothClosedLikelihood (k:=k) (n:=p.sitesMinusOne) ε p.mark p.width
        (∫ x in (ginibreFrameClippingBox (k:=k) (n:=p.sitesMinusOne) ε)ᶜ, Y x ∂μ)≤
          C*((p.sitesMinusOne+1:ℝ)/p.width)^m := by
  obtain ⟨a,A,ha,hA,hY⟩ := exists_integral_pow_ginibreFrameSmoothClosedLikelihood_le hδ hδ' k 2
  refine ⟨a,ha,?_⟩
  intro ε hε hCut m
  obtain ⟨B,hB,hBox⟩ := exists_measureReal_ginibreFrameClippingBox_compl_le hδ hδ' hε k (2*m+1)
  refine ⟨Real.sqrt A*Real.sqrt B,mul_pos (Real.sqrt_pos.2 hA) (Real.sqrt_pos.2 hB),?_⟩
  intro p hL μ Y
  let U := TangentSamples (k+1) p
  let V := (ginibreFrameClippingBox (k:=k) (n:=p.sitesMinusOne) ε)ᶜ
  let F := V.indicator (fun _ : U ↦ (1:ℝ))
  let h := (p.sitesMinusOne+1:ℝ)/p.width
  have hV : MeasurableSet V := (measurableSet_ginibreFrameClippingBox _).compl
  have hF : Measurable F := measurable_const.indicator hV
  have hY₀ (x : U) : 0≤Y x := (ginibreFrameSmoothClosedLikelihood_pos _ _ _ x).le
  have hF₀ (x : U) : 0≤F x := by
    by_cases hx : x∈V <;> simp [F,hx]
  have hF₂ (x : U) : (F x)^2=F x := by by_cases hx : x∈V <;> simp [F,hx]
  obtain ⟨hYI,hYBound⟩ := hY hL p.mark_nonneg p.mark_bulk p.width_pos hε hCut p.ratio_le_one
  have hYM : AEStronglyMeasurable Y μ :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hYI.aestronglyMeasurable).congr
      (ae_of_all _ fun x ↦ Real.sqrt_sq (hY₀ x))
  have hYLp : MemLp Y 2 μ := (memLp_two_iff_integrable_sq hYM).mpr hYI
  have hFI : Integrable F μ := (integrable_const 1).indicator hV
  have hFLp : MemLp F 2 μ := (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mpr
    (by simp_rw [hF₂]; exact hFI)
  have hFInt : (∫ x, (F x)^2 ∂μ)=μ.real V := by
    simp_rw [hF₂]
    exact integral_indicator_one hV
  have hInt : (∫ x, Y x*F x ∂μ)=(∫ x in V, Y x ∂μ) := by
    have he (x : U) : Y x*F x=V.indicator Y x := by
      by_cases hx : x∈V <;> simp [F,hx]
    simp_rw [he]
    exact integral_indicator hV
  have hHolder := integral_mul_norm_le_sqrt_integral_sq hYLp hFLp
  have hYn (x : U) : ‖Y x‖=Y x := Real.norm_of_nonneg (hY₀ x)
  have hFn (x : U) : ‖F x‖=F x := Real.norm_of_nonneg (hF₀ x)
  simp_rw [hYn,hFn] at hHolder
  rw [hInt,hFInt] at hHolder
  have hBd : μ.real V≤B*h^((m+1)*2) := by
    have hb := hBox p
    have he : 2*m+1+1=(m+1)*2 := by omega
    rwa [he] at hb
  refine hHolder.trans ((mul_le_mul (Real.sqrt_le_sqrt hYBound) (Real.sqrt_le_sqrt hBd)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ?_)
  have h₀ : 0≤h := div_nonneg (by positivity) (p.width_pos.le)
  have hPow : h^(m+1)≤h^m := by
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_left p.ratio_le_one (pow_nonneg h₀ _)).trans_eq (mul_one _)
  rw [Real.sqrt_mul hB.le,pow_mul,Real.sqrt_sq (pow_nonneg h₀ _),← mul_assoc]
  exact mul_le_mul_of_nonneg_left hPow (by positivity)

end NHBandPoisson
