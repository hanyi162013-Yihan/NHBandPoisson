module

public import NHBandPoisson.GinibreRingScalarDeterminantExpansion
public import NHBandPoisson.GinibreRingRadialLinearTrace
public import NHBandPoisson.GinibreWishartCenteredTrace
public import NHBandPoisson.GinibreAngularTracePhase

/-! The extensive scalar determinant has a real centered Wishart term,
an angular winding phase, and a quadratic chart error. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F

private theorem ginibre_sum_trace_of_hermitianField {J : Type*} [Fintype J]
    (S : J → M) (hS : ∀ i, (S i).IsHermitian) :
    (∑ i, (S i-1).trace)=(ginibreWishartFieldCenteredTrace S:ℂ) := by
  apply Complex.ext
  · simp only [Complex.re_sum,Matrix.trace_sub,Matrix.trace_one,Fintype.card_fin,
      Complex.sub_re,Complex.natCast_re,Complex.ofReal_re,ginibreWishartFieldCenteredTrace,ginibreWishartCenteredTrace]
  · simp_rw [Complex.im_sum,Matrix.trace_sub,Complex.sub_im,ginibreHermitian_trace_im_eq_zero _ (hS _),
      Matrix.trace_one,Fintype.card_fin,Complex.natCast_im,sub_zero,Finset.sum_const_zero,Complex.ofReal_im]

private theorem ginibre_sum_trace_of_incrementField {J : Type*} [Fintype J]
    (Ξ : J → M) (hΞ : ∀ i, (Ξ i).IsHermitian) :
    (∑ i, (Ξ i).trace)=((∑ i, (Ξ i).trace.re : ℝ):ℂ) := by
  apply Complex.ext
  · simp only [Complex.re_sum,Complex.ofReal_re]
  · rw [Complex.im_sum,Complex.ofReal_im]
    simp_rw [ginibreHermitian_trace_im_eq_zero _ (hΞ _),Finset.sum_const_zero]

set_option maxHeartbeats 5300000 in
theorem exists_ginibreRingScalarDeterminant_phase_error (hk : 0<k) {δ : ℝ} (hδ : 0<δ) :
    ∃ ε C : ℝ, 0<ε ∧ 0<C ∧ ∀ l : ℕ, 3≤l+1 →
      ∀ a : ℂ, δ≤1-‖a‖^2 → ∀ z : F → ℂ, (∀ j, ‖z j‖≤1) →
      ∀ ρ : ℝ, 0≤ρ → (∀ j, ‖z j-a‖≤ρ) →
      ∀ (g h S Ξ : Fin (l+1) → M) (Y : Fin (l+1) → U) (r : Fin (l+1) → ℝ),
      (∀ i, (S i).IsHermitian) →
      ∀ hΞ : ∀ i, (Ξ i).IsHermitian,
      (∀ i, Y (finRotate (l+1) i)=Y i*ginibreHermitianExponential (Ξ i) (hΞ i)) →
      let R (i : Fin (l+1)) := S i-ginibreRingRadialShift z Y i
      let Δ := ((1-‖a‖^2:ℝ):ℂ)
      (∀ i, 0≤r i ∧ r i≤ε) →
      (∀ i, ‖g i-1‖≤r i ∧ ‖h i-1‖≤r i ∧
        ‖g (finRotate (l+1) i)-1‖≤r i ∧ ‖h (finRotate (l+1) i)-1‖≤r i ∧
        ‖R i-Δ • (1:M)‖≤r i ∧ ginibreMatrixOperatorNorm (Ξ i)≤r i ∧
        ginibreMatrixOperatorNorm (Ξ ((finRotate (l+1)).symm i))≤r i) →
      let B (i : Fin (l+1)) := ginibreSpecialLinearFrameBlocks (g i-1) (h i-1)
      ∀ E : ℝ, 0≤E →
      (‖∑ i, (B i).leftMean.trace‖≤E ∧ ‖∑ i, (B i).rightMean.trace‖≤E ∧
        ‖∑ i, (B i).topLeft.trace‖≤E ∧ ‖∑ i, (B i).topRight.trace‖≤E ∧
        ‖∑ i, (B i).bottomLeft.trace‖≤E ∧ ‖∑ i, (B i).bottomRight.trace‖≤E) →
      let G := ginibreFlatAugmentedSiteEdge (l+1) a
      let u := ((k:ℂ)*G⁻¹ (.inl 0) (.inl 0)).re*ginibreWishartFieldCenteredTrace S
      let θ := -(ginibreFlatAngularTraceCoefficient l k a).re*(∑ i, (Ξ i).trace.re)
      ∃ e : ℂ, (ginibreRingGaugedAugmented g h R Y a).det =
        (ginibreRingGaugedAugmentedFlat l k a).det*Complex.exp ((u:ℂ)+Complex.I*(θ:ℂ)+e) ∧
        ‖e‖≤C*((l+1:ℝ)*ρ+(∑ i, (r i)^2)+E) := by
  obtain ⟨ε₁,C₁,hε₁,hC₁,H₁⟩ := exists_ginibreRingScalarDeterminant_log_error hk hδ
  obtain ⟨ε₂,C₂,hε₂,hC₂,H₂⟩ := exists_norm_sum_ginibreRingRadialLinearTrace_le hk
  let K := (k:ℝ)*((2+(2/3)*δ⁻¹)^2*(δ⁻¹+9/2))
  let C := C₁+K*C₂
  have hK : 0≤K := by unfold K; positivity
  have hC : 0<C := by unfold C; positivity
  refine ⟨min ε₁ ε₂,C,lt_min hε₁ hε₂,hC,?_⟩
  intro l hl a ha z hz ρ hρ hOff g h S Ξ Y r hS hΞ hY R Δ hr hSize B E hE hFrame G u θ
  obtain ⟨w,hDet,hW⟩ := H₁ l hl a ha g h R Ξ Y r hΞ hY
    (fun i ↦ ⟨(hr i).1,(hr i).2.trans (min_le_left _ _)⟩)
    (fun i ↦ ⟨(hSize i).1,(hSize i).2.1,(hSize i).2.2.1,(hSize i).2.2.2.1,
      (hSize i).2.2.2.2.1,(hSize i).2.2.2.2.2.1⟩) E hE hFrame
  have ha₁ : ‖a‖≤1 := by nlinarith only [ha,hδ,norm_nonneg a,sq_nonneg (‖a‖-1)]
  have hRad := H₂ l hl z a ha₁ hz ρ hρ hOff Y Ξ S hΞ hY r
    (fun i ↦ ⟨(hr i).1,(hr i).2.trans (min_le_right _ _)⟩)
    (fun i ↦ ⟨(hSize i).2.2.2.2.2.1,(hSize i).2.2.2.2.2.2⟩)
  let q := (k:ℂ)*G⁻¹ (.inl 0) (.inl 0)
  let c := ginibreFlatAngularTraceCoefficient l k a
  let R₁ (i : Fin (l+1)) := R i-Δ • (1:M)
  let b := q*(∑ i, (R₁ i).trace)
  let e := w-(u:ℂ)-Complex.I*(θ:ℂ)
  have hG : IsUnit G.det := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l a hδ ha).1
  have hQ₀ : q.im=0 := by
    unfold q
    simp only [Complex.mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,add_zero,
      ginibreFlatAugmentedSiteEdge_inv_upper_diag_real,mul_zero,G]
  have hC₀ : c.im=0 := ginibreFlatAngularTraceCoefficient_im_eq_zero k a hG
  have hQ : (q.re:ℂ)=q := Complex.ext rfl (by rw [Complex.ofReal_im,hQ₀])
  have hCoeff : (c.re:ℂ)=c := Complex.ext rfl (by rw [Complex.ofReal_im,hC₀])
  have hU : (u:ℂ)=q*(∑ i, (S i-1).trace) := by
    change ((q.re*ginibreWishartFieldCenteredTrace S:ℝ):ℂ)=_
    rw [ginibre_sum_trace_of_hermitianField S hS,Complex.ofReal_mul,hQ]
  have hθ : Complex.I*(θ:ℂ)=c*((-Complex.I)*(∑ i, (Ξ i).trace)) := by
    change Complex.I*((-c.re*(∑ i, (Ξ i).trace.re):ℝ):ℂ)=_
    rw [ginibre_sum_trace_of_incrementField Ξ hΞ,Complex.ofReal_mul,Complex.ofReal_neg,hCoeff]
    ring
  have hW' : ‖w-b-Complex.I*(θ:ℂ)‖≤C₁*((∑ i, (r i)^2)+E) := by
    rw [hθ]
    exact hW
  have hU' : ‖b-(u:ℂ)‖≤K*(C₂*((l+1:ℝ)*ρ+(∑ i, (r i)^2))) := by
    rw [hU,show b-q*(∑ i, (S i-1).trace)=q*((∑ i, (R₁ i).trace)-(∑ i, (S i-1).trace)) by
      unfold b; rw [mul_sub],norm_mul]
    exact mul_le_mul (norm_ginibreFlatRadialTraceCoefficient_le a hδ ha) hRad (norm_nonneg _) hK
  refine ⟨e,?_,?_⟩
  · rw [show (u:ℂ)+Complex.I*(θ:ℂ)+e=w by unfold e; abel]
    exact hDet
  · rw [show e=(w-b-Complex.I*(θ:ℂ))+(b-(u:ℂ)) by unfold e; abel]
    apply (norm_add_le _ _).trans
    apply (add_le_add hW' hU').trans
    unfold C
    have h₁ := mul_nonneg hC₁.le (show 0≤(l+1:ℝ)*ρ by positivity)
    have h₂ := mul_nonneg (mul_nonneg hK hC₂.le) hE
    nlinarith only [h₁,h₂]

end NHBandPoisson
