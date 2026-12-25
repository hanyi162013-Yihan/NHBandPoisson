module

public import NHBandPoisson.CrossoverPositiveClippedFrameEnergy
public import NHBandPoisson.CrossoverExtensivePhysicalEnvelope

/-! The extensive determinant of the clipped reference keeps the
radial trace and the quadratic energies. Failure of positive closure
adds only the deleted-site trace cost. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)

set_option maxHeartbeats 4600000 in
theorem exists_norm_ginibreRingGaugedAugmented_clipped_positive_ratio_le_bulkEnergy (k : ℕ)
    {δ : ℝ} (hδ : 0<δ) :
    ∃ d C A : ℝ, 0 < d ∧ 0 < C ∧ 0 ≤ A ∧ ∀ {l : ℕ}, 3 ≤ l+1 →
      ∀ a : ℂ,δ≤1-‖a‖^2 → ∀ (x : X[k,l]) (D : Finset J[l]) (S Ξ : J[l] → M[k]) (Y : J[l] → ComplexUnitary F[k]),
      ∀ hΞ : ∀ i, (Ξ i).IsHermitian,
      (∀ i, Y (finRotate (l+1) i)=Y i*ginibreHermitianExponential (Ξ i) (hΞ i)) →
      (∀ i ∉ D, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i) ≤ d/8) →
      (∀ i, ‖S i-1‖ ≤ d ∧ ginibreMatrixOperatorNorm (Ξ i) ≤ d) →
      let R (i : J[l]) := S i-(‖a‖^2:ℝ) • (1:M[k])
      let G := ginibreRingGaugedAugmented (crossoverPhysicalFrameClippedBackward x D)
        (crossoverPhysicalFrameClippedForward x D) R Y a
      let G₀ := ginibreRingGaugedAugmentedFlat l (k+1) a
      let y := crossoverPositiveClippedCoordinates (ginibreFrameClosedTangentField x) D
      let c := ∑ i ∈ D, (1+crossoverPositiveDefectSiteCost (ginibreFrameClosedTangentField x i)/
        schurScalarCoercivityConstant)
      ‖G.det/G₀.det‖ ≤ Real.exp (A*|ginibreWishartFieldCenteredTrace S|+
        C*(ginibreFrameFieldEnergy y+ginibreWishartFieldClippedOperatorEnergy S+
          (∑ i, ginibreMatrixOperatorNorm (Ξ i)^2)+c)) := by
  obtain ⟨ε,C₁,hε,hC₁,hLog⟩ := exists_ginibreRingScalarDeterminant_log_error
    (k:=k+1) (Nat.succ_pos _) hδ
  let α := ginibreRingScalarAngularConstant (k+1)
  have hα : 0 ≤ α := ginibreRingScalarAngularConstant_nonneg _
  let d := min 1 (min ε 1/(5+2*α))
  let B := 6*(320+1+2*α^2)+4+2*(k+1:ℝ)
  let A := (k+1:ℝ)*((2+(2/3)*δ⁻¹)^2*(δ⁻¹+9/2))
  have hd : 0 < d := lt_min zero_lt_one (div_pos (lt_min hε zero_lt_one) (by positivity))
  have hd₁ : d ≤ 1 := min_le_left _ _
  have hd₂ : d*(5+2*α) ≤ min ε 1 :=
    (le_div_iff₀ (show 0 < 5+2*α by positivity)).mp (min_le_right _ _)
  refine ⟨d,C₁*B,A,hd,mul_pos hC₁ (by unfold B; positivity),by unfold A; positivity,?_⟩
  intro l hL a ha x D S Ξ Y hΞ hY hx hField Q G G₀ y c
  let g := crossoverPhysicalFrameClippedBackward x D
  let h := crossoverPhysicalFrameClippedForward x D
  let r := ginibreRingScalarLocalRadius g h S Ξ 0
  let E := ginibreFrameFieldEnergy y
  let R := ginibreWishartFieldClippedOperatorEnergy S
  let U := ∑ i : J[l], ginibreMatrixOperatorNorm (Ξ i)^2
  let L := 4*(E+(k+1:ℝ)*c/2)
  have hE : 0 ≤ E := ginibreFrameFieldEnergy_nonneg _
  have hR : 0 ≤ R := ginibreWishartFieldClippedOperatorEnergy_nonneg _
  have hU : 0 ≤ U := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hc : 0 ≤ c := Finset.sum_nonneg (fun _ _ => add_nonneg zero_le_one
    (div_nonneg (crossoverPositiveDefectSiteCost_nonneg _) schurScalarCoercivityConstant_pos.le))
  have hL₀ : 0 ≤ L := by unfold L; positivity
  have hg (i : J[l]) := crossoverPhysicalFrameClipped_locally_small x D hd.le hd₁ hx i
  have hSmall (i : J[l]) : r i ≤ min ε 1 := by
    refine (show r i ≤ d*(5+2*α) from ?_).trans hd₂
    have h₁ := add_le_add (add_le_add (hg i).1 (hg i).2)
      (add_le_add (hg (finRotate (l+1) i)).1 (hg (finRotate (l+1) i)).2)
    have h₂ := mul_le_mul_of_nonneg_left (add_le_add (hField i).2 (hField ((finRotate (l+1)).symm i)).2) hα
    change ‖g i-1‖+‖h i-1‖+(‖g (finRotate (l+1) i)-1‖+‖h (finRotate (l+1) i)-1‖) ≤ _ at h₁
    unfold r ginibreRingScalarLocalRadius ginibreRingScalarFrameSize
    change _ + _ + _ + α*(_+_+0) ≤ _
    nlinarith only [h₁,h₂,(hField i).1]
  have hCut (i : J[l]) : 0 ≤ r i ∧ r i ≤ ε :=
    ⟨ginibreRingScalarLocalRadius_nonneg _ _ _ _ le_rfl i,(hSmall i).trans (min_le_left _ _)⟩
  have hCenter (i : J[l]) : Q i-((1-‖a‖^2:ℝ):ℂ) • (1:M[k])=S i-1 := by
    have hSmul (z : ℝ) : (z:ℂ) • (1:M[k])=z • (1:M[k]) := by
      ext j k₀
      simp [Complex.real_smul]
    rw [hSmul]
    unfold Q
    module
  have hBounds (i : J[l]) :
      ‖g i-1‖≤r i ∧ ‖h i-1‖≤r i ∧ ‖g (finRotate (l+1) i)-1‖≤r i ∧
        ‖h (finRotate (l+1) i)-1‖≤r i ∧ ‖Q i-((1-‖a‖^2:ℝ):ℂ) • (1:M[k])‖≤r i ∧
          ginibreMatrixOperatorNorm (Ξ i)≤r i := by
    rw [hCenter]
    have h := ginibreRingScalarLocalRadius_controls (Nat.succ_pos k) hL
      (0:ℂ) (by simp) (fun _ => (0:ℂ)) (by simp) le_rfl (by simp) g h S Ξ Y hΞ hY
      (fun i => (hSmall i).trans (min_le_right _ _)) i
    simpa only [ginibreRingRadialShift,Matrix.diagonal_zero,Matrix.zero_mul,zero_mul,mul_zero,zero_smul,sub_zero,norm_zero,
      zero_pow (by decide : (2:ℕ)≠0),sub_zero,Complex.ofReal_one,one_smul] using
      (show _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ from ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩)

  have hSize (i : J[l]) (hi : i ∉ D) :
      ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i) ≤ 1/8 :=
    (hx i hi).trans (div_le_div_of_nonneg_right hd₁ (by norm_num : (0:ℝ) ≤ 8))
  have hLinear : _ := ginibreRingClippedFrame_linear_trace_le x D hSize
  obtain ⟨z,hDet,hz⟩ := hLog l hL a ha g h Q Ξ Y r hΞ hY hCut hBounds L hL₀ hLinear
  let T₀ := ginibreFlatAugmentedSiteEdge (l+1) a
  let q₀ := ((k+1:ℕ):ℂ)*T₀⁻¹ (.inl 0) (.inl 0)
  let ω := ginibreFlatAngularTraceCoefficient l (k+1) a*((-Complex.I)*(∑ i, (Ξ i).trace))
  let e := z-q₀*(∑ i, (Q i-((1-‖a‖^2:ℝ):ℂ) • (1:M[k])).trace)-ω
  have he : ‖e‖≤C₁*((∑ i,(r i)^2)+L) := hz
  have hFrame := ginibreRingClippedFrame_sum_size_sq_le x D hSize
  have hRad := ginibreWishartFieldClippedOperatorEnergy_eq S (fun i => (hField i).1.trans hd₁)
  have hrSum : (∑ i, (r i)^2) ≤ 6*(320*E+R+2*α^2*U) := by
    refine (sum_sq_ginibreRingScalarLocalRadius_le g h S Ξ 0).trans ?_
    rw [← hRad]
    simp only [zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,add_zero]
    change _≤_ at hFrame
    have h := mul_le_mul_of_nonneg_left hFrame (show (0:ℝ) ≤ 2 by norm_num)
    unfold U α
    nlinarith only [h]
  have hSum : (∑ i, (r i)^2)+L ≤ B*(E+R+U+c) := by
    let Q := E+R+U+c
    have hQ₁ : E ≤ Q := by unfold Q; linarith only [hR,hU,hc]
    have hQ₂ : R ≤ Q := by unfold Q; linarith only [hE,hU,hc]
    have hQ₃ : U ≤ Q := by unfold Q; linarith only [hE,hR,hc]
    have hQ₄ : c ≤ Q := by unfold Q; linarith only [hE,hR,hU]
    have h₁ := mul_le_mul_of_nonneg_left hQ₁ (show (0:ℝ) ≤ 320 by norm_num)
    have h₂ := mul_le_mul_of_nonneg_left hQ₃ (show (0:ℝ) ≤ 2*α^2 by positivity)
    have h₃ := mul_le_mul_of_nonneg_left hQ₄ (show (0:ℝ) ≤ k+1 by positivity)
    change _ ≤ B*Q
    unfold B L
    nlinarith only [hrSum,h₁,hQ₂,h₂,hQ₁,h₃]
  have hErr : ‖e‖ ≤ (C₁*B)*(E+R+U+c) := by
    refine he.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hSum hC₁.le
  have ha₀ : |q₀.re|≤A := (Complex.abs_re_le_norm _).trans
    (by simpa only [q₀,A,T₀,Nat.cast_add,Nat.cast_one] using
      (norm_ginibreFlatRadialTraceCoefficient_le (l:=l) (k:=k+1) a hδ ha))
  have hG₀ : G₀.det≠0 :=
    (isUnit_det_and_l2_norm_ginibreRingGaugedAugmentedFlat (l:=l) (k:=k+1) a hδ ha).1.ne_zero
  have hT₀ := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l a hδ ha).1
  have hq₀ : q₀.im=0 := by
    unfold q₀ T₀
    simp only [Complex.mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,add_zero,
      ginibreFlatAugmentedSiteEdge_inv_upper_diag_real,mul_zero]
  have hω : ω.re=0 := by
    unfold ω
    have hA₀ := ginibreFlatAngularTraceCoefficient_im_eq_zero (k+1) a hT₀
    have hΞ₀ : (∑ i,(Ξ i).trace).im=0 := by
      rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun i _ ↦ ginibreHermitian_trace_im_eq_zero _ (hΞ i)
    simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
      hA₀,hΞ₀,neg_zero,zero_mul,mul_zero,sub_zero,sub_self]
  have hTrace : ((∑ i,(S i-1).trace):ℂ).re=ginibreWishartFieldCenteredTrace S := by
    simp only [Complex.re_sum,Matrix.trace_sub,Matrix.trace_one,Fintype.card_fin,
      Complex.sub_re,Complex.natCast_re,ginibreWishartFieldCenteredTrace,ginibreWishartCenteredTrace]
  have hRe : z.re=q₀.re*ginibreWishartFieldCenteredTrace S+e.re := by
    unfold e
    simp only [Complex.sub_re,Complex.mul_re,hq₀,hω,zero_mul,sub_zero,hCenter,hTrace]
    ring
  change ‖G.det/G₀.det‖≤_
  rw [show G.det=G₀.det*Complex.exp z from hDet,mul_comm,mul_div_cancel_right₀ _ hG₀,Complex.norm_exp,hRe]
  apply Real.exp_le_exp.mpr
  exact add_le_add ((le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ha₀ (abs_nonneg _))) ((Complex.re_le_norm _).trans hErr)

end NHBandPoisson
