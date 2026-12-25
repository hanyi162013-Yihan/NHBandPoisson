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
theorem exists_norm_ginibreRingGaugedAugmented_clipped_positive_ratio_le_energy (k : ℕ) :
    ∃ d C A : ℝ, 0 < d ∧ 0 < C ∧ 0 ≤ A ∧ ∀ {l : ℕ}, 3 ≤ l+1 →
      ∀ (x : X[k,l]) (D : Finset J[l]) (S Ξ : J[l] → M[k]) (Y : J[l] → ComplexUnitary F[k]),
      (∀ i, (S i).IsHermitian) → ∀ hΞ : ∀ i, (Ξ i).IsHermitian,
      (∀ i, Y (finRotate (l+1) i)=Y i*ginibreHermitianExponential (Ξ i) (hΞ i)) →
      (∀ i ∉ D, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i) ≤ d/8) →
      (∀ i, ‖S i-1‖ ≤ d ∧ ginibreMatrixOperatorNorm (Ξ i) ≤ d) →
      let G := ginibreRingGaugedAugmented (crossoverPhysicalFrameClippedBackward x D)
        (crossoverPhysicalFrameClippedForward x D) S Y 0
      let G₀ := ginibreRingGaugedAugmentedFlat l (k+1) 0
      let y := crossoverPositiveClippedCoordinates (ginibreFrameClosedTangentField x) D
      let c := ∑ i ∈ D, (1+crossoverPositiveDefectSiteCost (ginibreFrameClosedTangentField x i)/
        schurScalarCoercivityConstant)
      ‖G.det/G₀.det‖ ≤ Real.exp (A*|ginibreWishartFieldCenteredTrace S|+
        C*(ginibreFrameFieldEnergy y+ginibreWishartFieldClippedOperatorEnergy S+
          (∑ i, ginibreMatrixOperatorNorm (Ξ i)^2)+c)) := by
  obtain ⟨ε,C₁,hε,hC₁,hPhase⟩ := exists_ginibreRingScalarDeterminant_phase_error
    (k:=k+1) (Nat.succ_pos _) (δ:=1) (by norm_num)
  let α := ginibreRingScalarAngularConstant (k+1)
  have hα : 0 ≤ α := ginibreRingScalarAngularConstant_nonneg _
  let d := min 1 (min ε 1/(5+2*α))
  let B := 6*(320+1+2*α^2)+4+2*(k+1:ℝ)
  let A := (k+1:ℝ)*((2+(2/3)*(1:ℝ)⁻¹)^2*((1:ℝ)⁻¹+9/2))
  have hd : 0 < d := lt_min zero_lt_one (div_pos (lt_min hε zero_lt_one) (by positivity))
  have hd₁ : d ≤ 1 := min_le_left _ _
  have hd₂ : d*(5+2*α) ≤ min ε 1 :=
    (le_div_iff₀ (show 0 < 5+2*α by positivity)).mp (min_le_right _ _)
  refine ⟨d,C₁*B,A,hd,mul_pos hC₁ (by unfold B; positivity),by unfold A; positivity,?_⟩
  intro l hL x D S Ξ Y hS hΞ hY hx hField G G₀ y c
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
  have hBounds (i : J[l]) := ginibreRingScalarLocalRadius_controls (Nat.succ_pos k) hL
    (0:ℂ) (by simp) (fun _ => (0:ℂ)) (by simp) le_rfl (by simp) g h S Ξ Y hΞ hY
    (fun i => (hSmall i).trans (min_le_right _ _)) i
  have hSize (i : J[l]) (hi : i ∉ D) :
      ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i) ≤ 1/8 :=
    (hx i hi).trans (div_le_div_of_nonneg_right hd₁ (by norm_num : (0:ℝ) ≤ 8))
  have hLinear : _ := ginibreRingClippedFrame_linear_trace_le x D hSize
  obtain ⟨e,hDet,he⟩ := hPhase l hL (0:ℂ) (by norm_num) (fun _ => (0:ℂ)) (by simp)
    0 le_rfl (by simp) g h S Ξ Y r hS hΞ hY hCut hBounds L hL₀ hLinear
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
    simp only [mul_zero,zero_add]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hSum hC₁.le
  let T₀ := ginibreFlatAugmentedSiteEdge (l+1) (0:ℂ)
  let a := (((k+1:ℕ):ℂ)*T₀⁻¹ (.inl 0) (.inl 0)).re
  have ha : |a| ≤ A := (Complex.abs_re_le_norm _).trans
    (by simpa only [a,A,T₀,Nat.cast_add,Nat.cast_one] using
      (norm_ginibreFlatRadialTraceCoefficient_le (l:=l) (k:=k+1) (δ:=1) (0:ℂ) (by norm_num) (by norm_num)))
  have hG₀ : G₀.det ≠ 0 :=
    (isUnit_det_and_l2_norm_ginibreRingGaugedAugmentedFlat (l:=l) (k:=k+1) (0:ℂ)
      (δ:=1) (by norm_num) (by norm_num)).1.ne_zero
  let φ := -(ginibreFlatAngularTraceCoefficient l (k+1) 0).re*(∑ i, (Ξ i).trace.re)
  have hDet' : G.det = G₀.det*Complex.exp (((a*ginibreWishartFieldCenteredTrace S:ℝ):ℂ)+
      Complex.I*(φ:ℂ)+e) := by
    simpa [G,g,h,G₀,φ,a,T₀,ginibreRingRadialShift] using hDet
  rw [hDet',mul_comm,mul_div_cancel_right₀ _ hG₀,Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_im,zero_mul,one_mul,sub_self,add_zero]
  exact add_le_add ((le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ha (abs_nonneg _))) ((Complex.re_le_norm _).trans hErr)

end NHBandPoisson
