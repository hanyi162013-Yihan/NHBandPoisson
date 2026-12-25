module

public import NHBandPoisson.GinibreRingClosedFrameEnergy
public import NHBandPoisson.GinibreRingScalarLocalEnergy
public import NHBandPoisson.GinibreRingScalarDeterminantPhase

/-! Expansion of the scalar determinant in the actual closed positive
frame, with an error controlled by the three local field energies. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F

def ginibreRingClosedScalarEnergy {l : ℕ}
    (x : GinibreHermitianComponent (k+1) → RingIncrements (l+1))
    (S Ξ : Fin (l+1) → M) (ρ : ℝ) : ℝ :=
  ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x)+(∑ i, ‖S i-1‖^2)+
    (∑ i, (ginibreMatrixOperatorNorm (Ξ i))^2)+(l+1:ℝ)*ρ^2

theorem ginibreRingClosedScalarEnergy_nonneg {l : ℕ}
    (x : GinibreHermitianComponent (k+1) → RingIncrements (l+1))
    (S Ξ : Fin (l+1) → M) (ρ : ℝ) : 0≤ginibreRingClosedScalarEnergy x S Ξ ρ := by
  unfold ginibreRingClosedScalarEnergy
  have h := ginibreFrameFieldEnergy_nonneg (ginibreFrameClosedTangentField x)
  positivity

private theorem ginibreRingClosedScalarRadii_sum_le {l : ℕ}
    (x : GinibreHermitianComponent (k+1) → RingIncrements (l+1))
    (S Ξ : Fin (l+1) → M) (ρ : ℝ)
    (hF : ∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤1/8) :
    (∑ i, (ginibreRingScalarLocalRadius (ginibrePhysicalFrameBackward x)
      (ginibrePhysicalFrameForward x) S Ξ ρ i)^2)≤
        (1926+12*(ginibreRingScalarAngularConstant (k+1))^2)*ginibreRingClosedScalarEnergy x S Ξ ρ := by
  let b := (ginibreRingScalarAngularConstant (k+1))^2
  have hb : 0≤b := sq_nonneg _
  let e := ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x)
  let s : ℝ := ∑ i, ‖S i-1‖^2
  let t : ℝ := ∑ i, (ginibreMatrixOperatorNorm (Ξ i))^2
  let w : ℝ := (l+1:ℝ)*ρ^2
  have he : 0≤e := ginibreFrameFieldEnergy_nonneg _
  have hs : 0≤s := by unfold s; positivity
  have ht : 0≤t := by unfold t; positivity
  have hw : 0≤w := by unfold w; positivity
  have hFrame := ginibreRingClosedFrame_sum_size_sq_le x hF
  refine (sum_sq_ginibreRingScalarLocalRadius_le _ _ S Ξ ρ).trans ?_
  change 6*(2*(∑ i, (ginibreRingScalarFrameSize (ginibrePhysicalFrameBackward x)
    (ginibrePhysicalFrameForward x) i)^2)+s+b*(2*t+w))≤(1926+12*b)*(e+s+t+w)
  change _≤160*e at hFrame
  nlinarith only [hFrame,he,hs,ht,hw,mul_nonneg hb he,mul_nonneg hb hs,mul_nonneg hb hw]

set_option maxHeartbeats 4200000 in
theorem exists_ginibreRingClosedScalar_phase_and_norm {δ : ℝ} (hδ : 0<δ) (k : ℕ) :
    ∃ ε C : ℝ, 0<ε ∧ 0<C ∧ ∀ l : ℕ, 3≤l+1 →
      ∀ a : ℂ, δ≤1-‖a‖^2 → ∀ z : Fin (k+1) → ℂ, (∀ j, ‖z j‖≤1) →
      ∀ ρ : ℝ, 0≤ρ → (∀ j, ‖z j-a‖≤ρ) →
      ∀ (x : GinibreHermitianComponent (k+1) → RingIncrements (l+1))
        (S Ξ : Fin (l+1) → Matrix (Fin (k+1)) (Fin (k+1)) ℂ) (Y : Fin (l+1) → ComplexUnitary (Fin (k+1))),
      (∀ i, (S i).IsHermitian) → ∀ hΞ : ∀ i, (Ξ i).IsHermitian,
      (∀ i, Y (finRotate (l+1) i)=Y i*ginibreHermitianExponential (Ξ i) (hΞ i)) →
      (∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤1/8) →
      let g := ginibrePhysicalFrameBackward x
      let h := ginibrePhysicalFrameForward x
      let r := ginibreRingScalarLocalRadius g h S Ξ ρ
      (∀ i, r i≤ε) →
      let R (i : Fin (l+1)) := S i-ginibreRingRadialShift z Y i
      let A := ginibreRingGaugedAugmented g h R Y a
      let A₀ := ginibreRingGaugedAugmentedFlat l (k+1) a
      let E := ginibreRingClosedScalarEnergy x S Ξ ρ
      let G := ginibreFlatAugmentedSiteEdge (l+1) a
      let u := (((k+1:ℕ):ℂ)*G⁻¹ (.inl 0) (.inl 0)).re*ginibreWishartFieldCenteredTrace S
      let θ := -(ginibreFlatAngularTraceCoefficient l (k+1) a).re*(∑ i, (Ξ i).trace.re)
      ‖A-A₀‖≤C*Real.sqrt E ∧
      ∃ e : ℂ, A.det=A₀.det*Complex.exp ((u:ℂ)+Complex.I*(θ:ℂ)+e) ∧
        ‖e‖≤C*((l+1:ℝ)*ρ+E) := by
  obtain ⟨ε₁,C₁,hε₁,hC₁,H₁⟩ := exists_ginibreRingScalarDeterminant_phase_error (k:=k+1) (by omega) hδ
  obtain ⟨ε₂,C₂,hε₂,hC₂,H₂⟩ := exists_ginibreRingScalarDeterminant_log_error_and_norm (k:=k+1) (by omega) hδ
  let b := 1926+12*(ginibreRingScalarAngularConstant (k+1))^2
  let C := C₁*(b+5)+C₂*Real.sqrt b
  have hb : 0<b := by unfold b; positivity
  have hC : 0<C := by unfold C; positivity
  refine ⟨min 1 (min ε₁ ε₂),C,lt_min zero_lt_one (lt_min hε₁ hε₂),hC,?_⟩
  intro l hL a ha z hz ρ hρ hOff x S Ξ Y hS hΞ hY hF g h r hSmall R A A₀ E G u θ
  have ha₁ : ‖a‖≤1 := by nlinarith only [ha,hδ,norm_nonneg a,sq_nonneg (‖a‖-1)]
  have hR (i : Fin (l+1)) := ginibreRingScalarLocalRadius_controls (by omega) hL a ha₁ z hz hρ hOff
    g h S Ξ Y hΞ hY (fun j ↦ (hSmall j).trans (min_le_left _ _)) i
  let E₀ := 4*ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x)
  have hE₀ : 0≤E₀ := mul_nonneg (by norm_num) (ginibreFrameFieldEnergy_nonneg _)
  have hE₁ : E₀≤4*E := by
    unfold E E₀ ginibreRingClosedScalarEnergy
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have h₁ : 0≤∑ i, ‖S i-1‖^2 := by positivity
    have h₂ : 0≤∑ i, (ginibreMatrixOperatorNorm (Ξ i))^2 := by positivity
    have h₃ : 0≤(l+1:ℝ)*ρ^2 := by positivity
    linarith only [h₁,h₂,h₃]
  have hE : 0≤E := ginibreRingClosedScalarEnergy_nonneg x S Ξ ρ
  have hSum : (∑ i, (r i)^2)≤b*E := ginibreRingClosedScalarRadii_sum_le x S Ξ ρ hF
  have hTrace := ginibreRingClosedFrame_linear_trace_le x hF
  have hCut₁ (i : Fin (l+1)) : 0≤r i ∧ r i≤ε₁ := ⟨ginibreRingScalarLocalRadius_nonneg _ _ _ _ hρ i,
    (hSmall i).trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hCut₂ (i : Fin (l+1)) : 0≤r i ∧ r i≤ε₂ := ⟨(hCut₁ i).1,
    (hSmall i).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨e,hDet,hError⟩ := H₁ l hL a ha z hz ρ hρ hOff g h S Ξ Y r hS hΞ hY hCut₁ hR E₀ hE₀ hTrace
  have hOp := (H₂ l hL a ha g h R Ξ Y r hΞ hY hCut₂ (fun i ↦ ⟨(hR i).1,(hR i).2.1,
    (hR i).2.2.1,(hR i).2.2.2.1,(hR i).2.2.2.2.1,(hR i).2.2.2.2.2.1⟩) E₀ hE₀ hTrace).1
  refine ⟨?_,e,?_,?_⟩
  · calc
      _ ≤ C₂*Real.sqrt (∑ i, (r i)^2) := hOp
      _ ≤ C₂*Real.sqrt (b*E) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hSum) hC₂.le
      _ ≤ _ := by
        rw [Real.sqrt_mul hb.le,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (Real.sqrt_nonneg _)
  · exact hDet
  · refine hError.trans ?_
    have hρ' : 0≤(l+1:ℝ)*ρ := by positivity
    calc
      _ ≤ C₁*((l+1:ℝ)*ρ+b*E+4*E) := mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add le_rfl hSum) hE₁) hC₁.le
      _ ≤ C₁*(b+5)*((l+1:ℝ)*ρ+E) := by
        have h := mul_nonneg hb.le hρ'
        have h' := mul_nonneg hC₁.le (by nlinarith only [h,hρ',hE] :
          0≤(b+5)*((l+1:ℝ)*ρ+E)-((l+1:ℝ)*ρ+b*E+4*E))
        nlinarith only [h']
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (add_nonneg hρ' hE)

end NHBandPoisson
