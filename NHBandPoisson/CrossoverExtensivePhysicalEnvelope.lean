module

public import NHBandPoisson.GinibreRingClosedScalarMoment

/-! The modulus of the exact extensive factor is bounded by the
separate frame, radial and angular energies on the physical chart. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator BigOperators

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix (F[k]) (F[k]) ℂ
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))

set_option maxHeartbeats 3500000 in
theorem exists_norm_ginibreRingGaugedAugmented_ratio_le_energy
    {δ : ℝ} (hδ : 0<δ) (k : ℕ) :
    ∃ d C A : ℝ, 0<d ∧ 0<C ∧ 0≤A ∧ ∀ {l : ℕ}, 3≤l+1 →
      ∀ a : ℂ, δ≤1-‖a‖^2 → ∀ z : F[k]→ℂ, (∀ i, ‖z i‖≤1) →
      ∀ ρ : ℝ, 0≤ρ → ρ≤d → (∀ i, ‖z i-a‖≤ρ) →
      ∀ (x : X[k,l]) (S Ξ : J[l]→M[k]) (Y : J[l]→ComplexUnitary (F[k])),
      (∀ i, (S i).IsHermitian) → ∀ hΞ : ∀ i, (Ξ i).IsHermitian,
      (∀ i, Y (finRotate (l+1) i)=Y i*ginibreHermitianExponential (Ξ i) (hΞ i)) →
      (∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤d ∧
        ‖S i-1‖≤d ∧ ginibreMatrixOperatorNorm (Ξ i)≤d) →
      let G := ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward x) (ginibrePhysicalFrameForward x)
        (fun i ↦ S i-ginibreRingRadialShift z Y i) Y a
      let G₀ := ginibreRingGaugedAugmentedFlat l (k+1) a
      ‖G.det/G₀.det‖≤Real.exp (A*|ginibreWishartFieldCenteredTrace S|+
        C*((l+1:ℝ)*ρ+ginibreRingClosedScalarClippedEnergy x S Ξ ρ)) := by
  obtain ⟨d₀,C,K,hd₀,hC,hK,H⟩ := exists_ginibreRingClosedScalar_chart hδ k
  let d := min d₀ 1
  let A := (k+1:ℝ)*((2+(2/3)*δ⁻¹)^2*(δ⁻¹+9/2))
  have hA : 0≤A := by dsimp only [A]; positivity
  refine ⟨d,C,A,lt_min hd₀ zero_lt_one,hC,hA,?_⟩
  intro l hL a ha z hz ρ hρ hρd hOff x S Ξ Y hS hΞ hY hField G G₀
  have hd₁ : d≤1 := min_le_right _ _
  have hd₂ : d≤d₀ := min_le_left _ _
  obtain ⟨_,_,_,e,hEq,he⟩ := H l hL a ha z hz ρ hρ (hρd.trans hd₂) hOff x S Ξ Y hS hΞ hY
    (fun i ↦ ⟨(hField i).1.trans hd₂,(hField i).2.1.trans hd₂,(hField i).2.2.trans hd₂⟩)
  let T₀ := ginibreFlatAugmentedSiteEdge (l+1) a
  let c := (((k+1:ℕ):ℂ)*T₀⁻¹ (.inl 0) (.inl 0)).re
  let u := c*ginibreWishartFieldCenteredTrace S
  let θ := -(ginibreFlatAngularTraceCoefficient l (k+1) a).re*(∑ i, (Ξ i).trace.re)
  have hG₀ : G₀.det≠0 :=
    ((isUnit_det_and_l2_norm_ginibreRingGaugedAugmentedFlat (l:=l) (k:=k+1) a hδ ha).1).ne_zero
  have hc : |c|≤A := (Complex.abs_re_le_norm _).trans (by
    simpa only [c,A,Nat.cast_add,Nat.cast_one] using
      norm_ginibreFlatRadialTraceCoefficient_le (l:=l) (k:=k+1) a hδ ha)
  have hu : u≤A*|ginibreWishartFieldCenteredTrace S| := by
    refine (le_abs_self u).trans ?_
    unfold u
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  have hclip := ginibreRingClosedScalarClippedEnergy_eq x S Ξ ρ (fun i ↦ (hField i).2.1.trans hd₁)
  change G.det=G₀.det*Complex.exp ((u:ℂ)+Complex.I*(θ:ℂ)+e) at hEq
  rw [hEq,mul_comm,mul_div_cancel_right₀ _ hG₀,Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,
    zero_mul,one_mul,sub_self,add_zero]
  rw [← hclip] at he
  exact add_le_add hu ((Complex.re_le_norm _).trans he)

end NHBandPoisson
