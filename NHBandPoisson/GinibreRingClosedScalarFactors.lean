module

public import NHBandPoisson.GinibreRingClosedScalarChart

/-! The actual scalar compression on the retained chart has the three
normalized factors, with separate controls on its Jacobi and extensive terms. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator BigOperators

namespace NHBandPoisson

set_option maxHeartbeats 5100000 in
theorem exists_ginibreRingClosedScalar_factor_bounds {δ : ℝ} (hδ : 0<δ) (k : ℕ) :
    ∃ d C : ℝ, 0<d ∧ 0<C ∧ ∀ l : ℕ, 3≤l+1 →
      ∀ a : ℂ, δ≤1-‖a‖^2 → ∀ z : Fin (k+1) → ℂ, (∀ j, ‖z j‖≤1) →
      ∀ ρ : ℝ, 0≤ρ → ρ≤d → (∀ j, ‖z j-a‖≤ρ) →
      ∀ (x : GinibreHermitianComponent (k+1) → RingIncrements (l+1))
        (S Ξ : Fin (l+1) → Matrix (Fin (k+1)) (Fin (k+1)) ℂ) (Y : Fin (l+1) → ComplexUnitary (Fin (k+1))),
      (∀ i, (S i).IsHermitian) → ∀ hΞ : ∀ i, (Ξ i).IsHermitian,
      (∀ i, Y (finRotate (l+1) i)=Y i*ginibreHermitianExponential (Ξ i) (hΞ i)) →
      (∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤d ∧ ‖S i-1‖≤d ∧
        ginibreMatrixOperatorNorm (Ξ i)≤d) →
      ∀ s : ℝ, 0≤s → (∀ i, ‖(Y i).val-(Y 0).val‖≤s) →
      let g := ginibrePhysicalFrameBackward x
      let h := ginibrePhysicalFrameForward x
      let R (i : Fin (l+1)) := S i-ginibreRingRadialShift z Y i
      let A := ginibreRingGaugedAugmented g h R Y a
      let A₀ := ginibreRingGaugedAugmentedFlat l (k+1) a
      let E := ginibreRingClosedScalarEnergy x S Ξ ρ
      let G := ginibreFlatAugmentedSiteEdge (l+1) a
      let u := (((k+1:ℕ):ℂ)*G⁻¹ (.inl 0) (.inl 0)).re*ginibreWishartFieldCenteredTrace S
      let θ := -(ginibreFlatAngularTraceCoefficient l (k+1) a).re*(∑ i, (Ξ i).trace.re)
      let P := Fin (k+1)×Fin (k+1)
      let e := ginibreCycleModeToRingIndex l P
      let B := (ginibreRingFlavorDiagonal (fun i ↦ R i*(Y i).val)).submatrix e e
      let Θ := (ginibreRingThetaMatrix g h).submatrix e e
      let K := (ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h Y)).submatrix e e
      let H := ginibreCycleFrameAdjoint l (ginibreFrameTensorPhysicalPrefix x)
      let D := H*ginibreFlavoredCycleDifference l*H⁻¹
      let Jac := ginibreRingPhysicalJacobiRatio g h R Y a x
      let Ext := A.det/A₀.det
      (∃ Q : Matrix ((P×Fin l)⊕P) (P×Fin l) ℂ,
        (ginibreSpecialSiteCompressed B Θ K D a Q).det/(ginibreTangentFourierDeterminant l (‖a‖^2):ℂ)^(Fintype.card P)=
          (ginibreFramePhysicalJacobian x)^(k+1)*Ext*Jac) ∧
      ‖Jac-1‖≤C*(Real.sqrt E+ginibreFrameActualPrefixDeviation x+s) ∧
      ∃ r : ℂ, ‖r‖≤C*((l+1:ℝ)*ρ+E) ∧ Ext=Complex.exp ((u:ℂ)+Complex.I*(θ:ℂ)+r) := by
  obtain ⟨d,C₀,K₀,hd,h₀,hK,Hchart⟩ := exists_ginibreRingClosedScalar_chart hδ k
  obtain ⟨C₁,h₁,Hjac⟩ := exists_norm_ginibreRingPhysicalJacobiRatio_sub_one_le (k:=k+1) (by omega) hδ hK
  let C := C₀+C₁*(1+C₀)
  have hC : 0<C := by unfold C; positivity
  refine ⟨d,C,hd,hC,?_⟩
  intro l hL a ha z hz ρ hρ hρd hOff x S Ξ Y hS hΞ hY hSmall s hs hHeight g h R A A₀ E G u θ P e B Θ K H D Jac Ext
  obtain ⟨hA,hAi,hOp,r,hDet,hErr⟩ := Hchart l hL a ha z hz ρ hρ hρd hOff x S Ξ Y hS hΞ hY hSmall
  have hJ := Hjac a ha g h R Y (Y 0) x hs hHeight hA hAi
  have hE : 0≤E := ginibreRingClosedScalarEnergy_nonneg x S Ξ ρ
  have hD := ginibreFrameActualPrefixDeviation_nonneg x
  refine ⟨exists_ginibreRingPhysicalScalar_factorization g h R Y a hδ ha x hA,?_,r,?_,?_⟩
  · refine hJ.trans ?_
    have hN : 0≤Real.sqrt E+ginibreFrameActualPrefixDeviation x+s := by positivity
    calc
      _ ≤ C₁*(C₀*Real.sqrt E+ginibreFrameActualPrefixDeviation x+s) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hOp le_rfl) le_rfl) h₁.le
      _ ≤ C₁*((1+C₀)*(Real.sqrt E+ginibreFrameActualPrefixDeviation x+s)) := by
        apply mul_le_mul_of_nonneg_left _ h₁.le
        nlinarith only [Real.sqrt_nonneg E,mul_nonneg h₀.le hD,mul_nonneg h₀.le hs]
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left h₀.le) hN
  · refine hErr.trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have hA₀ : A₀.det≠0 := ((isUnit_det_and_l2_norm_ginibreRingGaugedAugmentedFlat
      (l:=l) (k:=k+1) a hδ ha).1).ne_zero
    apply (div_eq_iff hA₀).mpr
    exact hDet.trans (mul_comm _ _)

end NHBandPoisson
