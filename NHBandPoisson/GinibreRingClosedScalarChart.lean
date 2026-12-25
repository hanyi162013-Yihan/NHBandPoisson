module

public import NHBandPoisson.GinibreRingClosedScalarExpansion
public import NHBandPoisson.GinibreRingPhysicalJacobi

/-! One choice of retained-chart radius suffices for the scalar expansion,
the augmented inverse, and the physical finite-rank Jacobi ratio. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator BigOperators

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "Sample" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))

private theorem ginibreRingClosedScalarLocalRadius_le (x : Sample) (S Ξ : J → M) {d ρ : ℝ}
    (hd : 0≤d) (hd' : d≤1/8) (hρ : ρ≤d)
    (hF : ∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤d)
    (hS : ∀ i, ‖S i-1‖≤d) (hΞ : ∀ i, ginibreMatrixOperatorNorm (Ξ i)≤d) (i : J) :
    ginibreRingScalarLocalRadius (ginibrePhysicalFrameBackward x) (ginibrePhysicalFrameForward x) S Ξ ρ i≤
      (25+3*ginibreRingScalarAngularConstant (k+1))*d := by
  let A := ginibreRingScalarAngularConstant (k+1)
  have hA : 0≤A := ginibreRingScalarAngularConstant_nonneg _
  have hf (j : J) : ginibreRingScalarFrameSize (ginibrePhysicalFrameBackward x) (ginibrePhysicalFrameForward x) j≤12*d := by
    obtain ⟨hg,hh⟩ := ginibreRingClosedFrame_local_size x (fun t ↦ (hF t).trans hd') j
    have hg' := hg.trans (mul_le_mul_of_nonneg_left (hF ((finRotate (l+1)).symm j)) (by norm_num : 0≤(8:ℝ)))
    have hh' := hh.trans (mul_le_mul_of_nonneg_left (hF j) (by norm_num : 0≤(4:ℝ)))
    unfold ginibreRingScalarFrameSize
    linarith only [hg',hh']
  have ht : ginibreMatrixOperatorNorm (Ξ i)+ginibreMatrixOperatorNorm (Ξ ((finRotate (l+1)).symm i))+ρ≤3*d := by
    linarith only [hρ,hΞ i,hΞ ((finRotate (l+1)).symm i)]
  have h₁ := mul_le_mul_of_nonneg_left ht hA
  unfold ginibreRingScalarLocalRadius
  change ginibreRingScalarFrameSize _ _ i+ginibreRingScalarFrameSize _ _ (finRotate (l+1) i)+‖S i-1‖+
    A*(ginibreMatrixOperatorNorm (Ξ i)+ginibreMatrixOperatorNorm (Ξ ((finRotate (l+1)).symm i))+ρ)≤(25+3*A)*d
  nlinarith only [hf i,hf (finRotate (l+1) i),hS i,h₁]

set_option maxHeartbeats 4600000 in
theorem exists_ginibreRingClosedScalar_chart {δ : ℝ} (hδ : 0<δ) (k : ℕ) :
    ∃ d C K : ℝ, 0<d ∧ 0<C ∧ 0<K ∧ ∀ l : ℕ, 3≤l+1 →
      ∀ a : ℂ, δ≤1-‖a‖^2 → ∀ z : Fin (k+1) → ℂ, (∀ j, ‖z j‖≤1) →
      ∀ ρ : ℝ, 0≤ρ → ρ≤d → (∀ j, ‖z j-a‖≤ρ) →
      ∀ (x : GinibreHermitianComponent (k+1) → RingIncrements (l+1))
        (S Ξ : Fin (l+1) → Matrix (Fin (k+1)) (Fin (k+1)) ℂ) (Y : Fin (l+1) → ComplexUnitary (Fin (k+1))),
      (∀ i, (S i).IsHermitian) → ∀ hΞ : ∀ i, (Ξ i).IsHermitian,
      (∀ i, Y (finRotate (l+1) i)=Y i*ginibreHermitianExponential (Ξ i) (hΞ i)) →
      (∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤d ∧ ‖S i-1‖≤d ∧
        ginibreMatrixOperatorNorm (Ξ i)≤d) →
      let g := ginibrePhysicalFrameBackward x
      let h := ginibrePhysicalFrameForward x
      let R (i : Fin (l+1)) := S i-ginibreRingRadialShift z Y i
      let A := ginibreRingGaugedAugmented g h R Y a
      let A₀ := ginibreRingGaugedAugmentedFlat l (k+1) a
      let E := ginibreRingClosedScalarEnergy x S Ξ ρ
      let G := ginibreFlatAugmentedSiteEdge (l+1) a
      let u := (((k+1:ℕ):ℂ)*G⁻¹ (.inl 0) (.inl 0)).re*ginibreWishartFieldCenteredTrace S
      let θ := -(ginibreFlatAngularTraceCoefficient l (k+1) a).re*(∑ i, (Ξ i).trace.re)
      IsUnit A.det ∧ ‖A⁻¹‖≤K ∧ ‖A-A₀‖≤C*Real.sqrt E ∧
      ∃ e : ℂ, A.det=A₀.det*Complex.exp ((u:ℂ)+Complex.I*(θ:ℂ)+e) ∧ ‖e‖≤C*((l+1:ℝ)*ρ+E) := by
  obtain ⟨a₀,C,ha₀,hC,hPhase⟩ := exists_ginibreRingClosedScalar_phase_and_norm hδ k
  obtain ⟨b₀,K,hb₀,hK,hInv⟩ := exists_ginibreRingAugmentedRadialChart (k+1) (by omega) hδ
  let D := ginibreRingScalarAngularConstant (k+1)
  have hD : 0≤D := ginibreRingScalarAngularConstant_nonneg _
  let d := min (1/8) (min (a₀/(25+3*D)) (b₀/(9+D)))
  have hd : 0<d := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  refine ⟨d,C,K,hd,hC,hK,?_⟩
  intro l hL a ha z hz ρ hρ hρ' hOff x S Ξ Y hS hΞ hY hLcl g h R A A₀ E G u θ
  have hd₁ : d≤1/8 := min_le_left _ _
  have hd₂ : (25+3*D)*d≤a₀ := by
    rw [mul_comm]
    exact (le_div_iff₀ (show 0<25+3*D by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hd₃ : (9+D)*d≤b₀ := by
    rw [mul_comm]
    exact (le_div_iff₀ (show 0<9+D by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  have hhF (i : Fin (l+1)) := (hLcl i).1.trans hd₁
  have hR (i : Fin (l+1)) : ginibreRingScalarLocalRadius g h S Ξ ρ i≤a₀ :=
    (ginibreRingClosedScalarLocalRadius_le x S Ξ hd.le hd₁ hρ' (fun j ↦ (hLcl j).1)
      (fun j ↦ (hLcl j).2.1) (fun j ↦ (hLcl j).2.2) i).trans hd₂
  have hFields (i : Fin (l+1)) : ‖g i-1‖≤b₀ ∧ ‖h i-1‖≤b₀ ∧ ‖S i-1‖≤b₀ := by
    obtain ⟨hgi,hhi⟩ := ginibreRingClosedFrame_local_size x hhF i
    have h8 : 8*d≤b₀ := (mul_le_mul_of_nonneg_right (by linarith only [hD]) hd.le).trans hd₃
    have h4 : 4*d≤b₀ := (by linarith only [hd.le,h8])
    have h1 : d≤b₀ := by linarith only [hd.le,h8]
    exact ⟨hgi.trans ((mul_le_mul_of_nonneg_left (hLcl ((finRotate (l+1)).symm i)).1 (by norm_num)).trans h8),
      hhi.trans ((mul_le_mul_of_nonneg_left (hLcl i).1 (by norm_num)).trans h4), (hLcl i).2.1.trans h1⟩
  have hAngles (i : Fin (l+1)) : ‖((Y i)⁻¹*Y (finRotate (l+1) i)).val-1‖≤b₀ := by
    have hSmall := (hLcl i).2.2.trans (hd₁.trans (by norm_num : (1/8:ℝ)≤1))
    refine (norm_ginibreRingAngularAdjacent_sub_one_le (by omega) Y Ξ hΞ hY i hSmall).trans ?_
    refine (mul_le_mul_of_nonneg_left (hLcl i).2.2 hD).trans ?_
    exact (mul_le_mul_of_nonneg_right (by linarith) hd.le).trans hd₃
  have hdb : d≤b₀ := by
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right (show 1≤9+D by linarith) hd.le).trans hd₃
  obtain ⟨_,hT,hTinv,_⟩ := hInv l hL a ha z g h S Y
    (fun j ↦ ⟨hz j, (hOff j).trans (hρ'.trans hdb)⟩) hFields hAngles
  have hA : IsUnit A.det := by
    rw [show A.det=(ginibreRingUngaugedAugmented g h R Y a).det from det_ginibreRingGaugedAugmented_eq_ungauged _ _ _ _ _]
    exact hT
  have hAi : ‖A⁻¹‖≤K := (norm_ginibreRingUngaugedAugmented_inverse_eq_gauged g h R Y a).symm.trans_le hTinv
  exact ⟨hA,hAi,hPhase l hL a ha z hz ρ hρ hOff x S Ξ Y hS hΞ hY hhF hR⟩

end NHBandPoisson
