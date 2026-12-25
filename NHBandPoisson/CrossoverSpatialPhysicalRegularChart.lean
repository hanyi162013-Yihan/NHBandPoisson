module

public import NHBandPoisson.CrossoverSourcePositivePhysicalTube
public import NHBandPoisson.CrossoverSpatialRegularChart
public import NHBandPoisson.GinibreRingClosedFrameEnergy

/-! Uniform inverse and deviation bounds for the physical chart in the
centered spatial comparison, expressed using the anchored frame tube. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)

private theorem norm_tensor_one_le {k : ℕ} (A : M[k]) :
    ‖A ⊗ₖ (1:M[k])‖ ≤ ((k+1:ℝ)^2)*‖A‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  calc
    _ ≤ ginibreComplexFrobeniusSq (A ⊗ₖ (1:M[k])) := sq_norm_ginibreL2Operator_le_frobenius _
    _ ≤ ∑ _ : F[k] × F[k], ∑ _ : F[k] × F[k], ‖A‖^2 := by
      unfold ginibreComplexFrobeniusSq
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      rw [Matrix.kronecker_apply, norm_mul]
      exact (mul_le_mul (norm_entry_le_ginibreL2OperatorNorm _ _ _)
        ((norm_entry_le_ginibreL2OperatorNorm (1:M[k]) _ _).trans_eq norm_one)
        (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
    _ = _ := by simp [nsmul_eq_mul, Fintype.card_prod]; ring

set_option maxHeartbeats 6500000 in
theorem exists_crossoverSpatialPhysicalRegularChart (k : ℕ) {B : ℝ} (hB : 0 < B) :
    ∃ r U C E : ℝ, 0 < r ∧ 2 ≤ U ∧ 0 < C ∧ 0 < E ∧
    ∀ {l : ℕ}, 3 ≤ l+1 → ∀ (x : X[k,l]) (R : J[l] → M[k]) (Y : J[l] → ComplexUnitary F[k])
      {s : ℝ}, 0 ≤ s → s ≤ r →
      (∀ i, ‖ginibreFrameAnchoredPrefix x i‖ ≤ B ∧ ‖(ginibreFrameAnchoredPrefix x i)⁻¹‖ ≤ B) →
      (∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i) ≤ s) →
      (∀ i, ‖R i-1‖ ≤ s) → (∀ i, ‖(Y (finRotate (l+1) i)).val-(Y i).val‖ ≤ s) →
      let Q₀ := ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
      let G := ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward x) (ginibrePhysicalFrameForward x) R Y 0
      let F₀ (i : J[l]) := (ginibreRingBlockRows Q₀ i)ᴴ*ginibreRingBlockRows Q₀ i
      let S (i : J[l]) := flagConstraintCovariance (ginibreRingAmplitudeActive i) Q₀
      let L (i : J[l]) := ginibreRingBlockRows Q₀ i ⊗ₖ (1:M[k])
      IsUnit G.det ∧ ‖G⁻¹‖ ≤ C ∧
      ∀ i, IsUnit (R i).det ∧ IsUnit (ginibreRingAngularLower Y i).det ∧
        IsUnit (F₀ i).det ∧ IsUnit (S i).det ∧ ‖(R i)⁻¹‖ ≤ U ∧
        ‖(ginibreRingAngularLower Y i)⁻¹‖ ≤ U ∧ ‖F₀ i‖ ≤ U ∧ ‖(S i)⁻¹‖ ≤ U ∧
        ‖L i‖ ≤ U ∧ ‖(L i)⁻¹‖ ≤ U ∧
        ‖(R i)⁻¹-1‖ + ‖(ginibreRingAngularLower Y i)⁻¹-(Y i).val‖ +
          ‖(S i)⁻¹-(F₀ i)⁻¹‖ ≤ E*s := by
  obtain ⟨d,K,hd,hK,Hgauge⟩ := exists_ginibreRingGaugedAugmented_inverse_on_local_chart
    (k+1) (Nat.succ_pos k) (δ := 1) zero_lt_one
  obtain ⟨b,D,hb,hD,Htube⟩ := exists_crossoverSourcePositive_physicalTube k hB
  let r := min (min (d/8) b) (min (1/8:ℝ) (3/(4*D^2)))
  let H := Real.sqrt (k+1:ℝ)*B^2
  let U := max (max 2 (2*D)) (max (H^2) (((k+1:ℝ)^2)*max H (B^2)))
  let E := 2+4/3+(4/3)*D^3
  refine ⟨r,U,2*K,E,lt_min (lt_min (by positivity) hb) (lt_min (by norm_num) (by positivity)),
    (le_max_left _ _).trans (le_max_left _ _),by linarith,by dsimp [E]; positivity,?_⟩
  intro l hL x R Y s hs hsr hFrame hStep hRad hAngle Q₀ G F₀ S L
  have hsd : s ≤ d/8 := hsr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hsb : s ≤ b := hsr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hs8 : s ≤ 1/8 := hsr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsD : s ≤ 3/(4*D^2) := hsr.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hRel (i j : J[l]) (hij : cyclicBlockDistance i j ≤ 1) :
      ‖ginibreRingRelativeUnitary Y i j-1‖ ≤ d := by
    have hEq : ‖ginibreRingRelativeUnitary Y i j-1‖ = ‖(Y j).val-(Y i).val‖ := by
      rw [l2_norm_ginibreRingRelativeUnitary_sub_one]
      have he : ((Y i)⁻¹*Y j).val-(1:M[k]) = ((Y i)⁻¹).val*((Y j).val-(Y i).val) := by
        rw [Matrix.mul_sub, show ((Y i)⁻¹).val*(Y i).val=1 from Unitary.star_mul_self_of_mem (Y i).property]
        rfl
      rw [he, CStarRing.norm_coe_unitary_mul]
    rw [hEq]
    rcases ginibre_cyclicBlockDistance_le_one_cases i j hij with h | h | h
    · subst j
      simpa using hd.le
    · subst j
      exact (hAngle i).trans (by linarith)
    · subst j
      rw [norm_sub_rev]
      simpa only [Equiv.apply_symm_apply] using ((hAngle ((finRotate (l+1)).symm i)).trans (show s ≤ d by linarith))
  have hLocal i := ginibreRingClosedFrame_local_size x (fun i ↦ (hStep i).trans hs8) i
  obtain ⟨hG,_,hGi,_⟩ := Hgauge l 0 (by simp) (ginibrePhysicalFrameBackward x) (ginibrePhysicalFrameForward x) R Y
    (fun i ↦ (hLocal i).1.trans (by linarith [hStep ((finRotate (l+1)).symm i)]))
    (fun i ↦ (hLocal i).2.trans (by linarith [hStep i]))
    (fun i ↦ by simpa using (hRad i).trans (show s ≤ d by linarith)) hRel
  have hFrameF (i : J[l]) : F₀ i = ginibreFrameSiteMass (ginibreFramePhysicalPrefix x) i := by
    simp [F₀,Q₀,ginibreFrameSiteMass]
  have hTube := Htube x (fun i ↦ (hFrame i).1) (fun i ↦ (hFrame i).2) (fun i ↦ (hStep i).trans hsb)
  have hPert : D*(2*(D*s)/3) ≤ 1/2 := by
    calc
      D*(2*(D*s)/3) = (2*D^2/3)*s := by ring
      _ ≤ (2*D^2/3)*(3/(4*D^2)) := mul_le_mul_of_nonneg_left hsD (by positivity)
      _ = 1/2 := by field_simp [hD.ne'] <;> norm_num
  have hInvChart := crossoverSpatialRegularInverseChart hL Q₀ R Y
    (ρ:=s) (υ:=s) (γ:=D*s) (B:=D) (by linarith) (by linarith) hD.le hPert hRad hAngle
    (fun i ↦ by change IsUnit (F₀ i).det; rw [hFrameF]; exact (hTube i).1)
    (fun i ↦ by change ‖(F₀ i)⁻¹‖ ≤ D; rw [hFrameF]; exact (hTube i).2.2.1)
    (fun i ↦ by
      change ‖F₀ (finRotate (l+1) i)-F₀ i‖ ≤ D*s
      rw [hFrameF,hFrameF]
      exact (hTube i).2.2.2.2.trans (mul_le_mul_of_nonneg_left (hStep i) hD.le))
  refine ⟨hG,hGi,?_⟩
  intro i
  obtain ⟨hRu,hYu,hSu,hRi,hYi,hSi,hDev⟩ := hInvChart i
  let P := ginibreFramePhysicalPrefix x i
  have hP : IsUnit P.det := ginibreFramePhysicalPrefix_isUnit_det x i
  have hPN : ‖P‖ ≤ H := by
    change ‖(ginibreFrameMassRoot l (ginibreFrameAnchoredPrefix x))⁻¹*ginibreFrameAnchoredPrefix x i‖ ≤ H
    exact (norm_mul_le _ _).trans ((mul_le_mul
      (norm_ginibreSourcePositive_massRoot_inv_le x (fun j ↦ (hFrame j).2)) (hFrame i).1
      (norm_nonneg _) (by positivity)).trans_eq (by unfold H; ring))
  have hPI : ‖P⁻¹‖ ≤ B^2 := by
    change ‖(ginibreMassNormalizedFrame l (ginibreFrameAnchoredPrefix x) i)⁻¹‖ ≤ _
    have hUnits (j : J[l]) : IsUnit (ginibreFrameAnchoredPrefix x j) :=
      (ginibreFrameActualTangentPrefix x j).isUnit
    rw [ginibreMassNormalizedFrame_inv l _ hUnits i]
    exact (norm_mul_le _ _).trans ((mul_le_mul (hFrame i).2
      (norm_ginibreFrameMassRoot_le l _ hUnits hB.le (fun j ↦ (hFrame j).1))
      (norm_nonneg _) hB.le).trans_eq (by ring))
  have hN : ‖F₀ i‖ ≤ H^2 := by
    rw [hFrameF]
    change ‖P*Pᴴ‖ ≤ H^2
    exact (norm_mul_le _ _).trans (by
      rw [Matrix.l2_opNorm_conjTranspose,pow_two]
      exact mul_le_mul hPN hPN (norm_nonneg _) (by positivity))
  have hL' : L i = Pᴴ ⊗ₖ (1:M[k]) := by simp [L,Q₀,P]
  have hLI : (L i)⁻¹ = (P⁻¹)ᴴ ⊗ₖ (1:M[k]) := by
    apply Matrix.inv_eq_right_inv
    rw [hL',← Matrix.mul_kronecker_mul,Matrix.mul_one,← Matrix.conjTranspose_mul,
      Matrix.nonsing_inv_mul _ hP,Matrix.conjTranspose_one,Matrix.one_kronecker_one]
  have hU2 : 2 ≤ U := (le_max_left _ _).trans (le_max_left _ _)
  have hUT : ((k+1:ℝ)^2)*max H (B^2) ≤ U := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨hRu,hYu,by rw [hFrameF]; exact (hTube i).1,hSu,hRi.trans hU2,hYi.trans hU2,
    hN.trans ((le_max_left _ _).trans (le_max_right _ _)),hSi.trans ((le_max_right _ _).trans (le_max_left _ _)),
    ?_,?_,hDev.trans_eq (by unfold E; ring)⟩
  · rw [hL']
    exact (norm_tensor_one_le _).trans ((mul_le_mul_of_nonneg_left
      ((Matrix.l2_opNorm_conjTranspose _).trans_le (hPN.trans (le_max_left _ _))) (by positivity)).trans hUT)
  · rw [hLI]
    exact (norm_tensor_one_le _).trans ((mul_le_mul_of_nonneg_left
      ((Matrix.l2_opNorm_conjTranspose _).trans_le (hPI.trans (le_max_right _ _))) (by positivity)).trans hUT)

end NHBandPoisson
