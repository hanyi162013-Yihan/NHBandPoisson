module

public import NHBandPoisson.GinibreRingUngaugedInverse
public import NHBandPoisson.GinibreRadialAngularChart
public import NHBandPoisson.GinibreBorderPerturbationNorms

/-! The translated Wishart radial variables and original angular
increments provide the local inputs to the special determinant inverse. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator BigOperators Fin.CommRing

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F

theorem ginibre_cyclicBlockDistance_le_one_cases {L : ℕ} [NeZero L]
    (i j : Fin L) (h : cyclicBlockDistance i j≤1) :
    j=i ∨ j=finRotate L i ∨ j=(finRotate L).symm i := by
  let a := ((ZMod.finEquiv L) (j-i)).valMinAbs
  have hAbs : a.natAbs≤1 := h
  have hCast : (a:Fin L)=j-i := by
    apply (ZMod.finEquiv L).injective
    rw [map_intCast]
    exact ZMod.coe_valMinAbs _
  have hPart : a=0 ∨ a=1 ∨ a= -1 := by omega
  rcases hPart with ha|ha|ha
  · left
    rw [ha,Int.cast_zero] at hCast
    exact sub_eq_zero.mp hCast.symm
  · right
    left
    rw [ha,Int.cast_one] at hCast
    rw [finRotate_apply]
    exact eq_add_of_sub_eq' hCast.symm
  · right
    right
    apply (finRotate L).injective
    rw [Equiv.apply_symm_apply,finRotate_apply]
    rw [ha,Int.cast_neg,Int.cast_one] at hCast
    have he : j-i= -(1 : Fin L) := hCast.symm
    exact eq_of_sub_eq_zero (by rw [show j+1-i=j-i+1 by abel,he,neg_add_cancel])

theorem l2_norm_ginibreRingRelativeUnitary_sub_one (Y : J → U) (i j : J) :
    ‖ginibreRingRelativeUnitary Y i j-(1:M)‖=‖((Y i)⁻¹*Y j).val-(1:M)‖ := by
  have hLeft : ginibreRingRelativeUnitary Y i j-1=((Y i).val-(Y j).val)*(Y j).valᴴ := by
    rw [Matrix.sub_mul,complexUnitary_mul_conjTranspose]
    rfl
  have hRight : ((Y i)⁻¹*Y j).val-(1:M)=((Y i)⁻¹).val*((Y j).val-(Y i).val) := by
    rw [Matrix.mul_sub]
    rw [show ((Y i)⁻¹).val*(Y i).val=1 from Unitary.star_mul_self_of_mem (Y i).property]
    rfl
  rw [hLeft,hRight,CStarRing.norm_coe_unitary_mul ((Y i)⁻¹)]
  change ‖((Y i).val-(Y j).val)*((Y j)⁻¹).val‖=_
  rw [CStarRing.norm_mul_coe_unitary _ ((Y j)⁻¹),norm_sub_rev]

theorem l2_norm_ginibreUnitaryRelative_sub_one_symm (Y : J → U) (i j : J) :
    ‖((Y j)⁻¹*Y i).val-(1:M)‖=‖((Y i)⁻¹*Y j).val-(1:M)‖ := by
  have he : (((Y i)⁻¹*Y j).val-(1:M))ᴴ=((Y j)⁻¹*Y i).val-1 := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one]
    apply congrArg (fun A : M ↦ A-1)
    change ((Y i).valᴴ*(Y j).val)ᴴ=(Y j).valᴴ*(Y i).val
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  rw [← he,Matrix.l2_opNorm_conjTranspose]

def ginibreRadialEntryNorm (A : M) : ℝ := @norm M Matrix.seminormedAddCommGroup.toNorm A

theorem ginibreRadialEntryNorm_le_l2 (A : M) : ginibreRadialEntryNorm A≤‖A‖ := by
  unfold ginibreRadialEntryNorm
  exact (Matrix.norm_le_iff (norm_nonneg A)).mpr (norm_entry_le_ginibreL2OperatorNorm A)

theorem l2_norm_le_ginibreRadialEntryNorm (A : M) : ‖A‖≤(k:ℝ)*ginibreRadialEntryNorm A := by
  have h₀ : 0≤ginibreRadialEntryNorm A := by
    unfold ginibreRadialEntryNorm
    exact @norm_nonneg M Matrix.seminormedAddCommGroup.toSeminormedAddGroup A
  have hA (i j : F) : ‖A i j‖≤ginibreRadialEntryNorm A :=
    Matrix.norm_entry_le_entrywise_sup_norm A
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  refine (sq_norm_ginibreL2Operator_le_frobenius A).trans ?_
  unfold ginibreComplexFrobeniusSq
  calc
    _ ≤ ∑ _ : F, ∑ _ : F, (ginibreRadialEntryNorm A)^2 := Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hA j i) 2
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

set_option maxHeartbeats 4300000 in
theorem exists_ginibreRingRadial_normalForm_chart (k : ℕ) (hk : 0<k) {r : ℝ} (hr : 0<r) :
    ∃ d : ℝ,0<d ∧ d≤r ∧ ∀ (l : ℕ),3≤l+1 → ∀ (a : ℂ),‖a‖≤1 →
      ∀ (z : Fin k→ℂ) (S : Fin (l+1)→Matrix (Fin k) (Fin k) ℂ)
      (Y : Fin (l+1)→ComplexUnitary (Fin k)),
      (∀ j,‖z j‖≤1 ∧ ‖z j-a‖≤d) → (∀ i,‖S i-1‖≤d) →
      (∀ i,‖((Y i)⁻¹*Y (finRotate (l+1) i)).val-1‖≤d) →
      let R (i : Fin (l+1)) := S i-ginibreRingRadialShift z Y i
      (∀ i,IsUnit (ginibreRingAngularLower Y i).det) ∧
      (∀ i,‖R i-((1-‖a‖^2:ℝ):ℂ) • 1‖≤r) ∧
      (∀ i j,cyclicBlockDistance i j≤1 → ‖ginibreRingRelativeUnitary Y i j-1‖≤r) := by
  let b := r/(2*(k:ℝ))
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have hb : 0<b := by unfold b; positivity
  obtain ⟨s,hs,hShift⟩ := exists_ginibreRingRadialShift_chart (k:=k) hk hb
  let d := min (r/2) s
  have hd : 0<d := lt_min (by positivity) hs
  have hdR : d≤r/2 := min_le_left _ _
  have hdS : d≤s := min_le_right _ _
  refine ⟨d,hd,hdR.trans (half_le_self hr.le),?_⟩
  intro l hl a ha' z S Y hz hFields hAngle R
  let p := finRotate (l+1)
  have hL (i : Fin (l+1)) : ‖((Y (p.symm i))⁻¹*Y i).val-1‖≤d := by
    have h := hAngle (p.symm i)
    change ‖((Y (p.symm i))⁻¹*Y (p (p.symm i))).val-1‖≤d at h
    rwa [Equiv.apply_symm_apply] at h
  have hR (i : Fin (l+1)) : ‖((Y (p i))⁻¹*Y i).val-1‖≤d := by
    rw [l2_norm_ginibreUnitaryRelative_sub_one_symm]
    exact hAngle i
  have hS (i : Fin (l+1)) : IsUnit (ginibreRingAngularLower Y i).det ∧
      ginibreRadialEntryNorm (ginibreRingRadialShift z Y i-‖a‖^2 • 1)≤b :=
    hShift l hl Y a z ha' (fun j ↦ (hz j).1) (fun j ↦ (hz j).2.trans hdS)
      (fun j ↦ (ginibreRadialEntryNorm_le_l2 _).trans ((hL j).trans hdS))
      (fun j ↦ (ginibreRadialEntryNorm_le_l2 _).trans ((hR j).trans hdS)) i
  have hRad (i : Fin (l+1)) : ‖R i-((1-‖a‖^2:ℝ):ℂ) • 1‖≤r := by
    have he : R i-((1-‖a‖^2:ℝ):ℂ) • 1=
        (S i-1)-(ginibreRingRadialShift z Y i-‖a‖^2 • 1) := by
      unfold R
      push_cast
      rw [sub_smul,one_smul]
      ext j f
      simp only [Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul,Complex.ofReal_pow]
      ring
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    have hi := (l2_norm_le_ginibreRadialEntryNorm (ginibreRingRadialShift z Y i-‖a‖^2 • 1)).trans
      (mul_le_mul_of_nonneg_left (hS i).2 hk'.le)
    have hb' : (k:ℝ)*b=r/2 := by unfold b; field_simp
    linarith only [hFields i,hdR,hi,hb']
  have hRel (i j : Fin (l+1)) (hh : cyclicBlockDistance i j≤1) :
      ‖ginibreRingRelativeUnitary Y i j-1‖≤r := by
    obtain he|he|he := ginibre_cyclicBlockDistance_le_one_cases i j hh
    · rw [he,ginibreRingRelativeUnitary_self,sub_self,norm_zero]
      exact hr.le
    · rw [l2_norm_ginibreRingRelativeUnitary_sub_one,he]
      exact (hAngle i).trans (by linarith)
    · rw [l2_norm_ginibreRingRelativeUnitary_sub_one,he,l2_norm_ginibreUnitaryRelative_sub_one_symm]
      exact (hL i).trans (by linarith)
  exact ⟨fun i ↦ (hS i).1,hRad,hRel⟩

set_option maxHeartbeats 4700000 in
theorem exists_ginibreRingAugmentedRadialChart (k : ℕ) (hk : 0<k)
    {Δ : ℝ} (hΔ : 0<Δ) :
    ∃ d C : ℝ, 0<d ∧ 0<C ∧ ∀ l : ℕ, 3≤l+1 → ∀ a : ℂ, Δ≤1-‖a‖^2 →
      ∀ (z : Fin k → ℂ) (g h S : Fin (l+1) → Matrix (Fin k) (Fin k) ℂ)
        (Y : Fin (l+1) → ComplexUnitary (Fin k)),
      (∀ j, ‖z j‖≤1 ∧ ‖z j-a‖≤d) →
      (∀ i, ‖g i-1‖≤d ∧ ‖h i-1‖≤d ∧ ‖S i-1‖≤d) →
      (∀ i, ‖((Y i)⁻¹*Y (finRotate (l+1) i)).val-1‖≤d) →
      let R (i : Fin (l+1)) := S i-ginibreRingRadialShift z Y i
      let T := ginibreRingUngaugedAugmented g h R Y a
      (∀ i, IsUnit (ginibreRingAngularLower Y i).det) ∧
      IsUnit T.det ∧ ‖T⁻¹‖≤C ∧
      (∀ j, (∑ i, ‖T⁻¹.toBlocks₂₁ i j‖)≤C) ∧
      (∀ i, (∑ j, ‖T⁻¹.toBlocks₁₂ i j‖)≤C) := by
  obtain ⟨r,C,ρ,hr,hC,hρ,hρ₁,hInv⟩ := exists_ginibreRingGaugedAugmented_inverse_sums_on_local_chart k hk hΔ
  obtain ⟨d,hd,hdR,hRadial⟩ := exists_ginibreRingRadial_normalForm_chart k hk hr
  let C₀ := (1+(k:ℝ)^2)*C
  have hC₀ : 0<C₀ := by unfold C₀; positivity
  have hC' : C≤C₀ := by unfold C₀; nlinarith only [mul_nonneg (sq_nonneg (k:ℝ)) hC.le]
  refine ⟨d,C₀,hd,hC₀,?_⟩
  intro l hl a ha z g h S Y hz hFields hAngle R T
  have ha' : ‖a‖≤1 := by nlinarith only [hΔ,ha,norm_nonneg a]
  obtain ⟨hLower,hRad,hRel⟩ := hRadial l hl a ha' z S Y hz (fun i ↦ (hFields i).2.2) hAngle
  obtain ⟨hDet,_,hOp,_,hCol,hRow⟩ := hInv l a ha g h R Y
    (fun i ↦ (hFields i).1.trans hdR)
    (fun i ↦ (hFields i).2.1.trans hdR) hRad hRel
  obtain ⟨hDetT,hOpT,hColT,hRowT⟩ := ginibreRingUngaugedAugmented_inverse_bound
    g h R Y a hC.le hDet hOp hCol hRow
  refine ⟨hLower,hDetT,hOpT.trans hC',fun j ↦ (hColT j).trans hC',fun i ↦ ?_⟩
  exact (hRowT i).trans (by unfold C₀; linarith only [hC])

end NHBandPoisson
