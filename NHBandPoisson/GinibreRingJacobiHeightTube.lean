module

public import NHBandPoisson.GinibreCycleJacobiHeightTube
public import NHBandPoisson.GinibreFlatUngaugedJacobiBorder
public import NHBandPoisson.GinibreAugmentedGaugeNorm

/-! The normalized Jacobi factor for the original ring operator is close
to its explicit flat value on the two height tubes. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "P" => F×F
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F

set_option maxHeartbeats 5800000 in
theorem exists_norm_det_ginibreRingJacobi_heightTube_le (hk : 0<k) {δ K : ℝ} (hδ : 0<δ) (hK : 0<K) :
    ∃ ε C : ℝ, 0<ε ∧ 0<C ∧ ∀ l : ℕ, ∀ a : ℂ, δ≤1-‖a‖^2 →
      ∀ (g h R : Fin (l+1) → M) (Y : Fin (l+1) → U) (Y₀ : U)
        (H : Fin (l+1) → Matrix P P ℂ),
      ∀ t s : ℝ, 0≤t → t≤ε → 0≤s → (∀ i, ‖H i-1‖≤t) → (∀ i, ‖(Y i).val-Y₀.val‖≤s) →
      let A := ginibreRingGaugedAugmented g h R Y a
      IsUnit A.det → ‖A⁻¹‖≤K →
      let e := ginibreCycleModeToRingIndex l P
      let ee := Equiv.sumCongr e e
      let T := (ginibreRingUngaugedAugmented g h R Y a).submatrix ee ee
      let V := ginibreCycleRawPairedNormals l H
      let d₀ := ((3/2:ℂ)*(((1-‖a‖^2:ℝ):ℂ)⁻¹))^(Fintype.card P)
      ∀ D : Matrix (P⊕P) (P⊕P) ℂ, (V*D)ᴴ*(V*D)=1 →
      ‖((V*D)ᴴ*T⁻¹*(V*D)).det/d₀-1‖≤
        C*(‖A-ginibreRingGaugedAugmentedFlat l k a‖+t+s) := by
  let : Nonempty F := ⟨⟨0,hk⟩⟩
  let B := (2+(2/3)*δ⁻¹)^2*(δ⁻¹+9/2)
  let K₀ := max 1 (max K B)
  obtain ⟨ε,D₀,hε,hD₀,H₀⟩ := exists_norm_det_ginibreCycleJacobi_heightTube_le (J:=P)
    (show 1≤K₀ from le_max_left _ _) (show (0:ℝ)<1 by norm_num)
  let C := D₀*(1+6*(k:ℝ)^2)
  refine ⟨ε,C,hε,by unfold C; positivity,?_⟩
  intro l a ha g h R Y Y₀ H t s ht ht' hs hH hY A hA hInv e ee T V d₀ D hD
  let Aq := ginibreRingGaugedAugmentedFlat l k a
  let Bu := ginibreRingUngaugedAugmented g h R Y a
  let f (_ : Fin (l+1)) : M := 1
  let R₀ (_ : Fin (l+1)) : M := ((1-‖a‖^2:ℝ):ℂ) • (1:M)
  let Bu₀ := ginibreRingUngaugedAugmented f f R₀ (fun _ ↦ Y₀) a
  let T₀ := Bu₀.submatrix ee ee
  have hOut : IsUnit T.det := by
    unfold T
    rwa [Matrix.det_submatrix_equiv_self,← det_ginibreRingGaugedAugmented_eq_ungauged]
  obtain ⟨hFlat,_,hFlatI⟩ := isUnit_det_and_l2_norm_ginibreRingGaugedAugmentedFlat (l:=l) (k:=k) a hδ ha
  have hOut₀ : IsUnit T₀.det := by
    unfold T₀ Bu₀
    rw [Matrix.det_submatrix_equiv_self,← det_ginibreRingGaugedAugmented_eq_ungauged]
    change IsUnit (ginibreRingGaugedAugmented f f R₀ (fun _ ↦ Y₀) a).det
    rw [ginibreRingGaugedAugmented_flat_constant_eq]
    exact hFlat
  have hN : ‖T⁻¹‖≤K₀ := by
    unfold T
    rw [Matrix.inv_submatrix_equiv,ginibreL2OperatorNorm_submatrix_equiv,
      norm_ginibreRingUngaugedAugmented_inverse_eq_gauged]
    exact hInv.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hN₀ : ‖T₀⁻¹‖≤K₀ := by
    unfold T₀ Bu₀
    rw [Matrix.inv_submatrix_equiv,ginibreL2OperatorNorm_submatrix_equiv,
      norm_ginibreRingUngaugedAugmented_inverse_eq_gauged,ginibreRingGaugedAugmented_flat_constant_eq]
    exact hFlatI.trans ((le_max_right _ _).trans (le_max_right _ _))
  let W := ginibreCycleFlatPairedNormals l P
  have hd : (Wᴴ*T₀⁻¹*W).det=d₀ := det_ginibreFlatUngaugedCycleJacobiBorder a hδ ha Y₀
  have hd₀ : 1≤‖d₀‖ := by
    have ht := det_ginibreFlatJacobiTensorNormals (l:=l) (X:=P) a hδ ha
    have hn := one_le_norm_det_ginibreFlatJacobiTensorNormals (l:=l) (X:=P) a hδ ha
    dsimp only at ht hn
    rwa [ht] at hn
  have hB := H₀ l H t ht ht' hH T T₀ hOut hOut₀ hN hN₀ (show 1≤‖(Wᴴ*T₀⁻¹*W).det‖ by rwa [hd])
    D hD
  change ‖((V*D)ᴴ*T⁻¹*(V*D)).det/(Wᴴ*T₀⁻¹*W).det-1‖≤_ at hB
  rw [hd] at hB
  apply hB.trans
  have hNorm : ‖T-T₀‖≤‖A-Aq‖+6*(k:ℝ)^2*s := by
    change ‖Bu.submatrix ee ee-Bu₀.submatrix ee ee‖≤_
    have he : Bu.submatrix ee ee-Bu₀.submatrix ee ee=(Bu-Bu₀).submatrix ee ee := rfl
    rw [he,ginibreL2OperatorNorm_submatrix_equiv]
    exact norm_ginibreRingUngaugedAugmented_sub_flat_le hk g h R Y Y₀ a hδ ha hs hY
  have hD₀' : 0≤D₀ := hD₀.le
  calc
    _ ≤ D₀*(‖A-Aq‖+6*(k:ℝ)^2*s+t) := by gcongr
    _ ≤ _ := by
      unfold C
      have h := mul_nonneg (show 0≤D₀*(6*(k:ℝ)^2) by positivity) (add_nonneg (norm_nonneg (A-Aq)) ht)
      have h' := mul_nonneg hD₀' hs
      nlinarith only [h,h']

end NHBandPoisson
