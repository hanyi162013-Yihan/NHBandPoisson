module

public import NHBandPoisson.GinibreNormalizedScalarJacobi
public import NHBandPoisson.GinibreFrameTensorNormalization
public import NHBandPoisson.GinibreJacobiRatioBounds
public import NHBandPoisson.GinibreRingJacobiHeightTube


/-! The raw-column formula for the physical Jacobi ratio and a bound valid
throughout the retained inverse chart. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin k
local notation "P" => F×F
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "Samples" => (GinibreHermitianComponent k → RingIncrements (l+1))

def ginibreRingPhysicalJacobiRatio (g h R : J → M) (Y : J → U) (a : ℂ) (x : Samples) : ℂ :=
  let e := ginibreCycleModeToRingIndex l P
  let ee := Equiv.sumCongr e e
  let T := (ginibreRingUngaugedAugmented g h R Y a).submatrix ee ee
  let V := ginibreCycleRawPairedNormals l (ginibreFrameTensorPhysicalPrefix x)
  let d₀ := ((3/2:ℂ)*(((1-‖a‖^2:ℝ):ℂ)⁻¹))^(Fintype.card P)
  (Vᴴ*T⁻¹*V).det/(Vᴴ*V).det/d₀

theorem exists_ginibreRingPhysicalScalar_factorization_with_complement (g h R : J → M) (Y : J → U)
    (a : ℂ) {δ : ℝ} (hδ : 0<δ) (ha : δ≤1-‖a‖^2) (x : Samples)
    (hA : IsUnit (ginibreRingGaugedAugmented g h R Y a).det) :
    let e := ginibreCycleModeToRingIndex l P
    let B := (ginibreRingFlavorDiagonal (fun i ↦ R i*(Y i).val)).submatrix e e
    let Θ := (ginibreRingThetaMatrix g h).submatrix e e
    let K := (ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h Y)).submatrix e e
    let S := ginibreCycleFrameAdjoint l (ginibreFrameTensorPhysicalPrefix x)
    let D := S*ginibreFlavoredCycleDifference l*S⁻¹
    let A₀ := ginibreRingGaugedAugmentedFlat l k a
    ∃ Q : Matrix ((P×Fin l)⊕P) (P×Fin l) ℂ,
      Matrix.fromCols Q (S*ginibreCycleNormalColumns l)∈Matrix.unitaryGroup ((P×Fin l)⊕P) ℂ ∧
      (ginibreSpecialSiteCompressed B Θ K D a Q).det/(ginibreTangentFourierDeterminant l (‖a‖^2):ℂ)^(Fintype.card P)=
        (ginibreFramePhysicalJacobian x)^k*
          ((ginibreRingGaugedAugmented g h R Y a).det/A₀.det)*ginibreRingPhysicalJacobiRatio g h R Y a x := by
  intro e B Θ K S D A₀
  let H := ginibreFrameTensorPhysicalPrefix x
  let V := ginibreCycleRawPairedNormals l H
  let ee := Equiv.sumCongr e e
  let T := (ginibreRingUngaugedAugmented g h R Y a).submatrix ee ee
  let d₀ := ((3/2:ℂ)*(((1-‖a‖^2:ℝ):ℂ)⁻¹))^(Fintype.card P)
  obtain ⟨Q,W,hQ₀,hW,hQ⟩ := exists_ginibreRingScalarSpecial_normalized_factorization_with_complement g h R Y a hδ ha
    H (ginibreFrameTensorPhysicalPrefix_isUnit x) (ginibreFrameTensorPhysicalPrefix_mass x) hA
  refine ⟨Q,hQ₀,?_⟩
  change (ginibreSpecialSiteCompressed B Θ K D a Q).det/_=
    (ginibreCycleInverseMassMean l H).det*(_/A₀.det)*(((V*W)ᴴ*T⁻¹*(V*W)).det/d₀) at hQ
  rw [ginibreFrameTensorPhysicalPrefix_inverseMean_det x,det_ginibreJacobiMatrix_normalizer_eq_div _ _ _ hW] at hQ
  exact hQ

theorem exists_ginibreRingPhysicalScalar_factorization (g h R : J → M) (Y : J → U)
    (a : ℂ) {δ : ℝ} (hδ : 0<δ) (ha : δ≤1-‖a‖^2) (x : Samples)
    (hA : IsUnit (ginibreRingGaugedAugmented g h R Y a).det) :
    let e := ginibreCycleModeToRingIndex l P
    let B := (ginibreRingFlavorDiagonal (fun i ↦ R i*(Y i).val)).submatrix e e
    let Θ := (ginibreRingThetaMatrix g h).submatrix e e
    let K := (ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h Y)).submatrix e e
    let S := ginibreCycleFrameAdjoint l (ginibreFrameTensorPhysicalPrefix x)
    let D := S*ginibreFlavoredCycleDifference l*S⁻¹
    let A₀ := ginibreRingGaugedAugmentedFlat l k a
    ∃ Q : Matrix ((P×Fin l)⊕P) (P×Fin l) ℂ,
      (ginibreSpecialSiteCompressed B Θ K D a Q).det/(ginibreTangentFourierDeterminant l (‖a‖^2):ℂ)^(Fintype.card P)=
        (ginibreFramePhysicalJacobian x)^k*
          ((ginibreRingGaugedAugmented g h R Y a).det/A₀.det)*ginibreRingPhysicalJacobiRatio g h R Y a x := by
  intro e B Θ K S D A₀
  obtain ⟨Q,_,hQ⟩ := exists_ginibreRingPhysicalScalar_factorization_with_complement g h R Y a hδ ha x hA
  exact ⟨Q,hQ⟩

theorem norm_ginibreRingPhysicalJacobiRatio_le (hk : 0<k)
    {δ : ℝ} (hδ : 0<δ) (a : ℂ) (ha : δ≤1-‖a‖^2)
    (g h R : J → M) (Y : J → U) (x : Samples)
    (hA : IsUnit (ginibreRingGaugedAugmented g h R Y a).det)
    {K : ℝ} (hInv : ‖(ginibreRingGaugedAugmented g h R Y a)⁻¹‖≤K) :
    ‖ginibreRingPhysicalJacobiRatio g h R Y a x‖≤
      ((Fintype.card (P⊕P)).factorial:ℝ)*K^(Fintype.card (P⊕P)) := by
  let _ : Nonempty F := ⟨⟨0,hk⟩⟩
  let H := ginibreFrameTensorPhysicalPrefix x
  let e := ginibreCycleModeToRingIndex l P
  let ee := Equiv.sumCongr e e
  let T := (ginibreRingUngaugedAugmented g h R Y a).submatrix ee ee
  let V := ginibreCycleRawPairedNormals l H
  let d₀ := ((3/2:ℂ)*(((1-‖a‖^2:ℝ):ℂ)⁻¹))^(Fintype.card P)
  obtain ⟨_,W,hW,_⟩ := exists_ginibreRingScalarSpecial_normalized_factorization g h R Y a hδ ha
    H (ginibreFrameTensorPhysicalPrefix_isUnit x) (ginibreFrameTensorPhysicalPrefix_mass x) hA
  change (V*W)ᴴ*(V*W)=1 at hW
  have hN : ‖T⁻¹‖≤K := by
    unfold T
    rw [Matrix.inv_submatrix_equiv,ginibreL2OperatorNorm_submatrix_equiv,
      norm_ginibreRingUngaugedAugmented_inverse_eq_gauged]
    exact hInv
  have hDet₀ : 1≤‖d₀‖ := by
    have h := one_le_norm_det_ginibreFlatJacobiTensorNormals (l:=l) (X:=P) a hδ ha
    have hd := det_ginibreFlatJacobiTensorNormals (l:=l) (X:=P) a hδ ha
    dsimp only at h hd
    rwa [hd] at h
  change ‖(Vᴴ*T⁻¹*V).det/(Vᴴ*V).det/d₀‖≤_
  rw [← det_ginibreJacobiMatrix_normalizer_eq_div _ _ _ hW]
  exact norm_det_ginibreJacobi_ratio_le T⁻¹ (V*W) hW d₀ hDet₀ hN

set_option maxHeartbeats 4500000 in
theorem exists_norm_ginibreRingPhysicalJacobiRatio_sub_one_le (hk : 0<k)
    {δ K : ℝ} (hδ : 0<δ) (hK : 0<K) :
    ∃ C : ℝ, 0<C ∧ ∀ {l : ℕ} (a : ℂ), δ≤1-‖a‖^2 →
      ∀ (g h R : Fin (l+1) → M) (Y : Fin (l+1) → U) (Y₀ : U)
        (x : GinibreHermitianComponent k → RingIncrements (l+1)) {s : ℝ}, 0≤s →
      (∀ i, ‖(Y i).val-Y₀.val‖≤s) →
      let A := ginibreRingGaugedAugmented g h R Y a
      IsUnit A.det → ‖A⁻¹‖≤K →
      ‖ginibreRingPhysicalJacobiRatio g h R Y a x-1‖≤
        C*(‖A-ginibreRingGaugedAugmentedFlat l k a‖+ginibreFrameActualPrefixDeviation x+s) := by
  let _ : Nonempty F := ⟨⟨0,hk⟩⟩
  obtain ⟨ε,B,hε,hB,hTube⟩ := exists_norm_det_ginibreRingJacobi_heightTube_le (k:=k) hk hδ hK
  let ε₀ := min (1/6:ℝ) (ε/8)
  let d := Fintype.card (P⊕P)
  let H₀ := (d.factorial:ℝ)*K^d+1
  let C := B*(1+8*(k:ℝ)) + H₀*(k:ℝ)/ε₀
  have hε₀ : 0<ε₀ := lt_min (by norm_num) (by positivity)
  have hH₀ : 0<H₀ := by unfold H₀; positivity
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro l a ha g h R Y Y₀ x s hs hY A hA hInv
  let H := ginibreFrameTensorPhysicalPrefix x
  let e := ginibreCycleModeToRingIndex l P
  let ee := Equiv.sumCongr e e
  let T := (ginibreRingUngaugedAugmented g h R Y a).submatrix ee ee
  let V := ginibreCycleRawPairedNormals l H
  let d₀ := ((3/2:ℂ)*(((1-‖a‖^2:ℝ):ℂ)⁻¹))^(Fintype.card P)
  let D := ginibreFrameActualPrefixDeviation x
  let u := ‖A-ginibreRingGaugedAugmentedFlat l k a‖
  have hD : 0≤D := ginibreFrameActualPrefixDeviation_nonneg x
  have hu : 0≤u := norm_nonneg _
  obtain ⟨Q,W,hW,_⟩ := exists_ginibreRingScalarSpecial_normalized_factorization g h R Y a hδ ha
    H (ginibreFrameTensorPhysicalPrefix_isUnit x) (ginibreFrameTensorPhysicalPrefix_mass x) hA
  change (V*W)ᴴ*(V*W)=1 at hW
  have he : ginibreRingPhysicalJacobiRatio g h R Y a x=((V*W)ᴴ*T⁻¹*(V*W)).det/d₀ := by
    change (Vᴴ*T⁻¹*V).det/(Vᴴ*V).det/d₀=_
    rw [det_ginibreJacobiMatrix_normalizer_eq_div T⁻¹ V W hW]
  rw [he]
  by_cases ht : (k:ℝ)*D≤ε₀
  · have ht' : 8*((k:ℝ)*D)≤ε := by
      have h := ht.trans (min_le_right _ _)
      linarith only [h]
    have Htube := hTube l a ha g h R Y Y₀ H _ s (by positivity) ht' hs
      (norm_ginibreFrameTensorPhysicalPrefix_sub_one_le hk x (ht.trans (min_le_left _ _))) hY hA hInv W hW
    change ‖((V*W)ᴴ*T⁻¹*(V*W)).det/d₀-1‖≤B*(u+8*((k:ℝ)*D)+s) at Htube
    refine Htube.trans ?_
    have hBase : u+8*((k:ℝ)*D)+s≤(1+8*(k:ℝ))*(u+D+s) := by
      nlinarith only [hu,hs,hD,mul_nonneg (Nat.cast_nonneg k) hu,mul_nonneg (Nat.cast_nonneg k) hs]
    calc
      _ ≤ B*((1+8*(k:ℝ))*(u+D+s)) := mul_le_mul_of_nonneg_left hBase hB.le
      _ ≤ C*(u+D+s) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (div_nonneg (mul_nonneg hH₀.le (Nat.cast_nonneg k)) hε₀.le))
          (add_nonneg (add_nonneg hu hD) hs)
  · have hAll := norm_ginibreRingPhysicalJacobiRatio_le hk hδ a ha g h R Y x hA hInv
    rw [he] at hAll
    have hN' : ‖((V*W)ᴴ*T⁻¹*(V*W)).det/d₀-1‖≤H₀ :=
      (norm_sub_le _ _).trans (by rw [norm_one]; exact add_le_add hAll le_rfl)
    have hSize : ε₀≤(k:ℝ)*(u+D+s) := (le_of_lt (not_le.mp ht)).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hu,hs]) (Nat.cast_nonneg k))
    have hC' : H₀*(k:ℝ)/ε₀≤C := le_add_of_nonneg_left (by positivity)
    refine hN'.trans ((?_:H₀≤(H₀*(k:ℝ)/ε₀)*(u+D+s)).trans
      (mul_le_mul_of_nonneg_right hC' (by positivity)))
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hε₀).mpr
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hSize hH₀.le

end NHBandPoisson
