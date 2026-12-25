module

public import NHBandPoisson.GinibreRingRadialReplacement

/-! A fixed angular chart guarantees invertibility and the small complex radial displacement. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped BigOperators Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F

theorem exists_ginibreInverse_near_one {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ A : M, ‖A-(1:M)‖ ≤ δ → IsUnit A.det ∧ ‖A⁻¹-(1:M)‖ < ε := by
  have hDet : Continuous (fun A : M ↦ A.det) := continuous_id.matrix_det
  have hInv : ContinuousAt (fun A : M ↦ A⁻¹) (1:M) := by
    apply continuousAt_matrix_inv
    rw [Matrix.det_one]
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (show (1:ℂ) ≠ 0 by norm_num)
  have hDet₀ : ∀ᶠ A : M in 𝓝 (1:M), A.det ≠ 0 :=
    hDet.continuousAt.eventually_ne (by simp)
  have hInv₀ : ∀ᶠ A : M in 𝓝 (1:M), ‖A⁻¹-(1:M)‖ < ε := by
    apply ((hInv.sub continuousAt_const).norm).eventually_lt continuousAt_const
    simpa using hε
  obtain ⟨r,hr,hR⟩ := Metric.eventually_nhds_iff.mp (hDet₀.and hInv₀)
  refine ⟨r/2,by positivity,fun A hA ↦ ?_⟩
  have hx : dist A (1:M) < r := by rw [dist_eq_norm]; linarith
  exact ⟨isUnit_iff_ne_zero.mpr (hR hx).1,(hR hx).2⟩

theorem ginibreRingRadialAngularFactor_sub_one_eq (hL : 3 ≤ l+1) (Y : J → U) (i : J) :
    ginibreRingRadialAngularFactor Y i-(1:M) =
      (1/3:ℂ) •
        (((Y ((finRotate (l+1)).symm i))⁻¹*Y i).val-1+
          (((Y (finRotate (l+1) i))⁻¹*Y i).val-1)) := by
  unfold ginibreRingRadialAngularFactor
  rw [ginibreRingAngularLower_eq_neighbors hL,Matrix.smul_mul,Matrix.add_mul,Matrix.add_mul,
    complexUnitary_conjTranspose_mul]
  have hU (j : J) : ((Y j)⁻¹*Y i).val = (Y j).valᴴ*(Y i).val := rfl
  simp_rw [hU]
  ext a b
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem norm_mul_four_ginibre (A B C D : M) :
    ‖A*B*C*D‖ ≤ (k:ℝ)^3*‖A‖*‖B‖*‖C‖*‖D‖ := by
  calc
    _ ≤ (k:ℝ)*‖A*B*C‖*‖D‖ := norm_mul_matrix_entrywise_le _ _
    _ ≤ (k:ℝ)*((k:ℝ)*‖A*B‖*‖C‖)*‖D‖ := by
      gcongr
      exact norm_mul_matrix_entrywise_le _ _
    _ ≤ (k:ℝ)*((k:ℝ)*((k:ℝ)*‖A‖*‖B‖)*‖C‖)*‖D‖ := by
      gcongr
      exact norm_mul_matrix_entrywise_le _ _
    _ = _ := by ring

theorem norm_diagonal_sub_scalar_le_ginibre (z : F → ℂ) (a : ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hz : ∀ i, ‖z i-a‖ ≤ ε) :
    ‖Matrix.diagonal z-a • (1:M)‖ ≤ ε := by
  apply (Matrix.norm_le_iff hε).mpr
  intro i j
  by_cases hij : i=j
  · subst j
    simpa using hz i
  · simp [hij,hε]

theorem ginibreRingRadialShift_eq_angularInverse (z : F → ℂ) (Y : J → U) (i : J)
    (hΓ : IsUnit (ginibreRingRadialAngularFactor Y i).det) :
    ginibreRingRadialShift z Y i = Matrix.diagonal z *
      ((Y i).val*(ginibreRingRadialAngularFactor Y i)⁻¹) * (Matrix.diagonal z)ᴴ * (Y i).valᴴ := by
  have h : (ginibreRingAngularLower Y i)⁻¹ = (Y i).val*(ginibreRingRadialAngularFactor Y i)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.mul_assoc]
    exact Matrix.mul_nonsing_inv _ hΓ
  unfold ginibreRingRadialShift
  rw [h]

private theorem norm_ginibreRadialShift_sub_scalar_le (z : F → ℂ) (a : ℂ) (Y : J → U)
    (i : J) (hΓ : IsUnit (ginibreRingRadialAngularFactor Y i).det)
    {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hz : ∀ j, ‖z j‖ ≤ 1) (ha : ‖a‖ ≤ 1) (hz' : ∀ j, ‖z j-a‖ ≤ ε)
    (hΓ' : ‖(ginibreRingRadialAngularFactor Y i)⁻¹-(1:M)‖ ≤ η) :
    ‖ginibreRingRadialShift z Y i-‖a‖^2 • (1:M)‖ ≤ (k:ℝ)^4*η+2*(k:ℝ)^3*ε := by
  let T := (Y i).val
  let Z := Matrix.diagonal z
  let A := a • (1:M)
  let Γ := ginibreRingRadialAngularFactor Y i
  have hT : T*Tᴴ=1 := complexUnitary_mul_conjTranspose (Y i)
  have hZ : ‖Z‖ ≤ 1 := by
    rw [show Z=Matrix.diagonal z from rfl,Matrix.norm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr hz
  have hA : ‖A‖ ≤ 1 := by
    apply (Matrix.norm_le_iff zero_le_one).mpr
    intro i j
    by_cases h : i=j <;> simp [A,h,ha]
  have hDiff : ‖Z-A‖ ≤ ε := norm_diagonal_sub_scalar_le_ginibre z a hε hz'
  have hU : ‖T‖ ≤ 1 := (Matrix.norm_le_iff zero_le_one).mpr (norm_complexUnitary_entry_le_one (Y i))
  have hScalar : A*T*Aᴴ*Tᴴ = ‖a‖^2 • (1:M) := by
    unfold A
    rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_one,Matrix.smul_mul,Matrix.one_mul,
      Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.smul_mul,hT,smul_smul,
      mul_comm (star a),Complex.star_def,Complex.mul_conj]
    simp only [Complex.sq_norm]
    ext i j
    simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
  have hExpand : ginibreRingRadialShift z Y i-‖a‖^2 • (1:M) =
      Z*T*(Γ⁻¹-1)*Zᴴ*Tᴴ + (Z-A)*T*Zᴴ*Tᴴ + A*T*(Zᴴ-Aᴴ)*Tᴴ := by
    rw [ginibreRingRadialShift_eq_angularInverse z Y i hΓ,← hScalar]
    change Z*(T*Γ⁻¹)*Zᴴ*Tᴴ-A*T*Aᴴ*Tᴴ = _
    rw [← Matrix.mul_assoc Z T Γ⁻¹]
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one]
    abel
  have hΓP : ‖Z*T*(Γ⁻¹-1)*Zᴴ*Tᴴ‖ ≤ (k:ℝ)^4*η := by
    change ‖Γ⁻¹-(1:M)‖ ≤ η at hΓ'
    calc
      _ ≤ (k:ℝ)^3*‖Z*T‖*‖Γ⁻¹-1‖*‖Zᴴ‖*‖Tᴴ‖ := norm_mul_four_ginibre _ _ _ _
      _ ≤ (k:ℝ)^3*((k:ℝ)*1*1)*η*1*1 := by
        rw [Matrix.norm_conjTranspose Z,Matrix.norm_conjTranspose T]
        gcongr
        exact (norm_mul_matrix_entrywise_le Z T).trans (by gcongr)
      _ = _ := by ring
  have hP : ‖(Z-A)*T*Zᴴ*Tᴴ‖ ≤ (k:ℝ)^3*ε := by
    calc
      _ ≤ (k:ℝ)^3*‖Z-A‖*‖T‖*‖Zᴴ‖*‖Tᴴ‖ := norm_mul_four_ginibre _ _ _ _
      _ ≤ (k:ℝ)^3*ε*1*1*1 := by rw [Matrix.norm_conjTranspose Z,Matrix.norm_conjTranspose T]; gcongr
      _ = _ := by ring
  have hPh : ‖Zᴴ-Aᴴ‖ ≤ ε := by rw [← Matrix.conjTranspose_sub,Matrix.norm_conjTranspose]; exact hDiff
  have hQ : ‖A*T*(Zᴴ-Aᴴ)*Tᴴ‖ ≤ (k:ℝ)^3*ε := by
    calc
      _ ≤ (k:ℝ)^3*‖A‖*‖T‖*‖Zᴴ-Aᴴ‖*‖Tᴴ‖ := norm_mul_four_ginibre _ _ _ _
      _ ≤ (k:ℝ)^3*1*1*ε*1 := by rw [Matrix.norm_conjTranspose T]; gcongr
      _ = _ := by ring
  rw [hExpand]
  calc
    _ ≤ (‖Z*T*(Γ⁻¹-1)*Zᴴ*Tᴴ‖+‖(Z-A)*T*Zᴴ*Tᴴ‖)+‖A*T*(Zᴴ-Aᴴ)*Tᴴ‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by linarith only [hΓP,hP,hQ]

/-- The angular neighborhood is uniform in the number of sites and the bulk center. -/
theorem exists_ginibreRingRadialShift_chart (hk : 0 < k) {b : ℝ} (hb : 0 < b) :
    ∃ δ > 0, ∀ (l : ℕ), 3 ≤ l+1 →
      ∀ (Y : Fin (l+1) → U) (a : ℂ) (z : F → ℂ),
      ‖a‖ ≤ 1 → (∀ j, ‖z j‖≤1) → (∀ j, ‖z j-a‖≤δ) →
      (∀ i, ‖((Y ((finRotate (l+1)).symm i))⁻¹*Y i).val-1‖≤δ) →
      (∀ i, ‖((Y (finRotate (l+1) i))⁻¹*Y i).val-1‖≤δ) →
      ∀ i, IsUnit (ginibreRingAngularLower Y i).det ∧
        ‖ginibreRingRadialShift z Y i-‖a‖^2 • (1:M)‖≤b := by
  let c := (k:ℝ)^4+2*(k:ℝ)^3
  let ε := b/c
  have hc : 0 < c := by have h : 0 < (k:ℝ) := Nat.cast_pos.mpr hk; positivity
  have hε : 0 < ε := div_pos hb hc
  obtain ⟨d,hd,h⟩ := exists_ginibreInverse_near_one (k:=k) hε
  let δ := min d ε
  have hδ : 0 < δ := lt_min hd hε
  refine ⟨δ,hδ,?_⟩
  intro l hL Y a z ha hz hz' hLeft hRight i
  have hG : ‖ginibreRingRadialAngularFactor Y i-(1:M)‖ ≤ d := by
    rw [ginibreRingRadialAngularFactor_sub_one_eq hL Y i,norm_smul]
    have hh : ‖(1/3:ℂ)‖=1/3 := by
      rw [norm_div,norm_one,Complex.norm_ofNat]
    rw [hh]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (hLeft i) (hRight i))) (by norm_num)).trans ?_
    have hδd : δ ≤ d := min_le_left _ _
    linarith
  obtain ⟨hGInv,hNear⟩ := h _ hG
  have hUnit : IsUnit (ginibreRingAngularLower Y i).det := by
    rw [ginibreRingRadialAngularFactor,Matrix.det_mul] at hGInv
    exact isUnit_of_mul_isUnit_left hGInv
  refine ⟨hUnit,(norm_ginibreRadialShift_sub_scalar_le z a Y i hGInv hε.le hε.le hz ha
      (fun j ↦ (hz' j).trans (min_le_right _ _)) hNear.le).trans_eq ?_⟩
  change (k:ℝ)^4*(b/c)+2*(k:ℝ)^3*(b/c) = b
  rw [← add_mul,show (k:ℝ)^4+2*(k:ℝ)^3=c from rfl]
  field_simp

end NHBandPoisson
