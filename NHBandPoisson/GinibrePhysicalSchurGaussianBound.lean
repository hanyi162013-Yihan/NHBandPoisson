module

public import NHBandPoisson.GinibrePhysicalSchurMixedCost
public import NHBandPoisson.GinibreSchurFrameQuadratic
public import NHBandPoisson.GinibreTriangularGaussianSandwich

/-! A bound on the physical frame height gives the triangular Gaussian
envelope with the exact microscopic volume scale. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators ENNReal ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "X" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "B" => FlagLowerEntry (k+1)

private theorem ginibre_posDef_inverse_sub_of_opNorm_le {S : M} (hS : S.PosDef)
    {b : ℝ} (hb : 0<b) (hB : ‖S‖≤b) :
    (S⁻¹-(b⁻¹:ℝ) • (1:M)).PosSemidef := by
  let R := CFC.sqrt S
  have hR₀ : 0≤R := CFC.sqrt_nonneg S
  have hR : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hR₀
  have hSq : R*R=S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hRS : IsUnit (R*R) := by rw [hSq]; exact hS.isUnit
  have hRU : IsUnit R := isUnit_of_mul_isUnit_left hRS
  have hRD : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det _).mp hRU
  have hUpper : ((b:ℝ) • (1:M)-S).PosSemidef := by
    apply Matrix.le_iff.mp
    have h := hS.isHermitian.isSelfAdjoint.le_algebraMap_norm_self
    rw [Algebra.algebraMap_eq_smul_one] at h
    exact h.trans (smul_le_smul_of_nonneg_right hB (Matrix.PosSemidef.one (n:=F) (R:=ℂ)).nonneg)
  have hp := hUpper.conjTranspose_mul_mul_same R⁻¹
  have hInv : R⁻¹*R⁻¹=S⁻¹ := by rw [← Matrix.mul_inv_rev, hSq]
  have hC : R⁻¹*S*R⁻¹=1 := by
    rw [← hSq,← Matrix.mul_assoc R⁻¹ R R,Matrix.nonsing_inv_mul _ hRD,
      Matrix.one_mul,Matrix.mul_nonsing_inv _ hRD]
  rw [hR.isHermitian.inv.eq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,hInv,hC] at hp
  have ht := hp.smul (inv_nonneg.mpr hb.le)
  simpa only [smul_sub,smul_smul,inv_mul_cancel₀ hb.ne',one_smul] using ht

theorem ginibreRingPhysicalSchurCost_lower_height (x : X) (T : M) {b : ℝ} (hb : 0<b)
    (hB : ∀ i, ‖ginibreFramePhysicalPrefix x i‖≤b) :
    (l+1:ℝ)*(b^2)⁻¹*ginibreComplexFrobeniusSq T≤ginibreRingPhysicalSchurCost x T := by
  let H := ginibreFramePhysicalPrefix x
  let F₀ := ginibreFrameSiteMass H
  let S := ginibreFrameSmoothedMass (finRotate (l+1)) H
  have hF (i : J) : (F₀ i).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose (H i)
  have hNorm (i : J) : ‖F₀ i‖≤b^2 := by
    unfold F₀ ginibreFrameSiteMass
    refine (norm_mul_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose,← pow_two]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB i) _
  have hSnorm (i : J) : ‖S i‖≤b^2 := by
    change ‖(1/3:ℂ) • (F₀ ((finRotate (l+1)).symm i)+F₀ i+F₀ (finRotate (l+1) i))‖≤_
    let A := F₀ ((finRotate (l+1)).symm i)
    let B₀ := F₀ i
    let C := F₀ (finRotate (l+1) i)
    have h : ‖A+B₀+C‖≤b^2+b^2+b^2 :=
      (norm_add_le (A+B₀) C).trans (add_le_add
        ((norm_add_le A B₀).trans (add_le_add (hNorm _) (hNorm i))) (hNorm _))
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq ?_
    rw [norm_div,norm_one,show ‖(3:ℂ)‖=3 by norm_num]
    ring
  have hSum : (∑ i, F₀ i)=((l+1:ℝ):ℂ) • (1:M) := by
    have h := ginibreFramePhysicalPrefix_mean_mass x
    change (((l+1:ℕ):ℝ)⁻¹:ℝ) • (∑ i, F₀ i)=1 at h
    have ht := congrArg (fun A : M ↦ ((l+1:ℕ):ℝ) • A) h
    change ((l+1:ℕ):ℝ) • (((l+1:ℕ):ℝ)⁻¹:ℝ) • (∑ i, F₀ i)=((l+1:ℕ):ℝ) • (1:M) at ht
    rw [smul_smul,mul_inv_cancel₀ (by positivity : (((l+1:ℕ):ℝ))≠0),one_smul] at ht
    refine ht.trans ?_
    ext i j
    simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
    push_cast
    rfl
  have hInv (i : J) : ((S i)⁻¹-(((b^2)⁻¹:ℝ):ℂ) • (1:M)).PosSemidef := by
    have he : (((b^2)⁻¹:ℝ):ℂ) • (1:M)=((b^2)⁻¹:ℝ) • (1:M) := by
      ext i j
      simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
    rw [he]
    exact ginibre_posDef_inverse_sub_of_opNorm_le
      (ginibreFrameSmoothedMass_posDef H (ginibreFramePhysicalPrefix_isUnit_det x) i)
      (sq_pos_of_pos hb) (hSnorm i)
  exact le_ginibreSchurFrameCost_of_inv_lower F₀ S T _ _ hF hSum hInv

set_option maxHeartbeats 2100000 in
theorem lintegral_ginibreRingPhysicalSchurGaussian_le (x : X) (z : F → ℂ)
    {N b : ℝ} (hN : 0<N) (hb : 0<b) (hB : ∀ i, ‖ginibreFramePhysicalPrefix x i‖≤b) :
    (ENNReal.ofReal (N/Real.pi))^(Fintype.card B)*
      (∫⁻ t : B → ℂ, ENNReal.ofReal (Real.exp (-(N/(l+1:ℝ))*
        ginibreRingPhysicalSchurCost x (schurFlagUpperOfSpectral z t)/2)))≤
        ENNReal.ofReal ((2*b^2)^(Fintype.card B)) := by
  let a := N/(2*b^2)
  have ha : 0<a := by unfold a; positivity
  let Q (t : B → ℂ) := ginibreComplexFrobeniusSq (schurFlagUpperOfSpectral z t)
  have hI :
      (∫⁻ t : B → ℂ, ENNReal.ofReal (Real.exp (-(N/(l+1:ℝ))*
        ginibreRingPhysicalSchurCost x (schurFlagUpperOfSpectral z t)/2)))≤
      ∫⁻ t : B → ℂ, ENNReal.ofReal (Real.exp (-a*Q t)) := by
    apply lintegral_mono
    intro t
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have h := ginibreRingPhysicalSchurCost_lower_height x (schurFlagUpperOfSpectral z t) hb hB
    have hm := mul_le_mul_of_nonneg_left h (show 0≤N/(l+1:ℝ)/2 by positivity)
    have he : (N/(l+1:ℝ)/2)*((l+1:ℝ)*(b^2)⁻¹*Q t)=a*Q t := by
      unfold a
      field_simp
    rw [he] at hm
    linarith only [hm]
  have hG :
      (∫⁻ t : B → ℂ, ENNReal.ofReal (Real.exp (-a*Q t)))≤
        (ENNReal.ofReal (Real.pi/a))^(Fintype.card B) := by
    unfold Q
    simp_rw [ginibreComplexFrobeniusSq_eq_trace_re]
    rw [lintegral_ginibreSchurUpper_flatGaussian z ha]
    have hExp : Real.exp (-a*∑ j, ‖z j‖^2)≤1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact mul_le_of_le_one_left (by positivity) (ENNReal.ofReal_le_one.mpr hExp)
  refine (mul_le_mul' le_rfl (hI.trans hG)).trans_eq ?_
  rw [← mul_pow,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_pow (by positivity)]
  congr 2
  unfold a
  field_simp [Real.pi_ne_zero]

end NHBandPoisson
