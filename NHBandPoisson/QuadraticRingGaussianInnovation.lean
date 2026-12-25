module

public import NHBandPoisson.FlatScoreCyclicFactor
public import NHBandPoisson.QuadraticRingIncrementDensity
public import NHBandPoisson.RectangularGaussianMatrixLaw

/-! A product of standard Gaussians generates the quadratic ring increments
through a cyclic filter whose absolute column sums are uniformly bounded. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory WithLp
open scoped BigOperators Matrix

namespace NHBandPoisson

def cyclicGaussianInnovationMatrix (κ ρ W : ℝ) (ℓ : ℕ) : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  (Real.sqrt (W*κ))⁻¹ • (cyclicInnovationMatrix ρ ℓ)⁻¹

theorem cyclicGaussianInnovationMatrix_covariance {q κ ρ W : ℝ} (hκ : 0 < κ)
    (hW : 0 < W) (hρ : |ρ| < 1) (hd : κ*(1+ρ^2) = (4-2*q)/9)
    (hb : κ*ρ = (2*q-1)/9) (ℓ : ℕ) :
    cyclicGaussianInnovationMatrix κ ρ W ℓ * (cyclicGaussianInnovationMatrix κ ρ W ℓ)ᴴ =
      W⁻¹ • (flatScorePrecision q ℓ)⁻¹ := by
  let A := cyclicInnovationMatrix ρ ℓ
  let c := (Real.sqrt (W*κ))⁻¹
  have hA : IsUnit A := isUnit_cyclicInnovationMatrix hρ ℓ
  have hAH : IsUnit Aᴴ := hA.star
  let u : ℝˣ := Units.mk0 κ hκ.ne'
  have hUInt : IsUnit (Aᴴ*A).det := (Matrix.isUnit_iff_isUnit_det _).mp (hAH.mul hA)
  have hInv : (flatScorePrecision q ℓ)⁻¹ = κ⁻¹ • (Aᴴ*A)⁻¹ := by
    rw [flatScorePrecision_eq_cyclicFactor hd hb ℓ]
    exact Matrix.inv_smul' (Aᴴ*A) u hUInt
  have hC : c*c = W⁻¹*κ⁻¹ := by
    unfold c
    rw [← mul_inv,← pow_two,Real.sq_sqrt (mul_nonneg hW.le hκ.le),mul_inv]
  change (c • A⁻¹)*(c • A⁻¹)ᴴ = _
  rw [Matrix.conjTranspose_smul,star_trivial,smul_mul_assoc,mul_smul_comm,smul_smul,hC,
    Matrix.conjTranspose_nonsing_inv,← Matrix.mul_inv_rev,hInv,smul_smul]

theorem sum_abs_quadraticRingCenteredIncrement_le {ℓ : ℕ} (hℓ : 0 < ℓ)
    (x : EuclideanSpace ℝ (Fin ℓ)) :
    (∑ i, |quadraticRingCenteredIncrement x i|) ≤ 2*∑ i, |x i| := by
  let m := (∑ i, x i)/(ℓ:ℝ)
  have hNat : (ℓ:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  have hm : (ℓ:ℝ)*|m| ≤ ∑ i, |x i| := by
    unfold m
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg ℓ : (0:ℝ) ≤ ℓ),← mul_div_assoc,mul_div_cancel_left₀ _ hNat]
    exact Finset.abs_sum_le_sum_abs _ _
  calc
    _ ≤ ∑ i, (|x i|+|m|) := Finset.sum_le_sum fun i _ ↦ abs_sub _ _
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      linarith only [hm]

set_option maxHeartbeats 6300000 in
theorem exists_quadraticRingGaussianIncrementLaw_iid_map {q δ W : ℝ}
    (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) (hW : 0 < W) (k : ℕ) :
    ∃ T : (Fin (k+1) → ℝ) → RingIncrements (k+1), Measurable T ∧
      (quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements (k+1))) =
        (Measure.pi (fun _ : Fin (k+1) ↦ gaussianReal 0 1)).map T ∧
      ∀ x y, (∑ i, |(T x).val i-(T y).val i|) ≤ (12/(δ*Real.sqrt W))*∑ i, |x i-y i| := by
  obtain ⟨κ,ρ,hκ,hρ,hd,hb⟩ := exists_flatScore_cyclicFactor_parameters hq hδ hδ' hBulk
  have hκp : 0 < κ := (by norm_num : (0:ℝ) < 1/9).trans_le hκ
  have hρ' : |ρ| < 1 := by linarith
  let ℓ := k+1
  let A := cyclicGaussianInnovationMatrix κ ρ W ℓ
  let B := cyclicInnovationMatrix ρ ℓ
  let b := (Real.sqrt (W*κ))⁻¹
  let L := rectangularEuclideanLinear A
  let R := Prod.fst ∘ (addRingMeanEquiv k).symm
  let T := R ∘ L ∘ WithLp.toLp 2
  let ν := Measure.pi (fun _ : Fin ℓ ↦ gaussianReal 0 1)
  have hR : Measurable R := measurable_fst.comp (addRingMeanEquiv k).symm.continuous.measurable
  have hL : Measurable L := L.continuous.measurable
  have hLp : Measurable (WithLp.toLp 2 : (Fin ℓ → ℝ) → EuclideanSpace ℝ (Fin ℓ)) :=
    (PiLp.continuous_toLp 2 _).measurable
  refine ⟨T,hR.comp (hL.comp hLp),?_,?_⟩
  · change (quadraticRingReferenceGaussian q W ℓ).map R = ν.map T
    unfold T
    rw [← Measure.map_map hR (hL.comp hLp),← Measure.map_map hL hLp,
      show ν.map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ (Fin ℓ)) from map_pi_eq_stdGaussian,
      show (stdGaussian (EuclideanSpace ℝ (Fin ℓ))).map L = multivariateGaussian 0 (A*Aᴴ) from
        map_stdGaussian_rectangularEuclideanLinear A,
      show A*Aᴴ = W⁻¹ • (flatScorePrecision q ℓ)⁻¹ from
        cyclicGaussianInnovationMatrix_covariance hκp hW hρ' hd hb ℓ]
    rfl
  · intro x y
    have hVal (x : Fin ℓ → ℝ) (i : Fin ℓ) : (T x).val i =
        quadraticRingCenteredIncrement (L (WithLp.toLp 2 x)) i :=
      congrArg (fun v : RingIncrements ℓ ↦ v.val i) (addRingMeanEquiv_symm_fst k _)
    have hDiff (i : Fin ℓ) : (T x).val i-(T y).val i =
        quadraticRingCenteredIncrement (L (WithLp.toLp 2 (x-y))) i := by
      rw [hVal,hVal,show WithLp.toLp 2 (x-y) = WithLp.toLp 2 x-WithLp.toLp 2 y from rfl,map_sub]
      simp only [quadraticRingCenteredIncrement,PiLp.sub_apply,Finset.sum_sub_distrib,sub_div]
      ring
    have hRaw (i : Fin ℓ) : L (WithLp.toLp 2 (x-y)) i = b*((B⁻¹ *ᵥ (x-y)) i) := by
      change (A *ᵥ (x-y)) i = _
      unfold A cyclicGaussianInnovationMatrix
      rw [Matrix.smul_mulVec]
      rfl
    have hB : 0 ≤ b := by unfold b; positivity
    have hV : b ≤ 3/Real.sqrt W := by
      unfold b
      rw [Real.sqrt_mul hW.le,mul_inv]
      have hS : 1/3 ≤ Real.sqrt κ := by
        rw [← Real.sqrt_sq (by norm_num : 0 ≤ (1:ℝ)/3)]
        exact Real.sqrt_le_sqrt (by norm_num at hκ ⊢; exact hκ)
      have h := inv_anti₀ (by norm_num : 0 < (1:ℝ)/3) hS
      norm_num at h
      exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)
    have hDen : 0 < 1-|ρ| := sub_pos.mpr hρ'
    have hD : (1-|ρ|)⁻¹ ≤ 2/δ := by
      have h := inv_anti₀ (by positivity : 0 < δ/2) (show δ/2 ≤ 1-|ρ| by linarith)
      exact h.trans_eq (by field_simp)
    have hNorm := sum_abs_cyclicInnovationMatrix_inverse_le hρ' (x-y)
    have hAbs : 0 ≤ ∑ i, |x i-y i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    simp_rw [hDiff]
    calc
      _ ≤ 2*∑ i, |L (WithLp.toLp 2 (x-y)) i| :=
        sum_abs_quadraticRingCenteredIncrement_le (Nat.zero_lt_succ k) _
      _ = (2*b)*∑ i, |(B⁻¹ *ᵥ (x-y)) i| := by
        simp only [hRaw,abs_mul,abs_of_nonneg hB,← Finset.mul_sum,mul_assoc]
      _ ≤ (2*b)*((1-|ρ|)⁻¹*∑ i, |x i-y i|) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [div_eq_mul_inv,mul_comm,Pi.sub_apply] using hNorm
      _ ≤ (2*(3/Real.sqrt W))*((2/δ)*∑ i, |x i-y i|) :=
        mul_le_mul (by gcongr) (mul_le_mul_of_nonneg_right hD hAbs) (by positivity) (by positivity)
      _ = _ := by ring

end NHBandPoisson
