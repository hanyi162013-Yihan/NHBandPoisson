module

public import NHBandPoisson.GaussianRowConditionStability
public import NHBandPoisson.GaussianRowAveraging

/-! The exponential density factor of the pinned row is bounded and
Lipschitz in its pinned coefficient vector. -/

@[expose] public section

open scoped NNReal BigOperators

namespace NHBandPoisson

theorem abs_exp_sub_exp_le_of_nonpos {x y : ℝ} (hx : x≤0) (hy : y≤0) :
    |Real.exp x-Real.exp y|≤|x-y| := by
  have h (u v : ℝ) (huv : u≤v) (hv : v≤0) : Real.exp v-Real.exp u≤v-u := by
    have he : Real.exp u=Real.exp v*Real.exp (u-v) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = Real.exp v*(1-Real.exp (u-v)) := by rw [he]; ring
      _ ≤ Real.exp v*(v-u) := mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (u-v)]) (Real.exp_nonneg _)
      _ ≤ _ := mul_le_of_le_one_left (sub_nonneg.mpr huv) (Real.exp_le_one_iff.mpr hv)
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hxy)),abs_of_nonpos (sub_nonpos.mpr hxy),
      neg_sub,neg_sub]
    exact h x y hxy hy
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hyx)),abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact h y x hyx hx

theorem abs_inv_sq_sub_inv_sq_le {r s : ℝ} (hr : 1≤r) (hs : 1≤s) :
    |(r⁻¹)^2-(s⁻¹)^2|≤2*|r-s| := by
  have hInv := norm_complexOfReal_inv_sub_inv_le hr hs
  have hI : |r⁻¹-s⁻¹|≤|r-s| := by
    simpa only [← Complex.ofReal_inv,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hInv
  have hR : 0≤r⁻¹ := inv_nonneg.mpr (zero_le_one.trans hr)
  have hS : 0≤s⁻¹ := inv_nonneg.mpr (zero_le_one.trans hs)
  have hSum : r⁻¹+s⁻¹≤2 := by linarith [inv_le_one_of_one_le₀ hr,inv_le_one_of_one_le₀ hs]
  rw [show (r⁻¹)^2-(s⁻¹)^2=(r⁻¹-s⁻¹)*(r⁻¹+s⁻¹) by ring,abs_mul,abs_of_nonneg (add_nonneg hR hS)]
  exact (mul_le_mul hI hSum (add_nonneg hR hS) (abs_nonneg _)).trans_eq (mul_comm ..)

noncomputable def gaussianRowExpFactor {J : Type*} [Fintype J] (W : ℕ) (z : ℂ) (a : J → ℂ) : ℝ :=
  Real.exp (-(3*(W:ℝ))*‖z‖^2*((gaussianRowNorm a)⁻¹)^2)

theorem gaussianRowExpFactor_le_one {J : Type*} [Fintype J] (W : ℕ) (z : ℂ) (a : J → ℂ) :
    gaussianRowExpFactor W z a≤1 := by
  unfold gaussianRowExpFactor
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)) (sq_nonneg _))

theorem abs_gaussianRowExpFactor_sub_le {J : Type*} [Fintype J] (W : ℕ) (z : ℂ) (hz : ‖z‖≤1)
    (a b : J → ℂ) (ha : 1≤gaussianRowNorm a) (hb : 1≤gaussianRowNorm b) :
    |gaussianRowExpFactor W z a-gaussianRowExpFactor W z b|≤6*(W:ℝ)*gaussianRowNorm (a-b) := by
  let r := gaussianRowNorm a
  let s := gaussianRowNorm b
  let d := gaussianRowNorm (a-b)
  let C := 3*(W:ℝ)*‖z‖^2
  have hC : 0≤C := by unfold C; positivity
  have hC' : C≤3*(W:ℝ) := by
    have hZ := pow_le_pow_left₀ (norm_nonneg _) hz 2
    simpa only [one_pow,mul_one] using mul_le_mul_of_nonneg_left hZ (by positivity : 0≤3*(W:ℝ))
  have hNeg : -(3*(W:ℝ))*‖z‖^2 = -C := neg_mul ..
  unfold gaussianRowExpFactor
  rw [hNeg]
  change |Real.exp (-C*(r⁻¹)^2)-Real.exp (-C*(s⁻¹)^2)|≤_
  refine (abs_exp_sub_exp_le_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC) (sq_nonneg _))
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC) (sq_nonneg _))).trans ?_
  rw [← mul_sub,abs_mul,abs_neg,abs_of_nonneg hC]
  have h := (abs_inv_sq_sub_inv_sq_le ha hb).trans
    (mul_le_mul_of_nonneg_left (abs_gaussianRowNorm_sub_le a b) (by norm_num : (0:ℝ)≤2))
  exact (mul_le_mul hC' h (abs_nonneg _) (by positivity)).trans_eq (by change _=6*(W:ℝ)*d; ring)

theorem gaussianRowSpectralVariance_eq_rowNorm_sq {J : Type*} [Fintype J] {W ℓ : ℕ} (hW : 0<W)
    (A : BandMatrix W ℓ) (z : ℂ) (a : Site W ℓ) (e : J ↪ Site W ℓ) :
    gaussianRowSpectralVariance ((6*(W:ℝ≥0))⁻¹) A z a e =
      (gaussianRowNorm (fun j ↦ pinnedRowCandidate A z a (e j)))^2/(3*(W:ℝ)) := by
  unfold gaussianRowSpectralVariance gaussianRowActionVariance
  rw [gaussianRowNorm_sq]
  simp only [NNReal.coe_sum,NNReal.coe_mul,NNReal.coe_inv,NNReal.coe_ofNat,NNReal.coe_natCast,
    NNReal.coe_pow,coe_nnnorm,← Finset.mul_sum]
  field_simp [show (W:ℝ)≠0 by positivity]
  ring

theorem gaussianRowExpFactor_eq_markedFactor {J : Type*} [Fintype J] {W ℓ : ℕ} (hW : 0<W)
    (A : BandMatrix W ℓ) (z : ℂ) (a : Site W ℓ) (e : J ↪ Site W ℓ)
    (ha : 0<gaussianRowNorm (fun j ↦ pinnedRowCandidate A z a (e j))) :
    gaussianRowExpFactor W z (fun j ↦ pinnedRowCandidate A z a (e j)) =
      Real.exp (-‖z‖^2/gaussianRowSpectralVariance ((6*(W:ℝ≥0))⁻¹) A z a e) := by
  rw [gaussianRowExpFactor,gaussianRowSpectralVariance_eq_rowNorm_sq hW]
  congr 1
  let v := gaussianRowNorm (fun j ↦ pinnedRowCandidate A z a (e j))
  change -(3*(W:ℝ))*‖z‖^2*(v⁻¹)^2= -‖z‖^2/(v^2/(3*(W:ℝ)))
  have hv : 0<v := ha
  field_simp [hv.ne',show (W:ℝ)≠0 by positivity]

end NHBandPoisson
