module

public import NHBandPoisson.GrowingDensityPinnedPrefactor
public import NHBandPoisson.GrowingDensityRadialBetaGlobal
public import NHBandPoisson.GrowingDensityPinConditionalGibbs

/-! Integrating the pin direction in the two-branch density gives the
explicit marginal factor and conditional beta response. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal Interval

namespace NHBandPoisson

def growingDensityBetaBranchIntegral (k : ℕ) (D T t : ℝ) : ℝ :=
  D*growingDensityPinBetaMoment k 1 t+
    T*(growingDensityPinBetaMoment k 0 t-growingDensityPinBetaMoment k 1 t)

theorem growingDensityBetaBranchIntegral_eq (k : ℕ) (D T t : ℝ) (hT : T≠0) :
    growingDensityBetaBranchIntegral k D T t=
      T*(growingDensityPinBetaMoment k 0 t+(D/T-1)*growingDensityPinBetaMoment k 1 t) := by
  unfold growingDensityBetaBranchIntegral
  field_simp [hT]
  ring

theorem growingDensityBetaBranchIntegral_pos (k : ℕ) {D T t : ℝ} (hD : 0≤D) (hT : 0<T) :
    0<growingDensityBetaBranchIntegral k D T t := by
  rw [growingDensityBetaBranchIntegral_eq k D T t hT.ne']
  exact mul_pos hT (growingDensityPinBeta_weight_normalizer_pos k (by linarith [div_nonneg hD hT.le]))

theorem growingDensityBetaBranchIntegral_zero (k : ℕ) (D T : ℝ) (hT : T≠0) :
    growingDensityBetaBranchIntegral k D T 0=T*(1+(D/T-1)/((k:ℝ)+2)) := by
  have h0 : growingDensityPinBetaMoment k 0 0=1 := by
    simpa [growingDensityPinBetaMoment] using integral_growingDensityPinBeta k
  have h1 : growingDensityPinBetaMoment k 1 0=1/((k:ℝ)+2) := by
    simpa [growingDensityPinBetaMoment] using integral_growingDensityPinBeta_mul k
  rw [growingDensityBetaBranchIntegral_eq k D T 0 hT,h0,h1,mul_one_div]

theorem lintegral_growingDensityBetaBranch (k : ℕ) {D T : ℝ}
    (hD : 0≤D) (hT : 0<T) (s : ℝ) :
    (∫⁻ u in Ioo (0:ℝ) 1,ENNReal.ofReal (growingDensityPinBeta k u)*
      ENNReal.ofReal (Real.exp (((k:ℝ)+2)*s*u))*
      (ENNReal.ofReal u*ENNReal.ofReal D+ENNReal.ofReal (1-u)*ENNReal.ofReal T))=
      ENNReal.ofReal (growingDensityBetaBranchIntegral k D T s) := by
  let v := D/T-1
  let f (u : ℝ) := growingDensityPinBeta k u*(1+v*u)*Real.exp (((k:ℝ)+2)*s*u)
  let g (u : ℝ) := T*f u
  have hf : Continuous f := by unfold f growingDensityPinBeta; fun_prop
  have hg : Continuous g := hf.const_mul T
  have he (u : ℝ) : T*(1+v*u)=u*D+(1-u)*T := by
    unfold v
    field_simp [hT.ne']
    ring
  have hβ (u : ℝ) (hu : u∈Ioo (0:ℝ) 1) : 0≤growingDensityPinBeta k u := by
    unfold growingDensityPinBeta
    exact mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hu.2.le) _)
  calc
    _ = ∫⁻ u in Ioo (0:ℝ) 1,ENNReal.ofReal (g u) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hD' : 0≤u*D := mul_nonneg hu.1.le hD
      have hT' : 0≤(1-u)*T := mul_nonneg (sub_nonneg.mpr hu.2.le) hT.le
      have hβ' : 0≤growingDensityPinBeta k u*Real.exp (((k:ℝ)+2)*s*u) :=
        mul_nonneg (hβ u hu) (Real.exp_nonneg _)
      rw [← ENNReal.ofReal_mul hu.1.le,← ENNReal.ofReal_mul (sub_nonneg.mpr hu.2.le),
        ← ENNReal.ofReal_add hD' hT',
        ← ENNReal.ofReal_mul (hβ u hu),← ENNReal.ofReal_mul hβ']
      unfold g f
      congr 1
      rw [← he u]
      ring
    _ = ENNReal.ofReal (∫ u in Ioo (0:ℝ) 1,g u) := by
      symm
      apply ofReal_integral_eq_lintegral_ofReal
      · exact (hg.integrableOn_Icc).mono_set Ioo_subset_Icc_self
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        unfold g f
        rw [show T*(growingDensityPinBeta k u*(1+v*u)*Real.exp (((k:ℝ)+2)*s*u))=
          growingDensityPinBeta k u*Real.exp (((k:ℝ)+2)*s*u)*(T*(1+v*u)) by ring,he u]
        exact mul_nonneg (mul_nonneg (hβ u hu) (Real.exp_nonneg _))
          (add_nonneg (mul_nonneg hu.1.le hD) (mul_nonneg (sub_nonneg.mpr hu.2.le) hT.le))
    _ = _ := by
      rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one]
      unfold g
      rw [intervalIntegral.integral_const_mul]
      unfold f
      rw [growingDensityPinBeta_weight_normalizer,growingDensityBetaBranchIntegral_eq k D T s hT.ne']

/-- The exact positive prefactor of the normalized increment marginal. -/
def growingDensityPinnedMarginalPrefactor (k : ℕ) {n : ℕ} (r : Fin (n+1))
    (q : ℝ) (y : Fin n→ℝ) : ℝ :=
  growingDensityBetaBranchIntegral k (growingDensityPinnedBranchPrefactor (k+2) r false q y)
    (growingDensityPinnedBranchPrefactor (k+2) r true q y) (growingDensityIncrementTilt r q y)

def growingDensityPinnedBranchRatio (k : ℕ) {n : ℕ} (r : Fin (n+1))
    (q : ℝ) (y : Fin n→ℝ) : ℝ :=
  growingDensityPinnedBranchPrefactor (k+2) r false q y/
    growingDensityPinnedBranchPrefactor (k+2) r true q y-1

theorem measurable_growingDensityPinnedBranchPrefactor {W n : ℕ} (hW : 2≤W) (r : Fin (n+1))
    (transverse : Bool) {q δ : ℝ} (hδ : 0<δ) (hq : q∈Icc 0 (1-δ)) (hWide : 12≤δ*(W:ℝ)) :
    Measurable (growingDensityPinnedBranchPrefactor W r transverse q) := by
  have h := (continuous_log_growingDensityPinnedBranchPrefactor hW r transverse hq.1 hδ hq.2 hWide).measurable
  have he : Real.exp ∘ (fun x ↦ Real.log (growingDensityPinnedBranchPrefactor W r transverse q x))=
      growingDensityPinnedBranchPrefactor W r transverse q := by
    funext x
    exact Real.exp_log (growingDensityPinnedBranchPrefactor_pos hW r transverse hq.1 hδ hq.2 hWide x)
  rw [← he]
  exact Real.continuous_exp.measurable.comp h

theorem growingDensityPinnedMarginalPrefactor_pos (k : ℕ) {n : ℕ} (r : Fin (n+1))
    {q δ : ℝ} (hδ : 0<δ) (hq : q∈Icc 0 (1-δ)) (hWide : 12≤δ*((k:ℝ)+2)) (y : Fin n→ℝ) :
    0<growingDensityPinnedMarginalPrefactor k r q y := by
  have hWide' : 12≤δ*((k+2:ℕ):ℝ) := by simpa only [Nat.cast_add,Nat.cast_ofNat] using hWide
  apply growingDensityBetaBranchIntegral_pos
  · exact (growingDensityPinnedBranchPrefactor_pos (by omega) r false hq.1 hδ hq.2 hWide' y).le
  · exact growingDensityPinnedBranchPrefactor_pos (by omega) r true hq.1 hδ hq.2 hWide' y

theorem measurable_growingDensityPinnedMarginalPrefactor (k : ℕ) {n : ℕ} (r : Fin (n+1))
    {q δ : ℝ} (hδ : 0<δ) (hq : q∈Icc 0 (1-δ)) (hWide : 12≤δ*((k:ℝ)+2)) :
    Measurable (growingDensityPinnedMarginalPrefactor k r q) := by
  have hWide' : 12≤δ*((k+2:ℕ):ℝ) := by simpa only [Nat.cast_add,Nat.cast_ofNat] using hWide
  have hD := measurable_growingDensityPinnedBranchPrefactor (by omega) r false hδ hq hWide'
  have hT := measurable_growingDensityPinnedBranchPrefactor (by omega) r true hδ hq hWide'
  have hI (a : ℕ) := (measurable_growingDensityPinBetaMoment k a).comp
    (measurable_growingDensityIncrementTilt r q)
  exact (hD.mul (hI 1)).add (hT.mul ((hI 0).sub (hI 1)))

theorem measurable_growingDensityPinnedBranchRatio (k : ℕ) {n : ℕ} (r : Fin (n+1))
    {q δ : ℝ} (hδ : 0<δ) (hq : q∈Icc 0 (1-δ)) (hWide : 12≤δ*((k:ℝ)+2)) :
    Measurable (growingDensityPinnedBranchRatio k r q) := by
  have hWide' : 12≤δ*((k+2:ℕ):ℝ) := by simpa only [Nat.cast_add,Nat.cast_ofNat] using hWide
  have hD := measurable_growingDensityPinnedBranchPrefactor (by omega) r false hδ hq hWide'
  have hT := measurable_growingDensityPinnedBranchPrefactor (by omega) r true hδ hq hWide'
  exact (hD.div hT).sub_const _

end NHBandPoisson
