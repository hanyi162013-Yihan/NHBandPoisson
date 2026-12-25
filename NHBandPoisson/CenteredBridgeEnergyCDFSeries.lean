module

public import NHBandPoisson.CenteredBridgeEnergyCDFTransform
public import NHBandPoisson.UniformRealDistributionConvergence
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Local uniform convergence upgrades the Laplace identification
to a pointwise formula at every positive threshold. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem centeredBridgeEnergyCDFSeriesParameter_sq_sub_ge (q : ℝ) (n : ℕ) :
    (quadraticRingCenteredBridgeEnergyRootScale q)^2*n ≤
      (centeredBridgeEnergyCDFSeriesParameter q n)^2-(centeredBridgeEnergyCDFSeriesParameter q 0)^2 := by
  unfold centeredBridgeEnergyCDFSeriesParameter
  simp only [Nat.cast_zero, mul_zero, zero_add, one_mul]
  have he : ((2*(n:ℝ)+1)*quadraticRingCenteredBridgeEnergyRootScale q/2)^2 -
      (quadraticRingCenteredBridgeEnergyRootScale q/2)^2 =
      (quadraticRingCenteredBridgeEnergyRootScale q)^2*n +
        ((n:ℝ)*quadraticRingCenteredBridgeEnergyRootScale q)^2 := by ring
  rw [he]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem reciprocalGaussianHalfPowerKernel_continuousOn_Ioi (b : ℝ) :
    ContinuousOn (reciprocalGaussianHalfPowerKernel b) (Ioi 0) := by
  have hS : ContinuousOn (fun x : ℝ ↦ Real.sqrt Real.pi * Real.sqrt x) (Ioi 0) :=
    (Real.continuous_sqrt.const_mul _).continuousOn
  have hI := hS.inv₀ fun x hx ↦ by positivity [show 0 < x from hx,Real.pi_pos]
  have hE : ContinuousOn (fun x : ℝ ↦ Real.exp (-b^2/x)) (Ioi 0) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.div continuousOn_id
      fun x hx ↦ (show 0 < x from hx).ne')
  refine (hI.mul hE).congr ?_
  intro x hx
  rw [reciprocalGaussianHalfPowerKernel,ite_eq_left (show 0 < x from hx)]
  rfl

private theorem reciprocalGaussianHalfPowerKernel_le_geometric
    {q : ℝ} (hq : q < 1) {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hax : a ≤ x) (hxb : x ≤ b)
    (n : ℕ) :
    ‖reciprocalGaussianHalfPowerKernel (centeredBridgeEnergyCDFSeriesParameter q n) x‖ ≤
      (Real.sqrt Real.pi*Real.sqrt a)⁻¹*
        (Real.exp (-(quadraticRingCenteredBridgeEnergyRootScale q)^2/b))^n := by
  let d := quadraticRingCenteredBridgeEnergyRootScale q
  let v := centeredBridgeEnergyCDFSeriesParameter q n
  have hd : 0 < d := quadraticRingCenteredBridgeEnergyRootScale_pos hq
  have hx : 0 < x := ha.trans_le hax
  have hv : d^2*n ≤ v^2 := (centeredBridgeEnergyCDFSeriesParameter_sq_sub_ge q n).trans
    (sub_le_self _ (sq_nonneg _))
  have hS : (Real.sqrt Real.pi*Real.sqrt x)⁻¹ ≤ (Real.sqrt Real.pi*Real.sqrt a)⁻¹ :=
    inv_anti₀ (by positivity [Real.pi_pos]) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hax) (by positivity))
  have hV : d^2*n/b ≤ v^2/x :=
    (div_le_div_of_nonneg_right hv hb.le).trans
      (div_le_div_of_nonneg_left (sq_nonneg v) hx hxb)
  have hE : Real.exp (-v^2/x) ≤ (Real.exp (-d^2/b))^n := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    rw [show (n:ℝ)*(-d^2/b) = -(d^2*n/b) by ring,neg_div]
    exact neg_le_neg hV
  rw [Real.norm_of_nonneg (reciprocalGaussianHalfPowerKernel_nonneg _ _),
    reciprocalGaussianHalfPowerKernel,ite_eq_left hx]
  exact mul_le_mul hS hE (Real.exp_nonneg _) (inv_nonneg.mpr (by positivity))

private theorem continuousOn_tsum_centeredBridgeEnergyCDFKernels {q : ℝ} (hq : q < 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (fun x ↦ ∑' n : ℕ, reciprocalGaussianHalfPowerKernel
      (centeredBridgeEnergyCDFSeriesParameter q n) x) (Ioo a b) := by
  let r := Real.exp (-(quadraticRingCenteredBridgeEnergyRootScale q)^2/b)
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (neg_neg_of_pos (sq_pos_of_pos (quadraticRingCenteredBridgeEnergyRootScale_pos hq))) hb)
  apply continuousOn_tsum
    (fun n ↦ (reciprocalGaussianHalfPowerKernel_continuousOn_Ioi _).mono
      (fun _ hx ↦ ha.trans hx.1))
    ((summable_geometric_of_lt_one (Real.exp_nonneg _) hr).mul_left (Real.sqrt Real.pi*Real.sqrt a)⁻¹)
  intro n x hx
  exact reciprocalGaussianHalfPowerKernel_le_geometric hq ha hb hx.1.le hx.2.le n

private theorem centeredBridgeEnergyCDFSeries_toReal {q : ℝ} (hq : q < 1) {x : ℝ} (hx : 0 < x) :
    (centeredBridgeEnergyCDFSeries q x).toReal =
      2*quadraticRingCenteredBridgeEnergyRootScale q *
        ∑' n : ℕ, reciprocalGaussianHalfPowerKernel (centeredBridgeEnergyCDFSeriesParameter q n) x := by
  let r := Real.exp (-(quadraticRingCenteredBridgeEnergyRootScale q)^2/x)
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (neg_neg_of_pos (sq_pos_of_pos (quadraticRingCenteredBridgeEnergyRootScale_pos hq))) hx)
  have hS : Summable (fun n : ℕ ↦ reciprocalGaussianHalfPowerKernel (centeredBridgeEnergyCDFSeriesParameter q n) x) :=
    ((summable_geometric_of_lt_one (Real.exp_nonneg _) hr).mul_left
      (Real.sqrt Real.pi*Real.sqrt x)⁻¹).of_norm_bounded
        (reciprocalGaussianHalfPowerKernel_le_geometric hq hx hx le_rfl le_rfl)
  have hK (n : ℕ) : 0 ≤ reciprocalGaussianHalfPowerKernel (centeredBridgeEnergyCDFSeriesParameter q n) x :=
    reciprocalGaussianHalfPowerKernel_nonneg _ _
  have hd : 0 ≤ 2*quadraticRingCenteredBridgeEnergyRootScale q :=
    mul_nonneg (by norm_num) (quadraticRingCenteredBridgeEnergyRootScale_pos hq).le
  rw [centeredBridgeEnergyCDFSeries,ENNReal.toReal_mul,ENNReal.toReal_ofReal hd,
    ← ENNReal.ofReal_tsum_of_nonneg hK hS, ENNReal.toReal_ofReal (tsum_nonneg hK)]

theorem cdf_quadraticRingCenteredBridgeEnergyLaw_eq_tsum {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    {x : ℝ} (hx : 0 < x) :
    cdf (quadraticRingCenteredBridgeEnergyLaw q hq hq' : Measure ℝ) x =
      2*quadraticRingCenteredBridgeEnergyRootScale q/(Real.sqrt Real.pi*Real.sqrt x) *
        ∑' n : ℕ, Real.exp (-(centeredBridgeEnergyCDFSeriesParameter q n)^2/x) := by
  let P := (quadraticRingCenteredBridgeEnergyLaw q hq hq' : Measure ℝ)
  let d := quadraticRingCenteredBridgeEnergyRootScale q
  let b := centeredBridgeEnergyCDFSeriesParameter q
  let K (n : ℕ) := reciprocalGaussianHalfPowerKernel (b n)
  let J (t : ℝ) := 2*d*∑' n, K n t
  let U := Ioo (x/2) (2*x)
  have hU : IsOpen U := isOpen_Ioo
  have hxU : x ∈ U := by change x/2 < x ∧ x < 2*x; constructor <;> linarith
  have hNull := measure_quadraticRingCenteredBridgeEnergyLaw_singleton hq hq'
  have hF : ContinuousOn (cdf P) U := (continuous_cdf_of_singletons_null P hNull).continuousOn
  have hJ : ContinuousOn J U :=
    (continuousOn_tsum_centeredBridgeEnergyCDFKernels hq' (by positivity) (by positivity)).const_mul _
  have hAe : cdf P =ᵐ[volume.restrict U] J := by
    filter_upwards [ae_restrict_of_ae (ae_quadraticRingCenteredBridgeEnergyLaw_Iio_eq_CDFSeries hq hq'),
      ae_restrict_mem hU.measurableSet] with t ht htU
    have ht₀ : 0 < t := (show 0 < x/2 by positivity).trans htU.1
    have hP : P (Iic t) = P (Iio t) := (measure_congr (Iio_ae_eq_Iic' (hNull t))).symm
    rw [cdf_eq_real,measureReal_def,hP,ht,centeredBridgeEnergyCDFSeries_toReal hq' ht₀]
  have hEq := Measure.eqOn_open_of_ae_eq hAe hU hF hJ hxU
  change cdf P x = 2*d/(Real.sqrt Real.pi*Real.sqrt x) *
    ∑' n : ℕ, Real.exp (-(b n)^2/x)
  rw [hEq]
  unfold J K
  simp_rw [reciprocalGaussianHalfPowerKernel,ite_eq_left hx]
  rw [tsum_mul_left,← mul_assoc,div_eq_mul_inv]

end NHBandPoisson
