module

public import NHBandPoisson.CrossoverCompactHeatMixing
public import NHBandPoisson.CrossoverCompactBridgePrefixDensity
public import NHBandPoisson.CrossoverCompactBridgeSchedulePathLaw

/-! A remote closing condition has exponentially small effect on the
entire observed prefix, independently of its length and mesh size. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped BigOperators Topology ENNReal

namespace NHBandPoisson

local notation "U[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

theorem abs_ginibreUnitaryHeatReal_sub_one_le {k : ℕ} {t : ℝ} (ht : 1≤t) (u : U[k]) :
    |ginibreUnitaryHeatReal k t u-1|≤ginibreUnitarySpectralHeatPeak k 1*Real.exp (-((t-1)*(k:ℝ)/2)) := by
  have h := Complex.abs_re_le_norm (ginibreUnitarySpectralHeat k t u-1)
  exact h.trans (((ginibreUnitarySpectralHeat k t-1).norm_coe_le_norm u).trans
    (norm_ginibreUnitarySpectralHeat_sub_one_le ht))

theorem abs_crossoverCompactBridgeReturnDensity_sub_one_le (k : ℕ) {r T : ℝ}
    (hr : 1≤r) (hT : r≤T) (u : U[k]) :
    |1-(crossoverCompactBridgeReturnDensity k r T u).toReal| ≤
      2*ginibreUnitarySpectralHeatPeak k 1*Real.exp (-((r-1)*(k:ℝ)/2)) := by
  let E (x : ℝ) := ginibreUnitarySpectralHeatPeak k 1*Real.exp (-((x-1)*(k:ℝ)/2))
  let p := ginibreUnitaryHeatReal k r u⁻¹
  let q := ginibreUnitaryHeatReal k T 1
  have hr' : 0<r := zero_lt_one.trans_le hr
  have ht' := hr'.trans_le hT
  have hq : 1≤q := by
    have h := (summable_ginibreWeylModeDimension_sq_mul_heat k T ht').le_tsum (ginibreWeylTrivialMode k) (fun _ _ ↦ by positivity)
    dsimp only [q,ginibreUnitaryHeatReal]
    rw [ginibreUnitarySpectralHeat_one T ht',Complex.ofReal_re]
    unfold ginibreUnitarySpectralHeatPeak
    simpa only [ginibreWeylTrivialMode_dimension,ginibreWeylTrivialMode_energy,one_pow,mul_zero,Real.exp_zero,one_mul] using h
  have he : E T≤E r := by
    apply mul_le_mul_of_nonneg_left _ (ginibreUnitarySpectralHeatPeak_pos k 1 zero_lt_one).le
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hT) (Nat.cast_nonneg (α:=ℝ) k)]
  have hDiff : |q-p|≤E r+E r :=
    (abs_sub_le q 1 p).trans (add_le_add ((abs_ginibreUnitaryHeatReal_sub_one_le (hr.trans hT) 1).trans he)
      (by rw [abs_sub_comm]; exact abs_ginibreUnitaryHeatReal_sub_one_le hr u⁻¹))
  have hReal : (crossoverCompactBridgeReturnDensity k r T u).toReal=q⁻¹*p := by
    simp only [crossoverCompactBridgeReturnDensity,ginibreSpectralHeatKernel,ENNReal.toReal_mul,ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (ginibreUnitaryHeatReal_nonneg _ hr' _),ENNReal.toReal_ofReal (ginibreUnitaryHeatReal_nonneg _ ht' _),q,p]
  have hqp := zero_lt_one.trans_le hq
  rw [hReal,show 1-q⁻¹*p=(q-p)/q by field_simp,abs_div,abs_of_pos hqp]
  exact ((div_le_self (abs_nonneg _) hq).trans hDiff).trans_eq (by dsimp [E]; ring)

theorem tvDist_crossoverCompactBridge_prefix_le (k m n : ℕ) {t : ℝ} (ht : 0<t)
    (hr : 1≤(n+1:ℝ)*t) :
    let P (x : Fin (m+n+1)→U[k]) (i : Fin m) := x (Fin.castSucc (Fin.castAdd n i))
    let μ := Measure.pi (fun _ : Fin m ↦ H[k].withDensity (ginibreSpectralHeatKernel k t))
    tvDist ((ginibreSpectralHeatBridge k t (m+n)).map P) μ ≤
      2*ginibreUnitarySpectralHeatPeak k 1*Real.exp (-(((n+1:ℝ)*t-1)*(k:ℝ)/2)) := by
  intro P μ
  let r := (n+1:ℝ)*t
  let T := ((m+n+1:ℕ):ℝ)*t
  let D := crossoverCompactBridgeReturnDensity k r T ∘ ginibreOrderedFinProduct (n:=m)
  have hD : Measurable D := (measurable_crossoverCompactBridgeReturnDensity k r T).comp (measurable_ginibreOrderedFinProduct m)
  have hP : Measurable P := measurable_pi_iff.mpr (fun _ ↦ measurable_pi_apply _)
  have hEq : (ginibreSpectralHeatBridge k t (m+n)).map P=μ.withDensity D :=
    map_crossoverCompactBridge_prefix k m n ht
  let :=  isProbabilityMeasure_ginibreSpectralHeatBridge k ht (m+n)
  let :=  isProbabilityMeasure_ginibreSpectralHeatStep k t ht
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hMass : (∫⁻ x,D x ∂μ)=1 := by
    have h := congrArg (fun M : Measure (Fin m→U[k]) ↦ M univ) hEq
    simpa only [Measure.map_apply hP MeasurableSet.univ,preimage_univ,measure_univ,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] using h.symm
  have hInt : Integrable D μ := ⟨hD.aestronglyMeasurable,by
    change (∫⁻ x, ‖D x‖ₑ ∂μ)<⊤
    simpa only [enorm_eq_self,hMass] using (ENNReal.one_lt_top)⟩
  rw [hEq,tvDist_withDensity_self_eq_integral hInt]
  have hTime : r≤T := by
    apply mul_le_mul_of_nonneg_right _ ht.le
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have h := integral_mono_of_nonneg (μ:=μ) (Eventually.of_forall fun _ ↦ abs_nonneg _)
    (integrable_const (2*ginibreUnitarySpectralHeatPeak k 1*Real.exp (-((r-1)*(k:ℝ)/2))))
    (Eventually.of_forall fun x ↦ abs_crossoverCompactBridgeReturnDensity_sub_one_le k hr hTime (ginibreOrderedFinProduct x))
  simpa only [D,Function.comp_apply,r,integral_const,probReal_univ,one_smul] using h

end NHBandPoisson
