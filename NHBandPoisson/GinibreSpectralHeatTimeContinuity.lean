module

public import NHBandPoisson.GinibreSpectralHeatBridge
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! The spectral heat kernel is continuous in positive time in the
uniform norm on the unitary group. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology BigOperators

namespace NHBandPoisson

set_option maxHeartbeats 4200000 in
theorem continuousAt_ginibreUnitarySpectralHeat (k : ℕ) {τ : ℝ} (hτ : 0<τ) :
    ContinuousAt (ginibreUnitarySpectralHeat k) τ := by
  let U := ComplexUnitary (Fin k)
  let s := τ/2
  let T := τ+1
  let Z := ginibreWeylZeroEnergy k / 2
  let C := Real.exp ((T-s)*Z)
  have hs : 0<s := half_pos hτ
  have hZ : 0≤Z := by unfold Z ginibreWeylZeroEnergy; positivity
  have hTerm (a : GinibreWeylMode k) : Continuous (fun t : ℝ ↦ ginibreWeylHeatTerm t a) := by
    let χ : C(U,ℂ) := ⟨ginibreWeylModeCharacter a,continuous_ginibreWeylModeCharacter a⟩
    have hC : Continuous (fun t : ℝ ↦ ginibreWeylHeatCoefficient t a) :=
      Complex.continuous_ofReal.comp (continuous_const.mul
        (Real.continuous_exp.comp (continuous_neg.mul_const (ginibreWeylModeEnergy a))))
    have h := continuous_smul.comp (hC.prodMk (continuous_const (y:=χ)))
    exact h.congr (fun _ ↦ rfl)
  have hS := (summable_ginibreWeylModeDimension_sq_mul_heat k s hs).mul_left C
  have hDom (a : GinibreWeylMode k) (t : ℝ) (ht : t∈Icc s T) :
      ‖ginibreWeylHeatTerm t a‖≤C*(ginibreWeylModeDimension a^2*Real.exp (-s*ginibreWeylModeEnergy a)) := by
    have hE : -ginibreWeylModeEnergy a≤Z := by
      unfold ginibreWeylModeEnergy Z
      linarith [Finset.sum_nonneg (fun i (_ : i∈Finset.univ) ↦
        sq_nonneg ((a.val i:ℝ)-ginibreWeylFrequencyCenter k))]
    have hB : -(t-s)*ginibreWeylModeEnergy a≤(T-s)*Z := by
      calc
        _ = (t-s)*(-ginibreWeylModeEnergy a) := by ring
        _ ≤ (t-s)*Z := mul_le_mul_of_nonneg_left hE (sub_nonneg.mpr ht.1)
        _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 s) hZ
    refine (norm_ginibreWeylHeatTerm_le t a).trans ?_
    have hExp : Real.exp (-t*ginibreWeylModeEnergy a)≤
        C*Real.exp (-s*ginibreWeylModeEnergy a) := by
      rw [show -t*ginibreWeylModeEnergy a=-(t-s)*ginibreWeylModeEnergy a+
          -s*ginibreWeylModeEnergy a by ring,Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hB) (Real.exp_nonneg _)
    calc
      _ ≤ ginibreWeylModeDimension a^2*(C*Real.exp (-s*ginibreWeylModeEnergy a)) :=
        mul_le_mul_of_nonneg_left hExp (sq_nonneg _)
      _ = _ := by ring
  have hCont := continuousOn_tsum (fun a ↦ (hTerm a).continuousOn) hS hDom
  exact hCont.continuousAt (Icc_mem_nhds (half_lt_self hτ) (lt_add_one τ))

theorem continuousAt_ginibreUnitaryHeatReal_joint (k : ℕ)
    (p : ℝ×ComplexUnitary (Fin k)) (hp : 0<p.1) :
    ContinuousAt (fun q : ℝ×ComplexUnitary (Fin k) ↦ ginibreUnitaryHeatReal k q.1 q.2) p := by
  have hAt := (continuousAt_ginibreUnitarySpectralHeat k hp).comp continuous_fst.continuousAt
  have h := continuous_eval.continuousAt.comp (hAt.prodMk continuous_snd.continuousAt)
  exact Complex.continuous_re.continuousAt.comp h

theorem continuousAt_ginibreSpectralHeatKernel_joint (k : ℕ)
    (p : ℝ×ComplexUnitary (Fin k)) (hp : 0<p.1) :
    ContinuousAt (fun q : ℝ×ComplexUnitary (Fin k) ↦ ginibreSpectralHeatKernel k q.1 q.2) p :=
  ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_ginibreUnitaryHeatReal_joint k p hp)

end NHBandPoisson
