module

public import NHBandPoisson.GinibreHaarFreeIncrements
public import NHBandPoisson.GinibreRingAngularLower

/-! The cyclic angular weight is controlled by the independent free increments. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators ComplexOrder ENNReal

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin k
local notation "J" => Fin (l+1)
local notation "U" => ComplexUnitary F
local notation "M" => Matrix F F ℂ

def ginibreRingAngularIncrement (Y : J → U) (i : J) : U :=
  (Y i)⁻¹*Y (finRotate (l+1) i)

def ginibreAngularStepEnergy (V : U) : ℝ :=
  ginibreHilbertSchmidtSq (V.val-1)

theorem ginibreAngularStepEnergy_nonneg (V : U) : 0 ≤ ginibreAngularStepEnergy V :=
  (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self (V.val-1)).trace_nonneg).1

private theorem ginibreHilbertSchmidtSq_adjoint (A : M) :
    ginibreHilbertSchmidtSq Aᴴ = ginibreHilbertSchmidtSq A := by
  simp only [ginibreHilbertSchmidtSq,Matrix.conjTranspose_conjTranspose]
  rw [Matrix.trace_mul_comm A Aᴴ]

theorem ginibreAngularStepEnergy_inv (V : U) :
    ginibreAngularStepEnergy V⁻¹ = ginibreAngularStepEnergy V := by
  change ginibreHilbertSchmidtSq (V.valᴴ-1) = ginibreHilbertSchmidtSq (V.val-1)
  rw [← Matrix.conjTranspose_one,← Matrix.conjTranspose_sub,ginibreHilbertSchmidtSq_adjoint]
  rw [Matrix.conjTranspose_one]

theorem ginibreRingAngularGap_eq_energies (Y : J → U) (i : J) :
    ginibreRingAngularGap Y i =
      ginibreAngularStepEnergy (ginibreRingAngularIncrement Y ((finRotate (l+1)).symm i)) +
      ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) := by
  have h : (ginibreRingAngularIncrement Y i)⁻¹ = (Y (finRotate (l+1) i))⁻¹*Y i := by
    simp [ginibreRingAngularIncrement]
  unfold ginibreRingAngularGap
  rw [show ginibreHilbertSchmidtSq (((Y (finRotate (l+1) i))⁻¹*Y i).val-1) =
    ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) from
      h ▸ ginibreAngularStepEnergy_inv (ginibreRingAngularIncrement Y i)]
  simp [ginibreAngularStepEnergy,ginibreRingAngularIncrement]

theorem sum_ginibreRingAngularGap (Y : J → U) :
    (∑ i, ginibreRingAngularGap Y i) =
      2*∑ i, ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) := by
  simp_rw [ginibreRingAngularGap_eq_energies,Finset.sum_add_distrib]
  rw [Equiv.sum_comp (finRotate (l+1)).symm (fun i ↦ ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i)),
    two_mul]

private theorem ginibreRingAngularIncrement_castSucc (Y : J → U) (i : Fin l) :
    ginibreRingAngularIncrement Y i.castSucc = (Y i.castSucc)⁻¹*Y i.succ := by
  have h : finRotate (l+1) i.castSucc = i.succ := by
    apply Fin.ext
    rw [coe_finRotate_of_ne_last]
    · rfl
    · intro he
      have hh := congrArg Fin.val he
      simp only [Fin.val_castSucc,Fin.val_last] at hh
      omega
  simp only [ginibreRingAngularIncrement,h]

def ginibreHaarAngularStep (t : ℝ) (V : U) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-t*ginibreAngularStepEnergy V))

theorem measurable_ginibreHaarAngularStep (t : ℝ) :
    Measurable (ginibreHaarAngularStep (k:=k) t) := by
  have hSub : Continuous (fun V : U ↦ V.val-(1:M)) := continuous_subtype_val.sub continuous_const
  have hGram : Continuous (fun V : U ↦ (V.val-(1:M))ᴴ*(V.val-(1:M))) :=
    hSub.matrix_conjTranspose.matrix_mul hSub
  exact ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp
    ((Complex.continuous_re.comp hGram.matrix_trace).const_mul (-t))).measurable)

/-- Dropping the single closing increment bounds the cyclic angular integral by a free product. -/
theorem lintegral_ginibreRingAngularPenalty_le (t : ℝ) (ht : 0 ≤ t) :
    (∫⁻ Y : J → U, ENNReal.ofReal (Real.exp (-t*(∑ i, ginibreRingAngularGap Y i)))
      ∂Measure.pi (fun _ : J ↦ complexUnitaryHaar F)) ≤
      (∫⁻ V : U, ginibreHaarAngularStep (2*t) V ∂complexUnitaryHaar F)^l := by
  calc
    _ ≤ ∫⁻ Y : J → U, ∏ i : Fin l, ginibreHaarAngularStep (2*t) ((Y i.castSucc)⁻¹*Y i.succ)
        ∂Measure.pi (fun _ : J ↦ complexUnitaryHaar F) := by
      apply lintegral_mono
      intro Y
      have hSum : (∑ i : Fin l, ginibreAngularStepEnergy ((Y i.castSucc)⁻¹*Y i.succ)) ≤
          ∑ i : J, ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) := by
        simp_rw [← ginibreRingAngularIncrement_castSucc Y]
        rw [Fin.sum_univ_castSucc]
        exact le_add_of_nonneg_right (ginibreAngularStepEnergy_nonneg _)
      change ENNReal.ofReal (Real.exp (-t*(∑ i, ginibreRingAngularGap Y i))) ≤
        ∏ i : Fin l, ginibreHaarAngularStep (2*t) ((Y i.castSucc)⁻¹*Y i.succ)
      rw [sum_ginibreRingAngularGap]
      unfold ginibreHaarAngularStep
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ Real.exp_nonneg _),
        ← Real.exp_sum,← Finset.mul_sum]
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      rw [← mul_assoc,show -t*2=-(2*t) by ring]
      exact mul_le_mul_of_nonpos_left hSum (by linarith)
    _ = _ := lintegral_ginibrePathIncrements_prod _ l _ (measurable_ginibreHaarAngularStep _)

end NHBandPoisson
