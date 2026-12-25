module

public import NHBandPoisson.GinibreConeSimplexDisintegration
public import NHBandPoisson.GinibreCayleyMeasurable

/-! The marked positive frame action is congruence invariant and has a finite anchored partition. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Filter
open scoped ENNReal ComplexOrder

namespace NHBandPoisson

variable {k n : ℕ}
local notation "I" => Fin (n+1)
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "X" => HermitianMatrixCoordinates k
local notation "F" => (I → M)

theorem frameMassMarkedAction_congruence {T : M} (hT : T.PosDef)
    (A B : F) (hA : ∀ i, (A i).PosDef) (hB : ∀ i, (B i).PosDef) (q : ℝ) :
    frameMassMarkedAction (fun i ↦ T*A i*Tᴴ) (fun i ↦ T*B i*Tᴴ) q = frameMassMarkedAction A B q := by
  have hPos : 0 < T.det.re := (Complex.pos_iff.mp hT.det_pos).1
  have hLog (C : M) (hc : C.PosDef) :
      Real.log (T*C*Tᴴ).det.re = Real.log (T.det.re^2) + Real.log C.det.re := by
    rw [det_re_posDef_congruence hT,Real.log_mul (pow_ne_zero _ hPos.ne')
      (Complex.pos_iff.mp hc.det_pos).1.ne']
  have hUnit : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det _).mp hT.isUnit
  have hTrace (C D : M) :
      ((T*C*Tᴴ)*(T*D*Tᴴ)⁻¹).trace = (C*D⁻¹).trace := by
    rw [hT.isHermitian,Matrix.mul_inv_rev,Matrix.mul_inv_rev]
    calc
      _ = (T*C*(T*T⁻¹)*D⁻¹*T⁻¹).trace := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [Matrix.mul_nonsing_inv _ hUnit,Matrix.mul_one,Matrix.trace_mul_comm (T*C*D⁻¹) T⁻¹]
        rw [Matrix.mul_assoc T C D⁻¹,← Matrix.mul_assoc T⁻¹ T,
          Matrix.nonsing_inv_mul _ hUnit,Matrix.one_mul]
  unfold frameMassMarkedAction frameMassAction
  simp_rw [hLog _ (hA _),hLog _ (hB _),add_sub_add_left_eq_sub,hTrace]

def ginibrePositiveFrameConeWeight (W : ℕ) (q : ℝ) (A : F) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(W:ℝ)*frameMassMarkedAction A (frameMassThreePointAverage (finRotate (n+1)) A) q))

theorem continuous_frameMassThreePointAverage (e : Equiv.Perm I) (i : I) :
    Continuous (fun A : F ↦ frameMassThreePointAverage e A i) := by
  unfold frameMassThreePointAverage
  exact (((continuous_apply (e.symm i)).add (continuous_apply i)).add (continuous_apply (e i))).const_smul (1/3:ℂ)

theorem measurable_ginibrePositiveFrameConeWeight (W : ℕ) (q : ℝ) :
    Measurable (ginibrePositiveFrameConeWeight (k:=k) (n:=n) W q) := by
  let : BorelSpace M := inferInstanceAs (BorelSpace (Fin k → Fin k → ℂ))
  let : BorelSpace F := inferInstanceAs (BorelSpace (Fin (n+1) → Fin k → Fin k → ℂ))
  let e := finRotate (n+1)
  let C (i : I) (A : F) := frameMassThreePointAverage e A i
  have hC (i : I) : Continuous (C i) := continuous_frameMassThreePointAverage e i
  let f (i : I) (A : F) := Real.log (C i A).det.re - Real.log (A i).det.re
  let g (i : I) (A : F) := ((A i)*(C i A)⁻¹).trace.re - (Fintype.card (Fin k):ℝ)
  have hF (i : I) : Measurable (f i) :=
    (Real.measurable_log.comp (Complex.continuous_re.measurable.comp (hC i).matrix_det.measurable)).sub
      (Real.measurable_log.comp (Complex.continuous_re.measurable.comp (continuous_apply i).matrix_det.measurable))
  have hG (i : I) : Measurable (g i) := by
    have hTrace := (continuous_id.matrix_trace : Continuous (fun B : M ↦ B.trace))
    have hMul := ginibreMeasurable_matrix_mul (measurable_pi_apply i)
      (ginibreMeasurable_matrix_inv_of_continuous (hC i))
    exact (Complex.continuous_re.measurable.comp (hTrace.measurable.comp hMul)).sub_const _
  have h := (Finset.measurable_fun_sum (Finset.univ : Finset I) fun i _ ↦ hF i).add
    ((Finset.measurable_fun_sum (Finset.univ : Finset I) fun i _ ↦ hG i).const_mul q)
  exact (Real.measurable_exp.comp (h.const_mul (-(W:ℝ)))).ennreal_ofReal

theorem ginibrePositiveFrameConeWeight_congruence (W : ℕ) (q : ℝ)
    {T : M} (hT : T.PosDef) (A : F) (hA : ∀ i, (A i).PosDef) :
    ginibrePositiveFrameConeWeight W q (fun i ↦ T*A i*Tᴴ)=ginibrePositiveFrameConeWeight W q A := by
  let e := finRotate (n+1)
  have hC : frameMassThreePointAverage e (fun i ↦ T*A i*Tᴴ) =
      fun i ↦ T*frameMassThreePointAverage e A i*Tᴴ := by
    funext i
    simp only [frameMassThreePointAverage,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul]
  unfold ginibrePositiveFrameConeWeight
  change ENNReal.ofReal (Real.exp (-(W:ℝ)*
    frameMassMarkedAction (fun i ↦ T*A i*Tᴴ) (frameMassThreePointAverage e (fun i ↦ T*A i*Tᴴ)) q)) = _
  rw [hC,frameMassMarkedAction_congruence hT A _ hA (frameMassThreePointAverage_posDef e A hA)]

theorem ginibrePositiveFrameConeWeight_le (W w : ℕ) {q : ℝ} (hq : 0≤q) (hw : (w:ℝ)≤(1-q)*W)
    (A : F) (hA : ∀ i, (A i).PosDef) :
    ginibrePositiveFrameConeWeight W q A ≤ schurFlagConeActionWeight w A := by
  let e := finRotate (n+1)
  let C := frameMassThreePointAverage e A
  have h := frameMassMarkedAction_lower_bound A C hA (frameMassThreePointAverage_posDef e A hA) hq
  have h₀ := frameMassAction_threePoint_nonneg e A hA
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  change -(W:ℝ)*frameMassMarkedAction A C q ≤ -(w:ℝ)*frameMassAction A C
  calc
    _ ≤ -(W:ℝ)*((1-q)*frameMassAction A C) := mul_le_mul_of_nonpos_left h (neg_nonpos.mpr (Nat.cast_nonneg W))
    _ = (-((1-q)*W))*frameMassAction A C := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (neg_le_neg hw) h₀

def ginibrePositiveFramePartition (W : ℕ) (q : ℝ) : ℝ≥0∞ :=
  ginibreConeSimplexPartition (ginibrePositiveFrameConeWeight (k:=k) (n:=n) W q)

theorem ginibrePositiveFramePartition_eq_anchor (W : ℕ) (q : ℝ) :
    ginibrePositiveFramePartition (k:=k) (n:=n) W q =
      ∫⁻ y : Fin n → X, ginibrePositiveFrameConeWeight W q (anchoredConeField y)
        ∂Measure.pi (fun _ : Fin n ↦ hermitianConeMeasure k) :=
  ginibreConeSimplexPartition_eq_anchor (measurable_ginibrePositiveFrameConeWeight W q)
    (fun _ hT A hA ↦ ginibrePositiveFrameConeWeight_congruence W q hT A hA)

theorem ginibrePositiveFramePartition_ne_top (W w : ℕ) {q : ℝ} (hq : 0≤q)
    (hW : ((6*w:ℕ):ℝ) ≤ (1-q)*W) (hkw : k≤2*w)
    (hSize : Module.finrank ℝ X < w+k) :
    ginibrePositiveFramePartition (k:=k) (n:=n) W q ≠ ⊤ := by
  rw [ginibrePositiveFramePartition_eq_anchor]
  have hOpen : (∫⁻ y : Fin n → X, hermitianConeOpenPathWeight w (1:M) y
      ∂Measure.pi (fun _ : Fin n ↦ hermitianConeMeasure k)) ≠ ⊤ := by
    rw [lintegral_hermitianConeOpenPathWeight w n Matrix.PosDef.one]
    exact ENNReal.pow_ne_top (lintegral_hermitianConePairWeight_one_ne_top hkw hSize)
  apply ne_top_of_le_ne_top hOpen
  apply lintegral_mono_ae
  filter_upwards [ae_hermitianConeMeasure_pi_posDef n k] with y hy
  have hA (i : I) : (anchoredConeField y i).PosDef := Fin.cases Matrix.PosDef.one (fun j ↦ hy j) i
  exact (ginibrePositiveFrameConeWeight_le W (6*w) hq hW _ hA).trans
    (exp_neg_mul_frameMassAction_anchor_le_openPath (6*w) w n Matrix.PosDef.one y hy le_rfl)

end NHBandPoisson
