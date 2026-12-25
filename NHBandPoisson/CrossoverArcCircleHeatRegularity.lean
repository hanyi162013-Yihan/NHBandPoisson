module

public import NHBandPoisson.CrossoverArcCircleHeatTail
public import NHBandPoisson.CrossoverArcShortArcSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! The circle heat kernel is continuous and has unit mass. Its
far-field estimate bounds the defect of the alternating short-arc coefficient. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

private theorem summable_crossoverArc_int_geom {r : ℝ} (hr : 0≤r) (hr₁ : r<1) :
    Summable (fun n : ℤ ↦ r^n.natAbs) := by
  let u (n : ℤ) : ℝ≥0 := Real.toNNReal (r^n.natAbs)
  have hCast (n : ℤ) : (u n : ℝ≥0∞)=(ENNReal.ofReal r)^n.natAbs := by
    rw [← ENNReal.ofReal_pow hr]
    rfl
  have hrE : ENNReal.ofReal r<1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hr₁
  have hI : (1-ENNReal.ofReal r)⁻¹<⊤ := by
    rw [← ENNReal.tsum_geometric]
    exact tsum_geometric_lt_top.mpr hrE
  have hSum : Summable (fun n ↦ (u n : ℝ)) := (ENNReal.tsum_coe_ne_top_iff_summable_coe (f:=u)).mp (by
    simp_rw [hCast,tsum_ginibreCircle_int_geom]
    exact (ENNReal.add_lt_top.mpr ⟨hI,ENNReal.mul_lt_top (hrE.trans ENNReal.one_lt_top) hI⟩).ne)
  simpa only [u,Real.coe_toNNReal _ (pow_nonneg hr _)] using hSum

theorem continuous_crossoverArcCircleHeatValue {t : ℝ≥0} (ht : 0<t) :
    Continuous (crossoverArcCircleHeatValue t) := by
  have htR : 0<(t:ℝ) := by exact_mod_cast ht
  let f (n : ℤ) (x : ℝ) := gaussianPDFReal 0 t (x+(n:ℝ))
  let c := (Real.sqrt (2*Real.pi*(t:ℝ)))⁻¹
  let r := Real.exp (-1/(2*(t:ℝ)))
  have hr₁ : r<1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  have hr : 0≤r := Real.exp_nonneg _
  have hLocal (R : ℝ) : ContinuousOn (crossoverArcCircleHeatValue t) (Icc (-R) R) := by
    let C := c*Real.exp ((R+1)/(2*(t:ℝ)))
    have hS := (summable_crossoverArc_int_geom hr hr₁).mul_left C
    have hTerm (n : ℤ) (x : ℝ) (hx : x∈Icc (-R) R) : ‖f n x‖≤C*r^n.natAbs := by
      let N := (n.natAbs:ℝ)
      have hAbs : |(n:ℝ)|=N := by rw [← Int.cast_abs]; exact (Nat.cast_natAbs (α:=ℝ) n).symm
      have hTri : N≤|x+(n:ℝ)|+|x| := by
        calc
          N = |(n:ℝ)| := hAbs.symm
          _ = |x+(n:ℝ)+(-x)| := congrArg abs (by ring)
          _ ≤ _ := by simpa only [abs_neg] using abs_add_le (x+(n:ℝ)) (-x)
      have hX : |x|≤R := abs_le.mpr hx
      have hSq : |x+(n:ℝ)|≤(x+(n:ℝ))^2+1 := by
        nlinarith only [sq_nonneg (|x+(n:ℝ)|-1),sq_abs (x+(n:ℝ)),abs_nonneg (x+(n:ℝ))]
      rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      simp only [gaussianPDFReal_def,sub_zero,C,r]
      rw [mul_assoc c,← Real.exp_nat_mul,← Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
      have hL : -(x+(n:ℝ))^2≤R+1-N := by linarith only [hTri,hX,hSq]
      have hD := div_le_div_of_nonneg_right hL (by positivity : 0≤2*(t:ℝ))
      refine hD.trans_eq ?_
      change (R+1-N)/(2*(t:ℝ))=(R+1)/(2*(t:ℝ))+N*(-1/(2*(t:ℝ)))
      ring
    have hC (n : ℤ) : Continuous (f n) := by
      unfold f
      rw [gaussianPDFReal_def]
      fun_prop
    refine (continuousOn_tsum (fun n ↦ (hC n).continuousOn) hS hTerm).congr ?_
    intro x hx
    have hf : ∀ n,0≤f n x := fun n ↦ gaussianPDFReal_nonneg _ _ _
    have hSum : Summable (fun n ↦ f n x) := .of_nonneg_of_le hf (fun n ↦
      (Real.norm_of_nonneg (hf n)) ▸ hTerm n x hx) hS
    unfold crossoverArcCircleHeatValue
    rw [ginibreCircleHeatKernel,ENNReal.ofReal_one,one_mul,ginibreCircleProjectedDensity_coe,
      ginibreCirclePeriodization_eq_int_sum one_ne_zero]
    have hLift (n : ℤ) : gaussianPDF 0 t (x+n•(1:ℝ))=ENNReal.ofReal (f n x) := by
      rw [gaussianPDF,zsmul_eq_mul,mul_one]
    simp_rw [hLift,← ENNReal.ofReal_tsum_of_nonneg hf hSum]
    exact ENNReal.toReal_ofReal (tsum_nonneg hf)
  rw [continuous_iff_continuousAt]
  intro x
  apply (hLocal (|x|+1)).continuousAt
  exact Icc_mem_nhds (by linarith [neg_abs_le x]) (by linarith [le_abs_self x])

theorem integral_crossoverArcCircleHeatValue {t : ℝ≥0} (ht : 0<t) :
    (∫ x in (0:ℝ)..1,crossoverArcCircleHeatValue t x)=1 := by
  let f (z : AddCircle (1:ℝ)) := ginibreCircleHeatKernel 1 t z
  have hVol : (volume : Measure (AddCircle (1:ℝ)))=AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle,ENNReal.ofReal_one,one_smul]
  have hm : AEMeasurable f (volume : Measure (AddCircle (1:ℝ))) :=
    (measurable_ginibreCircleHeatKernel t).aemeasurable
  have hTop : ∀ᵐ z ∂(volume : Measure (AddCircle (1:ℝ))), f z<⊤ :=
    ae_of_all _ fun z ↦ lt_top_iff_ne_top.mpr (ginibreCircleHeatKernel_ne_top t ht z)
  calc
    _ = ∫ z : AddCircle (1:ℝ),(f z).toReal := by
      simpa only [crossoverArcCircleHeatValue,zero_add,f] using
        AddCircle.intervalIntegral_preimage 1 0 (fun z : AddCircle (1:ℝ) ↦ (f z).toReal)
    _ = (∫⁻ z : AddCircle (1:ℝ),f z).toReal := integral_toReal hm hTop
    _ = 1 := by rw [hVol,lintegral_ginibreCircleHeatKernel t ht,ENNReal.toReal_one]

theorem crossoverArcCircleHeatValue_inv_middle_le {T x : ℝ} (hT : 2≤T)
    (hx : x∈Icc (1/4) (3/4)) :
    crossoverArcCircleHeatValue (Real.toNNReal T⁻¹) x≤
      17*Real.sqrt T*Real.exp (-T/64) := by
  by_cases hx' : x≤1/2
  · exact crossoverArcCircleHeatValue_inv_far_le hT
      (by simpa [abs_of_nonneg (by linarith [hx.1] : 0≤x)] using hx')
      (by simpa [abs_of_nonneg (by linarith [hx.1] : 0≤x)] using hx.1)
  · have hShift := crossoverArcCircleHeatValue_periodic (Real.toNNReal T⁻¹) (x-1)
    rw [sub_add_cancel] at hShift
    rw [hShift]
    apply crossoverArcCircleHeatValue_inv_far_le hT
    · rw [abs_of_nonpos (by linarith [hx.2] : x-1≤0)]
      linarith
    · rw [abs_of_nonpos (by linarith [hx.2] : x-1≤0)]
      linarith [hx.2]

theorem crossoverArcCircleHeatValue_simplex_defect (m : ℕ) {T d : ℝ}
    (hT : 2≤T) (hd : 0<d) (hd₁ : d≤1/4) :
    let k := crossoverArcCircleHeatValue (Real.toNNReal T⁻¹)
    let A := crossoverArcSimplexCoefficient m d (crossoverArcHeatSpan k)
    let B := d^(2*m+3)/((2*m+3).factorial:ℝ)
    0≤1-A/B ∧ 1-A/B≤d*(17*Real.sqrt T*Real.exp (-T/64)) := by
  intro k A B
  have hPos : 0<(Real.toNNReal T⁻¹ : ℝ≥0) := Real.toNNReal_pos.mpr (by positivity)
  have hTail (x : ℝ) (hx : x∈Icc (3/2-d) (3/2+d)) :
      k x≤17*Real.sqrt T*Real.exp (-T/64) := by
    have hShift := crossoverArcCircleHeatValue_periodic (Real.toNNReal T⁻¹) (x-1)
    rw [sub_add_cancel] at hShift
    change crossoverArcCircleHeatValue (Real.toNNReal T⁻¹) x≤_
    rw [hShift]
    exact crossoverArcCircleHeatValue_inv_middle_le hT ⟨by linarith [hx.1],by linarith [hx.2]⟩
  obtain ⟨_,hLower,hUpper⟩ := crossoverArcHeatSimplexCoefficient_bounds m
    (continuous_crossoverArcCircleHeatValue hPos) (crossoverArcCircleHeatValue_nonneg _)
    (crossoverArcCircleHeatValue_periodic _) (integral_crossoverArcCircleHeatValue hPos)
    hd.le (by linarith) (by positivity) hTail
  have hB : 0<B := by dsimp [B]; positivity
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ hB).mpr (by simpa using hUpper)),by
    have h := (le_div_iff₀ hB).mpr hLower
    linarith only [h]⟩

end NHBandPoisson
