module

public import NHBandPoisson.CrossoverConeFreePathThreeTimes
public import NHBandPoisson.CrossoverConeFreePathHeatTransition

/-! The free cone law at two interior times and the terminal time has
the three successive free cone transition rows. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal ComplexOrder Matrix.Norms.Elementwise ProbabilityTheory

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "V[" k "]" => Fin k → ℝ
local notation "Q[" k "]" => C(unitInterval,M[k])

@[expose] def crossoverConeGramLift {k : ℕ} (A : M[k]) : P[k] :=
  crossoverPositiveConeLift (A*Aᴴ)

theorem measurable_crossoverConeGramLift (k : ℕ) : Measurable (crossoverConeGramLift (k := k)) :=
  (measurable_crossoverPositiveConeLift k).comp
    (continuous_id.matrix_mul continuous_id.matrix_conjTranspose).measurable

theorem crossoverConeGramLift_val {k : ℕ} {A : M[k]} (hA : IsUnit A) :
    (crossoverConeGramLift A).val = A*Aᴴ :=
  crossoverPositiveConeLift_val (Matrix.PosDef.mul_conjTranspose_self A (Matrix.vecMul_injective_of_isUnit hA))

private theorem measure_crossoverCholeskyIncrement_gram {T : ℝ} (hT : 0<T) (k : ℕ)
    (A : M[k+1]) (hA : IsUnit A) :
    let v (i : ℕ) := ((k:ℝ)-2*i)/4
    (crossoverFreeCholeskyTerminalLaw hT v k : Measure M[k+1]).map
      (fun B ↦ crossoverConeGramLift (A*B)) =
      crossoverFreeWeylConeKernel T k (crossoverConeGramLift A) := by
  intro v
  let μ := (crossoverFreeCholeskyTerminalLaw hT v k : Measure M[k+1])
  let G (B : M[k+1]) := B*Bᴴ
  let F (B : M[k+1]) := crossoverConeGramLift (A*B)
  have hG : Measurable G := (continuous_id.matrix_mul continuous_id.matrix_conjTranspose).measurable
  have hF : Measurable F := (measurable_crossoverConeGramLift (k+1)).comp
    (continuous_const.matrix_mul continuous_id).measurable
  have hEmb : MeasurableEmbedding (Subtype.val : P[k+1] → M[k+1]) :=
    MeasurableEmbedding.subtype_coe (measurableSet_crossoverPositiveCone (k+1))
  change μ.map F = crossoverFreeWeylConeKernel T k (crossoverConeGramLift A)
  apply hEmb.map_injective
  change (μ.map F).map Subtype.val =
    (crossoverFreeWeylConeKernel T k (crossoverPositiveConeLift (A*Aᴴ))).map Subtype.val
  rw [Measure.map_map measurable_subtype_coe hF,
    map_crossoverFreeWeylConeKernel_gram_eq_of_isUnit hT k A hA,
    crossoverFreeWeylConeTerminalLaw_eq_gram_map,ProbabilityMeasure.toMeasure_map]
  change μ.map (Subtype.val ∘ F) = (μ.map G).map (crossoverConeFactorCongruence A)
  rw [Measure.map_map (measurable_crossoverConeFactorCongruence A) hG]
  apply Measure.map_congr
  filter_upwards [ae_crossoverFreeCholeskyTerminalLaw_isUnit hT v k] with B hB
  change (crossoverConeGramLift (A*B)).val = (A*(B*Bᴴ))*Aᴴ
  rw [crossoverConeGramLift_val (hA.mul hB),Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem measure_crossoverCholeskyTerminal_gram {T : ℝ} (hT : 0<T) (k : ℕ) :
    let v (i : ℕ) := ((k:ℝ)-2*i)/4
    (crossoverFreeCholeskyTerminalLaw hT v k : Measure M[k+1]).map crossoverConeGramLift =
      crossoverFreeWeylConeKernel T k (crossoverConeDiagonalState (0:V[k+1])) := by
  intro v
  have h := measure_crossoverCholeskyIncrement_gram hT k (1:M[k+1]) isUnit_one
  have hI : crossoverConeGramLift (1:M[k+1]) = crossoverConeDiagonalState (0:V[k+1]) := by
    apply Subtype.ext
    rw [crossoverConeGramLift_val isUnit_one]
    unfold crossoverConeDiagonalState
    simp only [Matrix.conjTranspose_one,mul_one,Pi.zero_apply,Real.exp_zero,Complex.ofReal_one,Matrix.diagonal_one]
  simpa only [one_mul,hI] using h

private theorem measurable_crossoverThreeTimeGram (k : ℕ) :
    Measurable (fun p : M[k+1] × M[k+1] × M[k+1] ↦
      (p.1*p.1ᴴ,(p.1*p.2.1)*(p.1*p.2.1)ᴴ,(p.1*(p.2.1*p.2.2))*(p.1*(p.2.1*p.2.2))ᴴ)) := by
  let gram (A : M[k+1]) := A*Aᴴ
  have hg : Measurable gram := (continuous_id.matrix_mul continuous_id.matrix_conjTranspose).measurable
  exact (hg.comp measurable_fst).prodMk
    ((hg.comp (measurable_matrixMul_complex measurable_fst (measurable_fst.comp measurable_snd))).prodMk
      (hg.comp (measurable_matrixMul_complex measurable_fst
        (measurable_matrixMul_complex (measurable_fst.comp measurable_snd)
          (measurable_snd.comp measurable_snd)))))

private theorem measurable_crossoverThreeTimeInner (k : ℕ) (U : ℝ)
    (f : P[k+1] × P[k+1] × P[k+1] → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun p : P[k+1] × P[k+1] ↦
      ∫⁻ Z, f (p.1,p.2,Z) ∂crossoverFreeWeylConeKernel U k p.2) := by
  let s (p : (P[k+1] × P[k+1]) × P[k+1]) : P[k+1] × P[k+1] × P[k+1] :=
    (p.1.1,p.1.2,p.2)
  have hs : Measurable s := (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  let C : Kernel (P[k+1] × P[k+1]) P[k+1] := (crossoverFreeWeylConeKernel U k).comap Prod.snd measurable_snd
  change Measurable (fun p ↦ ∫⁻ Z, (f ∘ s) (p,Z) ∂C p)
  exact (hf.comp hs).lintegral_kernel_prod_right' (κ := C)

private theorem measurable_crossoverThreeTimeTest (k : ℕ)
    (f : P[k+1] × P[k+1] × P[k+1] → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun p : M[k+1] × M[k+1] × M[k+1] ↦
      f (crossoverConeGramLift p.1,crossoverConeGramLift (p.1*p.2.1),
        crossoverConeGramLift (p.1*(p.2.1*p.2.2)))) := by
  let L := crossoverPositiveConeLift (k := k+1)
  let f₀ (p : M[k+1] × M[k+1] × M[k+1]) := f (L p.1,L p.2.1,L p.2.2)
  let J (p : M[k+1] × M[k+1] × M[k+1]) :=
    (p.1*p.1ᴴ,(p.1*p.2.1)*(p.1*p.2.1)ᴴ,(p.1*(p.2.1*p.2.2))*(p.1*(p.2.1*p.2.2))ᴴ)
  have hL : Measurable L := measurable_crossoverPositiveConeLift (k+1)
  have hf₀ : Measurable f₀ := hf.comp (hL.prodMap (hL.prodMap hL))
  change Measurable (f₀ ∘ J)
  exact hf₀.comp (measurable_crossoverThreeTimeGram k)

set_option maxHeartbeats 2100000 in
private theorem lintegral_crossoverThreeTimeGram_of_product {S R U : ℝ}
    (hS : 0<S) (hR : 0<R) (hU : 0<U) (k : ℕ)
    (f : P[k+1] × P[k+1] × P[k+1] → ℝ≥0∞) (hf : Measurable f) :
    let v (i : ℕ) := ((k:ℝ)-2*i)/4
    let μ₁ := (crossoverFreeCholeskyTerminalLaw hS v k : Measure M[k+1])
    let μ₂ := (crossoverFreeCholeskyTerminalLaw hR v k : Measure M[k+1])
    let μ₃ := (crossoverFreeCholeskyTerminalLaw hU v k : Measure M[k+1])
    let F := crossoverConeGramLift (k := k+1)
    (∫⁻ p, f (F p.1,F (p.1*p.2.1),F (p.1*(p.2.1*p.2.2))) ∂μ₁.prod (μ₂.prod μ₃)) =
      ∫⁻ P, ∫⁻ Q, ∫⁻ Z, f (P,Q,Z) ∂crossoverFreeWeylConeKernel U k Q
        ∂crossoverFreeWeylConeKernel R k P
        ∂crossoverFreeWeylConeKernel S k (crossoverConeDiagonalState (0:V[k+1])) := by
  intro v μ₁ μ₂ μ₃ F
  let K₁ := crossoverFreeWeylConeKernel S k
  let K₂ := crossoverFreeWeylConeKernel R k
  let K₃ := crossoverFreeWeylConeKernel U k
  let I := crossoverConeDiagonalState (0:V[k+1])
  let g (p : M[k+1] × M[k+1] × M[k+1]) := f (F p.1,F (p.1*p.2.1),F (p.1*(p.2.1*p.2.2)))
  let G (P Q : P[k+1]) := ∫⁻ Z, f (P,Q,Z) ∂K₃ Q
  let H (P : P[k+1]) := ∫⁻ Q, G P Q ∂K₂ P
  have hF : Measurable F := measurable_crossoverConeGramLift (k+1)
  have hg : Measurable g := measurable_crossoverThreeTimeTest k f hf
  have hG : Measurable (uncurry G) := measurable_crossoverThreeTimeInner k U f hf
  have hH : Measurable H := hG.lintegral_kernel_prod_right' (κ := K₂)
  change (∫⁻ p, g p ∂μ₁.prod (μ₂.prod μ₃)) = ∫⁻ P, H P ∂K₁ I
  rw [lintegral_prod _ hg.aemeasurable]
  calc
    _ = ∫⁻ a, H (F a) ∂μ₁ := by
      apply lintegral_congr_ae
      filter_upwards [ae_crossoverFreeCholeskyTerminalLaw_isUnit hS v k] with a ha
      let e (p : M[k+1] × M[k+1]) := (a,p)
      have he : Measurable e := measurable_const.prodMk measurable_id
      change (∫⁻ p, (g ∘ e) p ∂μ₂.prod μ₃) = _
      rw [lintegral_prod _ (hg.comp he).aemeasurable]
      change (∫⁻ b, ∫⁻ c, f (F a,F (a*b),F (a*(b*c))) ∂μ₃ ∂μ₂) = _
      calc
        _ = ∫⁻ b, G (F a) (F (a*b)) ∂μ₂ := by
          apply lintegral_congr_ae
          filter_upwards [ae_crossoverFreeCholeskyTerminalLaw_isUnit hR v k] with b hb
          have h := measure_crossoverCholeskyIncrement_gram hU k (a*b) (ha.mul hb)
          let A (c : M[k+1]) := F ((a*b)*c)
          have hA : Measurable A := hF.comp (continuous_const.matrix_mul continuous_id).measurable
          let e₁ (Z : P[k+1]) := (F a,F (a*b),Z)
          have he₁ : Measurable e₁ := measurable_const.prodMk (measurable_const.prodMk measurable_id)
          let f₁ := f ∘ e₁
          have hf₁ : Measurable f₁ := hf.comp he₁
          change μ₃.map A = K₃ (F (a*b)) at h
          change _ = ∫⁻ Z, f₁ Z ∂K₃ (F (a*b))
          rw [← h,lintegral_map hf₁ hA]
          apply lintegral_congr
          intro c
          simp only [A,f₁,e₁,Function.comp_apply,Matrix.mul_assoc]
        _ = _ := by
          let B (b : M[k+1]) := F (a*b)
          have hB : Measurable B := hF.comp (continuous_const.matrix_mul continuous_id).measurable
          let f₂ (Q : P[k+1]) := G (F a) Q
          have hf₂ : Measurable f₂ := Measurable.of_uncurry_left hG
          have h := measure_crossoverCholeskyIncrement_gram hR k a ha
          change μ₂.map B = K₂ (F a) at h
          change (∫⁻ b, f₂ (B b) ∂μ₂) = ∫⁻ Q, f₂ Q ∂K₂ (F a)
          rw [← lintegral_map hf₂ hB,h]
    _ = _ := by
      have h := measure_crossoverCholeskyTerminal_gram hS k
      change μ₁.map F = K₁ I at h
      rw [← lintegral_map hH hF,h]

set_option maxHeartbeats 1700000 in
theorem lintegral_crossoverFreeWeylConePathLaw_threeTimes_terminal {T : ℝ} (hT : 0<T)
    (k : ℕ) (u w : unitInterval) (hu₀ : 0<u) (huw : u<w) (hw : w<1)
    (f : P[k+1] × P[k+1] × P[k+1] → ℝ≥0∞) (hf : Measurable f) :
    let S := T*((u:ℝ)-0)
    let R := T*((w:ℝ)-(u:ℝ))
    let U := T*(1-(w:ℝ))
    (∫⁻ p : Q[k+1], f (crossoverPositiveConeLift (p u),crossoverPositiveConeLift (p w),
      crossoverPositiveConeLift (p 1)) ∂(crossoverFreeWeylConePathLaw hT k : Measure Q[k+1])) =
      ∫⁻ P, ∫⁻ Q, ∫⁻ Z, f (P,Q,Z) ∂crossoverFreeWeylConeKernel U k Q
        ∂crossoverFreeWeylConeKernel R k P
        ∂crossoverFreeWeylConeKernel S k (crossoverConeDiagonalState (0:V[k+1])) := by
  intro S R U
  let hS : 0<S := mul_pos hT (sub_pos.mpr hu₀)
  let hR : 0<R := mul_pos hT (sub_pos.mpr huw)
  let hU : 0<U := mul_pos hT (sub_pos.mpr hw)
  let v (i : ℕ) := ((k:ℝ)-2*i)/4
  let μ₁ := (crossoverFreeCholeskyTerminalLaw hS v k : Measure M[k+1])
  let μ₂ := (crossoverFreeCholeskyTerminalLaw hR v k : Measure M[k+1])
  let μ₃ := (crossoverFreeCholeskyTerminalLaw hU v k : Measure M[k+1])
  let L := crossoverPositiveConeLift (k := k+1)
  let gram (A : M[k+1]) := A*Aᴴ
  let E (p : Q[k+1]) := (p u,p w,p 1)
  let J (p : M[k+1] × M[k+1] × M[k+1]) := (gram p.1,gram (p.1*p.2.1),gram (p.1*(p.2.1*p.2.2)))
  let f₀ (p : M[k+1] × M[k+1] × M[k+1]) := f (L p.1,L p.2.1,L p.2.2)
  have hL : Measurable L := measurable_crossoverPositiveConeLift (k+1)
  have hE : Measurable E := (continuous_eval_const u).measurable.prodMk
    ((continuous_eval_const w).measurable.prodMk (continuous_eval_const (1:unitInterval)).measurable)
  have hJ : Measurable J := measurable_crossoverThreeTimeGram k
  have hf₀ : Measurable f₀ := hf.comp (hL.prodMap (hL.prodMap hL))
  have h3 := map_crossoverFreeWeylConePathLaw_threeTimes_terminal hT k u w hu₀ huw hw
  change (crossoverFreeWeylConePathLaw hT k : Measure Q[k+1]).map E =
    (μ₁.prod (μ₂.prod μ₃)).map J at h3
  change (∫⁻ p, f₀ (E p) ∂(crossoverFreeWeylConePathLaw hT k : Measure Q[k+1])) = _
  rw [← lintegral_map hf₀ hE,h3,lintegral_map hf₀ hJ]
  exact lintegral_crossoverThreeTimeGram_of_product hS hR hU k f hf

end NHBandPoisson
