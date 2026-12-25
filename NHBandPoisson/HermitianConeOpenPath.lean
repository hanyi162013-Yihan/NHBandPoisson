module

public import NHBandPoisson.HermitianConePairIntegral
public import NHBandPoisson.SchurFlagFramePairGap

/-! Integrating an anchored path of cone increments one vertex at a time. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory MeasureTheory.Measure
open scoped ENNReal BigOperators ComplexOrder

namespace NHBandPoisson

theorem lintegral_pi_fin_cons {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] (n : ℕ)
    {f : (Fin (n+1) → X) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂Measure.pi (fun _ : Fin (n+1) ↦ μ)) =
      ∫⁻ a, ∫⁻ xs, f (Fin.cons a xs) ∂Measure.pi (fun _ : Fin n ↦ μ) ∂μ := by
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ X) 0
  let N := Measure.pi (fun _ : Fin n ↦ μ)
  have hE : MeasurePreserving E (Measure.pi (fun _ : Fin (n+1) ↦ μ)) (μ.prod N) :=
    measurePreserving_piFinSuccAbove (fun _ ↦ μ) 0
  have he (p : X × (Fin n → X)) : E.symm p = Fin.cons p.1 p.2 := by
    exact Fin.insertNth_zero' _ _
  have h := (hE.symm E).lintegral_map_equiv f E.symm
  have hf' : Measurable (fun p ↦ f (E.symm p)) := hf.comp E.symm.measurable
  rw [h,lintegral_prod _ hf'.aemeasurable]
  simp_rw [he]
  rfl

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "X" => HermitianMatrixCoordinates k

def hermitianConeOpenPathWeight (w : ℕ) (A : M) {n : ℕ} (xs : Fin n → X) : ℝ≥0∞ :=
  let B : Fin (n+1) → M := Fin.cons A (fun j ↦ hermitianMatrixOfCoordinates (xs j))
  ∏ i : Fin n, hermitianConePairWeight w (B i.castSucc) (hermitianMatrixOfCoordinates (xs i))

private theorem hermitianConeOpenPathWeight_cons (w : ℕ) (A : M) {n : ℕ} (x : X) (xs : Fin n → X) :
    hermitianConeOpenPathWeight w A (Fin.cons x xs) =
      hermitianConePairWeight w A (hermitianMatrixOfCoordinates x) *
        hermitianConeOpenPathWeight w (hermitianMatrixOfCoordinates x) xs := by
  unfold hermitianConeOpenPathWeight
  rw [Fin.prod_univ_succ,Fin.castSucc_zero,Fin.cons_zero,Fin.cons_zero]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have h : i.succ.castSucc = i.castSucc.succ := Fin.ext rfl
  rw [h,Fin.cons_succ,Fin.cons_succ]
  congr 1
  exact Fin.cases rfl (fun _ ↦ rfl) i.castSucc

set_option maxHeartbeats 1000000 in
private theorem measurable_hermitianConeOpenPathWeight (w : ℕ) {n : ℕ} (A : M) :
    Measurable (hermitianConeOpenPathWeight (n := n) w A) := by
  let R (i : Fin n) (xs : Fin n → X) := hermitianMatrixOfCoordinates (xs i)
  have hR (i : Fin n) : Measurable (R i) := (continuous_hermitianMatrixOfCoordinates k).measurable.comp
    (measurable_pi_apply i)
  let B (xs : Fin n → X) : Fin (n+1) → M := Fin.cons A (fun j ↦ R j xs)
  have hE (i : Fin (n+1)) : Measurable (fun xs : Fin n → X ↦ B xs i) := by
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · exact measurable_const
    · exact hR i
  let P (p : M × M) := hermitianConePairWeight w p.1 p.2
  have hP : Measurable P := measurable_hermitianConePairWeight w
  have hPair (i : Fin n) : Measurable (fun xs : Fin n → X ↦ P (B xs i.castSucc,R i xs)) :=
    hP.comp ((hE i.castSucc).prodMk (hR i))
  unfold hermitianConeOpenPathWeight
  exact Finset.measurable_fun_prod _ (fun i _ ↦ hPair i)

set_option maxHeartbeats 1000000 in
theorem lintegral_hermitianConeOpenPathWeight (w n : ℕ)
    {A : M} (hA : A.PosDef) :
    (∫⁻ xs, hermitianConeOpenPathWeight w A xs ∂Measure.pi (fun _ : Fin n ↦ hermitianConeMeasure k)) =
      (∫⁻ x, hermitianConePairWeight w 1 (hermitianMatrixOfCoordinates x) ∂hermitianConeMeasure k)^n := by
  let μ := hermitianConeMeasure k
  let C := ∫⁻ x, hermitianConePairWeight w 1 (hermitianMatrixOfCoordinates x) ∂μ
  induction n generalizing A with
  | zero =>
    have hOne (xs : Fin 0 → X) : hermitianConeOpenPathWeight w A xs = 1 := by
      simp [hermitianConeOpenPathWeight]
    simp only [hOne,lintegral_one,Measure.pi_univ,Fintype.prod_empty,pow_zero]
  | succ n ih =>
    rw [lintegral_pi_fin_cons μ n (measurable_hermitianConeOpenPathWeight w A)]
    have hIn (x : X) (hx : (hermitianMatrixOfCoordinates x).PosDef) :
        (∫⁻ xs, hermitianConeOpenPathWeight w A (Fin.cons x xs) ∂Measure.pi (fun _ : Fin n ↦ μ)) =
          hermitianConePairWeight w A (hermitianMatrixOfCoordinates x) * C^n := by
      simp_rw [hermitianConeOpenPathWeight_cons]
      rw [lintegral_const_mul _ (measurable_hermitianConeOpenPathWeight w _),ih hx]
    rw [lintegral_congr_ae ((ae_hermitianConeMeasure_posDef k).mono hIn)]
    let J (x : X) : M × M := (A,hermitianMatrixOfCoordinates x)
    have hJ : Measurable J := measurable_const.prodMk (continuous_hermitianMatrixOfCoordinates k).measurable
    let P (p : M × M) := hermitianConePairWeight w p.1 p.2
    have hP : Measurable P := measurable_hermitianConePairWeight w
    have h : Measurable (fun x : X ↦ hermitianConePairWeight w A (hermitianMatrixOfCoordinates x)) :=
      by
        change Measurable (P ∘ J)
        exact hP.comp hJ
    rw [lintegral_mul_const _ h,lintegral_hermitianConePairWeight_eq_one hA,pow_succ,mul_comm]

theorem exp_neg_mul_frameMassAction_anchor_le_openPath (W w n : ℕ)
    {A : M} (hA : A.PosDef) (xs : Fin n → X)
    (hx : ∀ i, (hermitianMatrixOfCoordinates (xs i)).PosDef) (hw : 6*w ≤ W) :
    let B := Fin.cons A (fun i ↦ hermitianMatrixOfCoordinates (xs i))
    ENNReal.ofReal (Real.exp (-(W:ℝ)*frameMassAction B (frameMassThreePointAverage (finRotate (n+1)) B))) ≤
      hermitianConeOpenPathWeight w A xs := by
  intro B
  have hB (i : Fin (n+1)) : (B i).PosDef := Fin.cases hA (fun i ↦ hx i) i
  refine (exp_neg_mul_frameMassAction_le_prod_pairWeight (finRotate (n+1)) B hB hw).trans ?_
  rw [Fin.prod_univ_castSucc]
  have hE (i : Fin n) : finRotate (n+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
  simp_rw [hE]
  have hLast : hermitianConePairWeight w (B (Fin.last n)) (B (finRotate (n+1) (Fin.last n))) ≤ 1 := by
    rw [hermitianConePairWeight_eq_exp (hB _) (hB _),← ENNReal.ofReal_one,← Real.exp_zero]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (hermitianConePairGap_nonneg (hB _) (hB _))))
  change hermitianConeOpenPathWeight w A xs * _ ≤ _
  exact mul_le_of_le_one_right' hLast

end NHBandPoisson
