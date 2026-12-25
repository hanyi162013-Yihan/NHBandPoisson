module

public import NHBandPoisson.GinibreFrameSuccessiveClosure
public import NHBandPoisson.GinibrePositiveFrameClosedIntegral

/-! Successive row shifts change all free-coordinate Haar integrals to the additive chart. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 2500000 in
theorem lintegral_ginibreFrameHaar_eq_successiveClosure
    (n k : ℕ) {f : (Fin n → HermitianMatrixCoordinates k) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (∑ i, ginibreFrameHaarLogDensity (x i)))*f x) =
      ∫⁻ x, (ginibreFrameSuccessiveClosure n k x).2*f (ginibreFrameSuccessiveClosure n k x).1 := by
  induction k with
  | zero => simp [ginibreFrameHaarLogDensity,ginibreFrameSuccessiveClosure]
  | succ k ih =>
    let X := Fin n → HermitianMatrixCoordinates k
    let Y := Fin n → HermitianMatrixCoordinates (k+1)
    let D := Fin n → ℝ
    let Z := Fin n → Fin k → ℂ
    let w (x : X) := ENNReal.ofReal (Real.exp (∑ i, ginibreFrameHaarLogDensity (x i)))
    let F (y : Y) := ENNReal.ofReal (Real.exp (∑ i, ginibreFrameHaarLogDensity (y i)))*f y
    let S := ginibreFrameSuccessiveClosure n k
    let T := ginibreFrameSuccessiveClosure n (k+1)
    let A (p : X × (D × Z)) :=
      ginibreFrameClosingRowJacobian p.2.1 p.1*
        f (ginibreFrameRankAssemble p.1 p.2.1 (ginibreFrameClosingUpperRowShift p.2.1 p.1 p.2.2))
    let G (x : X) := ∫⁻ a : D, ∫⁻ z : Z, A (x,(a,z))
    have hW : Measurable (fun y : Y ↦
        ENNReal.ofReal (Real.exp (∑ i, ginibreFrameHaarLogDensity (y i)))) :=
      (Real.continuous_exp.measurable.comp (Finset.measurable_fun_sum _ (fun i _ ↦
        continuous_ginibreFrameHaarLogDensity.measurable.comp (measurable_pi_apply i)))).ennreal_ofReal
    have hF : Measurable F := hW.mul hf
    have hP := (measurePreserving_ginibreFrameRankAssemble (k:=k) (n:=n)).measurable
    have hA : Measurable A := by
      let P := X × (D × Z)
      let readJ (p : P) : D × X := (p.2.1,p.1)
      let jac (p : D × X) := ginibreFrameClosingRowJacobian p.1 p.2
      let readS (p : P) : D × (X × Z) := (p.2.1,(p.1,p.2.2))
      let shift (p : D × (X × Z)) := ginibreFrameClosingUpperRowShift p.1 p.2.1 p.2.2
      have hx : Measurable (fun p : P ↦ p.1) := measurable_fst
      have hd : Measurable (fun p : P ↦ p.2.1) := measurable_fst.comp measurable_snd
      have ht : Measurable (fun p : P ↦ p.2.2) := measurable_snd.comp measurable_snd
      have hJ' : Measurable readJ := hd.prodMk hx
      have hj : Measurable jac := measurable_ginibreFrameClosingRowJacobian
      have hJ : Measurable (jac ∘ readJ) := hj.comp hJ'
      have hS' : Measurable readS := hd.prodMk (hx.prodMk ht)
      have hS : Measurable shift := measurable_ginibreFrameClosingUpperRowShift
      have hz : Measurable (shift ∘ readS) := hS.comp hS'
      exact hJ.mul (hf.comp (hP.comp (hx.prodMk (hd.prodMk hz))))
    have hG : Measurable G := by
      have he : Measurable (fun p : (X × D) × Z ↦ A (p.1.1,(p.1.2,p.2))) :=
        hA.comp MeasurableEquiv.prodAssoc.measurable
      exact (he.lintegral_prod_right').lintegral_prod_right'
    have hStep (x : X) (a : D) :
        (∫⁻ z : Z, F (ginibreFrameRankAssemble x a z))=w x*∫⁻ z, A (x,(a,z)) := by
      let P (z : Z) : X × (D × Z) := (x,(a,z))
      have hM : Measurable P := measurable_const.prodMk (measurable_const.prodMk measurable_id)
      have hF' : Measurable (fun z : Z ↦ ginibreFrameRankAssemble x a z) := hP.comp hM
      have hf' : Measurable (fun z : Z ↦ f (ginibreFrameRankAssemble x a z)) := hf.comp hF'
      have h := lintegral_ginibreFrameClosingUpperRowShift a x hf'
      have hJ : ginibreFrameClosingRowJacobian a x≠⊤ := ENNReal.ofReal_ne_top
      have hl : (∫⁻ z : Z, A (x,(a,z)))=
          ginibreFrameClosingRowJacobian a x*∫⁻ z,
            f (ginibreFrameRankAssemble x a (ginibreFrameClosingUpperRowShift a x z)) := by
        unfold A
        exact lintegral_const_mul' _ _ hJ
      rw [hl]
      exact h
    change (∫⁻ y, F y)=∫⁻ y, (T y).2*f (T y).1
    rw [lintegral_ginibreFrameRankAssemble hF]
    have hOuter (x : X) : (∫⁻ a : D, ∫⁻ z : Z, F (ginibreFrameRankAssemble x a z))=w x*G x := by
      simp_rw [hStep]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    refine (show (∫⁻ x : X, ∫⁻ a : D, ∫⁻ z : Z, F (ginibreFrameRankAssemble x a z))=
      ∫⁻ x : X, w x*G x from lintegral_congr hOuter).trans ?_
    rw [ih hG]
    have hT := measurable_ginibreFrameSuccessiveClosure n (k+1)
    let H (y : Y) := (T y).2*f (T y).1
    have hH : Measurable H := hT.snd.mul (hf.comp hT.fst)
    change (∫⁻ x : X, (S x).2*G (S x).1)=∫⁻ y, H y
    rw [lintegral_ginibreFrameRankAssemble hH]
    apply lintegral_congr
    intro x
    unfold G
    have hTop : (S x).2≠⊤ := ginibreFrameSuccessiveClosure_jacobian_ne_top n k x
    rw [← lintegral_const_mul' _ _ hTop]
    simp_rw [← lintegral_const_mul' _ _ hTop]
    apply lintegral_congr
    intro a
    apply lintegral_congr
    intro z
    unfold H T A
    rw [ginibreFrameSuccessiveClosure_assemble]
    exact (mul_assoc _ _ _).symm

end NHBandPoisson
