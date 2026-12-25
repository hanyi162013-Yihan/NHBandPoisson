module

public import NHBandPoisson.CrossoverPositiveDefectGaussian
public import NHBandPoisson.CrossoverGaussianSumRelease
public import NHBandPoisson.GinibreFrameTangentFreeDensity

/-! The completed positive-frame Gaussian costs one determinant factor
per damaged site and one released scalar sum per Frobenius coordinate. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped ENNReal

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent (k+1)

set_option maxHeartbeats 1900000 in
theorem lintegral_crossoverPositiveDefectPrecision_eq_pow (k : ℕ) {n : ℕ}
    (q c W : ℝ) (D : Finset (Fin n)) :
    (∫⁻ x : Fin n × K[k] → ℝ,
      ENNReal.ofReal (Real.exp (-W*(x ⬝ᵥ crossoverPositiveDefectPrecision k q c D *ᵥ x)))) =
      (∫⁻ y : Fin n → ℝ, ENNReal.ofReal (Real.exp (-W*(y ⬝ᵥ crossoverDefectPrecision q c D *ᵥ y))))^
        Fintype.card K[k] := by
  let E := Equiv.prodComm (Fin n) (K[k])
  let P := MeasurableEquiv.piCongrLeft (fun _ : K[k] × Fin n ↦ ℝ) E
  let C := MeasurableEquiv.curry K[k] (Fin n) ℝ
  let T := P.trans C
  have hT : MeasurePreserving T volume volume :=
    (measurePreserving_curry_const (I := K[k]) (J := Fin n) (volume : Measure ℝ)).comp
      (volume_measurePreserving_piCongrLeft _ E)
  let A := crossoverDefectPrecision q c D
  let f (y : Fin n → ℝ) := ENNReal.ofReal (Real.exp (-W*(y ⬝ᵥ A *ᵥ y)))
  have hf : Measurable f := by unfold f dotProduct Matrix.mulVec; fun_prop
  let F (y : K[k] → Fin n → ℝ) := ∏ p, f (y p)
  have hF : Measurable F := Finset.measurable_fun_prod _
    (fun p _ ↦ hf.comp (measurable_pi_apply p))
  have hRead (x : Fin n × K[k] → ℝ) (p : K[k]) (i : Fin n) : T x p i = x (i,p) := by
    change P x (p,i) = x (i,p)
    simpa only [P,E,Equiv.prodComm_apply,Prod.swap] using
      (MeasurableEquiv.piCongrLeft_apply_apply E (β := fun _ ↦ ℝ) x (i,p))
  have hx (x : Fin n × K[k] → ℝ) :
      ENNReal.ofReal (Real.exp (-W*(x ⬝ᵥ crossoverPositiveDefectPrecision k q c D *ᵥ x))) = F (T x) := by
    rw [crossoverPositiveDefectPrecision_form,Finset.mul_sum,Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _)]
    unfold F
    apply Finset.prod_congr rfl
    intro p _
    have hY : T x p = fun i ↦ x (i,p) := funext (hRead x p)
    rw [hY]
  simp_rw [hx]
  rw [hT.lintegral_comp hF]
  change (∫⁻ y : K[k] → Fin n → ℝ, ∏ p, f (y p)) = _
  rw [lintegral_pi_prod (fun _ : K[k] ↦ f) (fun _ ↦ hf)]
  simp only [Finset.prod_const,Finset.card_univ,f,A]

theorem lintegral_crossoverPositiveDefectPrecision_le_pinned (k n : ℕ) {q c δ W : ℝ}
    (hq : 0 ≤ q) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hBulk : q ≤ 1-δ)
    (hc : 0 < c) (hc₁ : c ≤ 1) (hW : 0 < W) (D : Finset (Fin (n+1))) :
    let d := Fintype.card K[k]
    let B := ENNReal.ofReal (Real.sqrt ((min (δ/9) c)⁻¹ ^ (3*D.card)))
    let R := ENNReal.ofReal (Real.sqrt (3*Real.pi*((n+1:ℕ):ℝ)/(W*(1-q))))
    (∫⁻ x : Fin (n+1) × K[k] → ℝ,
        ENNReal.ofReal (Real.exp (-W*(x ⬝ᵥ crossoverPositiveDefectPrecision k q c D *ᵥ x)))) ≤
      B^d * R^d * (∫⁻ y : Fin n → ℝ, ginibreScalarTangentFreeWeight q W y)^d := by
  intro d B R
  have hq' : q < 1 := hBulk.trans_lt (sub_lt_self _ hδ)
  have h := lintegral_crossoverDefectQuadratic_le hq hδ hδ₁ hBulk hc hc₁ hW D
  rw [lintegral_crossoverGaussian_release_sum n hq' hW] at h
  rw [lintegral_crossoverPositiveDefectPrecision_eq_pow,← mul_pow,← mul_pow]
  simpa only [B,R,mul_assoc,d] using pow_le_pow_left' h d

set_option maxHeartbeats 3100000 in
theorem pow_lintegral_ginibreScalarTangentFreeWeight (k n : ℕ) (q W : ℝ) :
    (∫⁻ y : Fin n → ℝ, ginibreScalarTangentFreeWeight q W y)^Fintype.card K[k] =
      (ginibreFrobeniusCoordinateVolumeFactor (k+1))^n *
        ginibreFrameTangentFreePartition (k+1) n q W := by
  let K := K[k]
  let X := Fin n → HermitianMatrixCoordinates (k+1)
  let U := K → RingIncrements (n+1)
  let μ := Measure.pi (fun _ : K ↦ pinnedIncrementMeasure n)
  let F : U → X := ginibreFrameTangentFreeCoordinates
  let S : U → K → Fin n → ℝ := fun x p ↦ ringFreeIncrements (x p)
  let f := ginibreFrameTangentFreeWeight (k := k+1) (n := n) q W
  let g := ginibreScalarTangentFreeWeight (n := n) q W
  let a := (ginibreFrobeniusCoordinateVolumeFactor (k+1))^n
  have hF : MeasurePreserving F μ (a • (volume : Measure X)) :=
    ⟨measurable_ginibreFrameTangentFreeCoordinates,map_ginibreFrameTangentFreeCoordinates_pinned⟩
  have hS : MeasurePreserving S μ (volume : Measure (K → Fin n → ℝ)) :=
    measurePreserving_pi _ _ (fun _ : K ↦
      ⟨continuous_ringFreeIncrements.measurable,map_pinnedIncrementMeasure_ringFreeIncrements n⟩)
  have hf : Measurable f := measurable_ginibreFrameTangentFreeWeight q W
  have hg : Measurable g := measurable_ginibreScalarTangentFreeWeight q W
  have hPull (x : U) : f (F x) = ∏ p : K, g (S x p) := by
    have hRead (p : K) : Fin.snoc (S x p) (-∑ i, S x p i) = (x p).val := by
      have hSum := (x p).property
      change (∑ i : Fin (n+1), (x p).val i) = 0 at hSum
      rw [Fin.sum_univ_castSucc] at hSum
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.snoc_last]
        exact (eq_neg_of_add_eq_zero_right hSum).symm
      · rw [Fin.snoc_castSucc]
        rfl
    unfold f g ginibreFrameTangentFreeWeight ginibreScalarTangentFreeWeight F
    rw [ginibreFrameAdditiveCloseCoordinates_tangent,ginibrePositiveFrameQuadratic_eq_scalar,
      Finset.mul_sum,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _)]
    simp only [ginibreHermitianTangentComponent_tangentField,hRead]
    rfl
  have h := hF.lintegral_comp hf
  rw [lintegral_smul_measure] at h
  change (∫⁻ x : U, f (F x) ∂μ) = a * (∫⁻ y : X, f y) at h
  simp_rw [hPull] at h
  let H (y : K → Fin n → ℝ) := ∏ p : K, g (y p)
  have hH : Measurable H := Finset.measurable_fun_prod _ fun p _ ↦ hg.comp (measurable_pi_apply p)
  change (∫⁻ x : U, H (S x) ∂μ) = _ at h
  rw [hS.lintegral_comp hH] at h
  change (∫⁻ y : K → Fin n → ℝ, ∏ p : K, g (y p)) = _ at h
  rw [lintegral_pi_prod (fun _ : K ↦ g) (fun _ ↦ hg),Finset.prod_const,Finset.card_univ] at h
  exact h

end NHBandPoisson
