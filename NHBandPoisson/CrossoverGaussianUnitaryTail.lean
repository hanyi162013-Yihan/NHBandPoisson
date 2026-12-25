module

public import NHBandPoisson.CrossoverGaussianUnitaryCompleteBlocks
public import NHBandPoisson.CrossoverWickBlockMoments
public import NHBandPoisson.GinibreSpectralBridgeGaugedMaximum

/-! A bounded number of additional Gaussian unitary steps has vanishing
mean displacement in the small-step limit. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k L : ℕ}
local notation "I" => Fin k×Fin k
local notation "G" => ComplexUnitary (Fin k)
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def crossoverGaussianUnitaryPrefix (t : ℝ) (x : Fin L×I→ℝ) {n : ℕ} (hn : n≤L) : G :=
  ginibreOrderedFinProduct (fun i : Fin n ↦ crossoverGaussianUnitaryStep t x (Fin.castLE hn i))

theorem continuous_crossoverGaussianUnitaryPrefix (t : ℝ) {n : ℕ} (hn : n≤L) :
    Continuous (fun x : Fin L×I→ℝ ↦ crossoverGaussianUnitaryPrefix t x hn) :=
  (continuous_ginibreOrderedFinProduct n).comp (continuous_pi fun i ↦
    (continuous_ginibreHermitianCoordinateExp.comp (continuous_crossoverCompactHeatCoordinates t)).comp
      (continuous_pi fun p ↦ continuous_apply (Fin.castLE hn i,p)))

set_option maxHeartbeats 10500000 in
theorem norm_crossoverGaussianUnitaryPrefix_sub_le [Nonempty (Fin k)]
    {t : ℝ} (ht : 0<t) (x : Fin L×I→ℝ) {n m : ℕ} (hnm : n≤m) (hm : m≤L) :
    let i (j : Fin (m-n)) := ginibreIntervalSite hm j
    ‖(crossoverGaussianUnitaryPrefix t x hm).val-
      (crossoverGaussianUnitaryPrefix t x (hnm.trans hm)).val‖≤
        Real.sqrt t*(∑ j : Fin (m-n),∑ p : I, |x (i j,p)|) := by
  intro i
  let u := crossoverGaussianUnitaryStep t x
  let v := crossoverGaussianUnitaryPrefix t x (hnm.trans hm)
  let w := ginibreOrderedFinProduct (fun j : Fin (m-n) ↦ u (i j))
  have hV : crossoverGaussianUnitaryPrefix t x hm=v*w := by
    rw [show crossoverGaussianUnitaryPrefix t x hm = ginibreGroupIntervalProduct u 0 m from
      (ginibreGroupIntervalProduct_prefix u hm).symm,
      ← ginibreGroupIntervalProduct_add_adjacent u (Nat.zero_le n) hnm hm,
      ginibreGroupIntervalProduct_prefix u (hnm.trans hm)]
    unfold ginibreGroupIntervalProduct
    rw [dite_eq_left hm]
    rfl
  rw [hV]
  change ‖v.val*w.val-v.val‖≤_
  rw [show v.val*w.val-v.val=v.val*(w.val-1) by rw [mul_sub,mul_one],CStarRing.norm_coe_unitary_mul]
  have hStep := norm_compactGaussianBlockProduct_sub_one_le ht (fun j (p : I) ↦ x (i j,p))
  refine hStep.trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [Real.sqrt_mul ht.le]
  exact mul_le_mul_of_nonneg_left (sqrt_sum_sq_le_sum_abs _) (Real.sqrt_nonneg _)

theorem norm_crossoverGaussianUnitaryPrefix_sub_eq_tail_le [Nonempty (Fin k)]
    {t : ℝ} (ht : 0<t) (x : Fin L×I→ℝ) {n : ℕ} (hn : n≤L) :
    let i (j : Fin (L-n)) := Fin.cast (Nat.add_sub_of_le hn) (Fin.natAdd n j)
    ‖(crossoverGaussianUnitaryPrefix t x le_rfl).val-
      (crossoverGaussianUnitaryPrefix t x hn).val‖≤
        Real.sqrt t*(∑ j : Fin (L-n),∑ p : I, |x (i j,p)|) := by
  exact norm_crossoverGaussianUnitaryPrefix_sub_le ht x hn le_rfl

set_option maxHeartbeats 9000000 in
theorem integral_norm_crossoverGaussianUnitaryPrefix_sub_interval_le [Nonempty (Fin k)]
    {t : ℝ} (ht : 0<t) {n m : ℕ} (hnm : n≤m) (hm : m≤L) :
    let μ := Measure.pi (fun _ : Fin L×I ↦ gaussianReal 0 1)
    (∫ x,‖(crossoverGaussianUnitaryPrefix t x hm).val-
      (crossoverGaussianUnitaryPrefix t x (hnm.trans hm)).val‖ ∂μ)≤
        Real.sqrt t*(m-n:ℕ)*(Fintype.card I)*(∫ z : ℝ,|z| ∂gaussianReal 0 1) := by
  intro μ
  let hn := hnm.trans hm
  let F (x : Fin L×I→ℝ) :=
    ‖(crossoverGaussianUnitaryPrefix t x hm).val-(crossoverGaussianUnitaryPrefix t x hn).val‖
  let i (j : Fin (m-n)) : Fin L := ginibreIntervalSite hm j
  let Q (x : Fin L×I→ℝ) := ∑ j : Fin (m-n),∑ p : I,|x (i j,p)|
  have hF (x : Fin L×I→ℝ) : F x≤2 := by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [CStarRing.norm_coe_unitary,CStarRing.norm_coe_unitary]
    norm_num
  have hFm : Continuous F := ((continuous_subtype_val.comp (continuous_crossoverGaussianUnitaryPrefix t hm)).sub
    (continuous_subtype_val.comp (continuous_crossoverGaussianUnitaryPrefix t hn))).norm
  have hFi : Integrable F μ := (integrable_const (2:ℝ)).mono' hFm.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hF x)
  have hAbs : Integrable (fun z : ℝ ↦ |z|) (gaussianReal 0 1) := by
    simpa only [pow_one] using (integrable_pow_crossoverStdGaussian 1).abs
  have hMP (j : Fin (m-n)) (p : I) : MeasurePreserving (fun x : Fin L×I→ℝ ↦ x (i j,p)) μ (gaussianReal 0 1) :=
    measurePreserving_eval _ _
  have hq (j : Fin (m-n)) (p : I) : Integrable (fun x : Fin L×I→ℝ ↦ |x (i j,p)|) μ :=
    (hMP j p).integrable_comp_of_integrable hAbs
  have hQi : Integrable Q μ :=
    integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun p _ ↦ hq j p
  have hRead (j : Fin (m-n)) (p : I) :
      (∫ x : Fin L×I→ℝ,|x (i j,p)| ∂μ)=∫ z : ℝ,|z| ∂gaussianReal 0 1 := by
    have h := integral_map (hMP j p).aemeasurable (f:=fun z : ℝ ↦ |z|)
      continuous_abs.aestronglyMeasurable
    rw [(hMP j p).map_eq] at h
    exact h.symm
  calc
    _ ≤ ∫ x,Real.sqrt t*Q x ∂μ :=
      integral_mono hFi (hQi.const_mul _) (fun x ↦ norm_crossoverGaussianUnitaryPrefix_sub_le ht x hnm hm)
    _ = _ := by
      rw [integral_const_mul]
      unfold Q
      rw [integral_finsetSum _ (fun j _ ↦ integrable_finsetSum _ (fun p _ ↦ hq j p))]
      simp_rw [integral_finsetSum _ (fun p _ ↦ hq _ p),hRead]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

theorem integral_norm_crossoverGaussianUnitaryPrefix_sub_le [Nonempty (Fin k)]
    {t : ℝ} (ht : 0<t) {n : ℕ} (hn : n≤L) :
    let μ := Measure.pi (fun _ : Fin L×I ↦ gaussianReal 0 1)
    (∫ x,‖(crossoverGaussianUnitaryPrefix t x le_rfl).val-
      (crossoverGaussianUnitaryPrefix t x hn).val‖ ∂μ)≤
        Real.sqrt t*(L-n:ℕ)*(Fintype.card I)*(∫ z : ℝ,|z| ∂gaussianReal 0 1) :=
  integral_norm_crossoverGaussianUnitaryPrefix_sub_interval_le ht hn le_rfl

end NHBandPoisson
