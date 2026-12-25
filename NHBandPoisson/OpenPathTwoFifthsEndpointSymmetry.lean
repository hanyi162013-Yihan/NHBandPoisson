module

public import NHBandPoisson.OpenPathTwoFifthsBrownian
public import Mathlib.Data.Fin.Rev
public import Mathlib.MeasureTheory.Measure.Tilted

/-! Reversing the open chain preserves the homogeneous Gibbs law and
reverses the sign of its cumulative endpoint. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

def reverseOpenPathIncrements {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ -x (Fin.rev i)

theorem openPathPotential_const_reverse (q : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) :
    openPathPotential (fun _ ↦ q) (reverseOpenPathIncrements x) = openPathPotential (fun _ ↦ q) x := by
  have hLine (y : Fin (n + 1) → ℝ) : openPathFlatLineEnergy q q y 1 =
      openPathPotential (fun _ ↦ q) y := by
    simp only [openPathFlatLineEnergy, ite_self, one_mul]
  have hInt (u v : ℝ) : openPathInteriorEnergy q (-v) (-u) 1 = openPathInteriorEnergy q u v 1 := by
    simp only [openPathInteriorEnergy, localEnergy, neighborhoodRatio, one_mul, neg_neg]
    rw [add_right_comm]
  rw [← hLine (reverseOpenPathIncrements x), ← hLine x, openPathFlatLineEnergy_eq, openPathFlatLineEnergy_eq]
  simp only [reverseOpenPathIncrements, Fin.rev_zero, Fin.rev_last, neg_neg, Fin.rev_castSucc, Fin.rev_succ, hInt]
  have hSum : (∑ j : Fin n, openPathInteriorEnergy q (x (Fin.rev j).castSucc) (x (Fin.rev j).succ) 1) =
      ∑ j : Fin n, openPathInteriorEnergy q (x j.castSucc) (x j.succ) 1 :=
    Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin n)) (fun j ↦ openPathInteriorEnergy q (x j.castSucc) (x j.succ) 1)
  rw [hSum]
  abel

theorem sum_reverseOpenPathIncrements {n : ℕ} (x : Fin n → ℝ) :
    (∑ i, reverseOpenPathIncrements x i) = -(∑ i, x i) := by
  unfold reverseOpenPathIncrements
  rw [Finset.sum_neg_distrib]
  congr 1
  exact Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin n)) x

theorem measurePreserving_reverseOpenPathIncrements (n : ℕ) :
    MeasurePreserving (reverseOpenPathIncrements (n := n)) volume volume := by
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) Fin.revPerm
  have he : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ) Fin.revPerm
  have hn := Measure.measurePreserving_neg (volume : Measure (Fin n → ℝ))
  have h := hn.comp he
  have hE : (fun x : Fin n → ℝ ↦ -x) ∘ e = reverseOpenPathIncrements := by
    funext x i
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n ↦ ℝ) (Fin.revPerm : Equiv.Perm (Fin n)) x (Fin.rev i)
    have hi : (Fin.revPerm : Equiv.Perm (Fin n)) (Fin.rev i) = i := Fin.rev_rev i
    rw [hi] at h
    change -(e x) i = -x (Fin.rev i)
    rw [show e x i = x (Fin.rev i) from h]
  rwa [hE] at h

theorem openPathTwoFifthsGibbsProbabilityLaw_map_reverse (n : ℕ) (W : ℝ) (hW : 1 ≤ W) :
    (openPathTwoFifthsGibbsProbabilityLaw n W hW).map reverseOpenPathIncrements =
      openPathTwoFifthsGibbsProbabilityLaw n W hW := by
  let X := Fin (n + 1) → ℝ
  let g := openPathTwoFifthsGibbsDensity (n := n) W
  let Z := ∫ x, g x
  let D (x : X) := ENNReal.ofReal (g x / Z)
  let R := reverseOpenPathIncrements (n := n + 1)
  have hR : MeasurePreserving R volume volume := measurePreserving_reverseOpenPathIncrements (n + 1)
  have hD : Measurable D := ((measurable_openPathTwoFifthsGibbsDensity W n).div_const _).ennreal_ofReal
  have he : D ∘ R = D := by
    funext x
    unfold D g openPathTwoFifthsGibbsDensity R
    rw [Function.comp_apply, openPathPotential_const_reverse]
  apply ProbabilityMeasure.toMeasure_injective
  change (volume.withDensity D).map R = volume.withDensity D
  calc
    _ = (volume.withDensity (D ∘ R)).map R := congrArg (fun f ↦ (volume.withDensity f).map R) he.symm
    _ = _ := map_withDensity_comp_of_measurePreserving hR hD

theorem integral_exp_endpoint_openPathTwoFifthsGibbs_eq_neg (n : ℕ) (W : ℝ) (hW : 1 ≤ W) (t : ℝ) :
    let μ : Measure (Fin (n + 1) → ℝ) := openPathTwoFifthsGibbsProbabilityLaw n W hW
    (∫ x, Real.exp (t * ∑ i, x i) ∂μ) = ∫ x, Real.exp ((-t) * ∑ i, x i) ∂μ := by
  intro μ
  let R := reverseOpenPathIncrements (n := n + 1)
  let f (x : Fin (n + 1) → ℝ) := Real.exp (t * ∑ i, x i)
  have hf : Measurable f := by unfold f; fun_prop
  have hm : MeasurePreserving R μ μ := ⟨(measurePreserving_reverseOpenPathIncrements _).measurable,
    congrArg (fun P : ProbabilityMeasure (Fin (n + 1) → ℝ) ↦ (P : Measure (Fin (n + 1) → ℝ)))
      (openPathTwoFifthsGibbsProbabilityLaw_map_reverse n W hW)⟩
  have he (x : Fin (n + 1) → ℝ) : f (R x) = Real.exp ((-t) * ∑ i, x i) := by
    unfold f R
    rw [sum_reverseOpenPathIncrements, mul_neg, neg_mul]
  calc
    _ = ∫ x, f (R x) ∂μ := by
      have h := integral_map hm.measurable.aemeasurable (μ := μ) hf.aestronglyMeasurable
      rw [hm.map_eq] at h
      exact h
    _ = _ := integral_congr_ae (ae_of_all _ he)

theorem integral_exp_neg_threeQuarters_endpoint_openPathTwoFifthsTilt_eq_ratio (n : ℕ) (W : ℝ) (hW : 1 ≤ W) :
    let μ : Measure (Fin (n + 1) → ℝ) := openPathTwoFifthsGibbsProbabilityLaw n W hW
    let s (x : Fin (n + 1) → ℝ) := ∑ i, x i
    (∫ x, Real.exp (-(3 / 4) * s x) ∂μ.tilted (fun x ↦ s x / 2)) =
      (∫ x, Real.exp ((1 / 4) * s x) ∂μ) / ∫ x, Real.exp ((1 / 2) * s x) ∂μ := by
  intro μ s
  rw [integral_exp_tilted]
  congr 1
  · have he : (fun x ↦ ((fun y ↦ s y / 2) + (fun y ↦ -(3 / 4) * s y)) x) =
        fun x ↦ -(1 / 4) * s x := by
      funext x
      change s x / 2 + -(3 / 4) * s x = _
      ring
    simp only [he]
    exact (integral_exp_endpoint_openPathTwoFifthsGibbs_eq_neg n W hW (1 / 4)).symm
  · apply integral_congr_ae
    exact ae_of_all _ fun x ↦ congrArg Real.exp (by ring)

end NHBandPoisson
