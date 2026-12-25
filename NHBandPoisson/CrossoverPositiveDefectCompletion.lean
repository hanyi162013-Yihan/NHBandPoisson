module

public import NHBandPoisson.CrossoverPositiveDefectGaussian
public import NHBandPoisson.CrossoverDefectPrecisionSplit

/-! The Gaussian coordinates added on deleted sites can be integrated
exactly, even with a mark on the retained coordinates. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {k n : ℕ}
local notation "J" => Fin n
local notation "K" => GinibreHermitianComponent (k+1)
local notation "Good[" D "]" => {i : J // i ∉ D}

def crossoverPositiveDefectZeroExtend (D : Finset J) (y : Good[D] → K → ℝ) : J × K → ℝ :=
  fun p ↦ if h : p.1 ∈ D then 0 else y ⟨p.1,h⟩ p.2

theorem measurable_crossoverPositiveDefectZeroExtend (D : Finset J) :
    Measurable (crossoverPositiveDefectZeroExtend (k := k) D) := by
  apply measurable_pi_iff.mpr
  rintro ⟨i,p⟩
  by_cases h : i ∈ D
  · simpa only [crossoverPositiveDefectZeroExtend,dite_eq_left h] using
      (measurable_const : Measurable (fun _ : Good[D] → K → ℝ ↦ (0:ℝ)))
  · have hM : Measurable (fun y : Good[D] → K → ℝ ↦ y ⟨i,h⟩ p) :=
      (measurable_pi_apply p).comp (measurable_pi_apply (⟨i,h⟩ : Good[D]))
    change Measurable (fun y : Good[D] → K → ℝ ↦
      if h' : i ∈ D then 0 else y ⟨i,h'⟩ p)
    simp only [dite_eq_right h]
    exact hM

theorem crossoverPositiveDefectPrecision_form_split (D : Finset J) (q c : ℝ)
    (x : J × K → ℝ) :
    let A := crossoverPositiveDefectPrecision k q c D
    let y := crossoverPositiveDefectZeroExtend D (fun i p ↦ x (i.val,p))
    x ⬝ᵥ A *ᵥ x = y ⬝ᵥ A *ᵥ y + ∑ i ∈ D, ∑ p : K, (x (i,p))^2 := by
  intro A y
  have h (p : K) := crossoverDefectPrecision_form_split q c D (fun i ↦ x (i,p))
  dsimp only [A]
  rw [crossoverPositiveDefectPrecision_form,crossoverPositiveDefectPrecision_form]
  simp only [y,crossoverPositiveDefectZeroExtend,dite_eq_ite]
  simp_rw [h,Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

set_option maxHeartbeats 3600000 in
theorem lintegral_crossoverPositiveDefectPrecision_completed_marked (D : Finset J)
    (q c : ℝ) {W : ℝ} (hW : 0 < W) (F : (Good[D] → K → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    let A := crossoverPositiveDefectPrecision k q c D
    let g (y : Good[D] → K → ℝ) :=
      let u := crossoverPositiveDefectZeroExtend D y
      ENNReal.ofReal (Real.exp (-W*(u ⬝ᵥ A *ᵥ u)))
    (∫⁻ x : J × K → ℝ, ENNReal.ofReal (Real.exp (-W*(x ⬝ᵥ A *ᵥ x))) *
      F (fun i p ↦ x (i.val,p))) =
      ENNReal.ofReal (Real.sqrt (Real.pi/W))^(D.card * Fintype.card K) *
        ∫⁻ y, g y * F y := by
  intro A g
  let B := {i : J // i ∈ D}
  let R := Good[D]
  let P := (MeasurableEquiv.curry J K ℝ)
  let e := (Equiv.sumCompl fun i : J ↦ i ∈ D).symm
  let t := fun _ : B ⊕ R ↦ K → ℝ
  let E := ((MeasurableEquiv.piCongrLeft t e).trans (MeasurableEquiv.sumPiEquivProdPi t))
  let T := P.trans E
  have hT : MeasurePreserving T volume volume :=
    ((volume_measurePreserving_sumPiEquivProdPi t).comp
      (volume_measurePreserving_piCongrLeft t e)).comp
      (measurePreserving_curry_const (volume : Measure ℝ))
  have hRead (x : J × K → ℝ) (i : J) :
      Sum.elim (T x).1 (T x).2 (e i) = fun p : K ↦ x (i,p) := by
    have he (j : B ⊕ R) : Sum.elim (T x).1 (T x).2 j =
        (MeasurableEquiv.piCongrLeft t e (P x)) j := by cases j <;> rfl
    rw [he]
    exact MeasurableEquiv.piCongrLeft_apply_apply e (β := t) (P x) i
  have hB (x : J × K → ℝ) (i : B) : (T x).1 i = fun p ↦ x (i.val,p) := by
    have h := hRead x i.val
    rw [show e i.val = .inl i from Equiv.sumCompl_symm_apply_pos i] at h
    exact h
  have hR (x : J × K → ℝ) : (T x).2 = fun i p ↦ x (i.val,p) := by
    funext i
    have h := hRead x i.val
    rw [show e i.val = .inr i from Equiv.sumCompl_symm_apply_neg i] at h
    exact h
  let f (z : B → K → ℝ) := ENNReal.ofReal (Real.exp (-W*∑ i : B, ∑ p : K, (z i p)^2))
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by
    have h : Continuous (fun x : J × K → ℝ ↦ -W*(x ⬝ᵥ A *ᵥ x)) := by
      unfold dotProduct Matrix.mulVec
      fun_prop
    exact (Real.continuous_exp.measurable.comp
      (h.measurable.comp (measurable_crossoverPositiveDefectZeroExtend D))).ennreal_ofReal
  have hGF : Measurable (fun y ↦ g y*F y) := hg.mul hF
  have hM : Measurable (fun z : (B → K → ℝ) × (R → K → ℝ) ↦ f z.1*(g z.2*F z.2)) :=
    (hf.comp measurable_fst).mul (hGF.comp measurable_snd)
  have hPoint (x : J × K → ℝ) :
      ENNReal.ofReal (Real.exp (-W*(x ⬝ᵥ A *ᵥ x)))*F (fun i p ↦ x (i.val,p)) =
        f (T x).1*(g (T x).2*F (T x).2) := by
    rw [crossoverPositiveDefectPrecision_form_split D q c x,hR]
    have hS : (∑ i : B, ∑ p : K, ((T x).1 i p)^2) = ∑ i ∈ D, ∑ p : K, (x (i,p))^2 := by
      simp_rw [hB]
      exact Finset.sum_attach D (fun i : J ↦ ∑ p : K, (x (i,p))^2)
    unfold f g
    rw [hS,mul_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _),
      mul_comm (ENNReal.ofReal (Real.exp (-W * _))),mul_assoc]
  simp_rw [hPoint]
  rw [hT.lintegral_comp hM]
  change (∫⁻ z : (B → K → ℝ) × (R → K → ℝ), f z.1*(g z.2*F z.2)
    ∂(volume : Measure (B → K → ℝ)).prod volume) = _
  rw [lintegral_prod_mul hf.aemeasurable hGF.aemeasurable]
  congr 1
  let h (x : ℝ) := ENNReal.ofReal (Real.exp (-W*x^2))
  have hh : Measurable h := by unfold h; fun_prop
  have hI : (∫⁻ x, h x) = ENNReal.ofReal (Real.sqrt (Real.pi/W)) := by
    unfold h
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq hW)
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _),integral_gaussian]
  let u (x : K → ℝ) := ∏ p : K, h (x p)
  have hu : Measurable u :=
    Finset.measurable_fun_prod _ fun p _ ↦ hh.comp (measurable_pi_apply p)
  have hFub (z : B → K → ℝ) : f z = ∏ i : B, u (z i) := by
    unfold f u h
    simp only [Finset.mul_sum,Real.exp_sum]
    rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Finset.prod_nonneg (fun _ _ ↦ Real.exp_nonneg _))]
    exact Finset.prod_congr rfl (fun _ _ ↦ ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _))
  simp_rw [hFub]
  rw [lintegral_pi_prod _ (fun _ ↦ hu)]
  unfold u
  rw [lintegral_pi_prod _ (fun _ ↦ hh),hI]
  simp only [Finset.prod_const,Finset.card_univ,← pow_mul]
  rw [Nat.mul_comm,show Fintype.card B = D.card from Fintype.card_coe D]

end NHBandPoisson
