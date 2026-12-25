module

public import NHBandPoisson.CrossoverDefectGaussianVolume
public import NHBandPoisson.GinibreScalarTangentFreeLaw
public import NHBandPoisson.HermitianConeOpenPath

/-! Lebesgue normalization when releasing the scalar sum constraint. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

private theorem continuous_snoc_pair (n : ℕ) :
    Continuous (fun p : ℝ × (Fin n → ℝ) ↦ Fin.snoc (α := fun _ ↦ ℝ) p.2 p.1) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa only [Fin.snoc_last] using (continuous_fst : Continuous (Prod.fst : ℝ × (Fin n → ℝ) → ℝ))
  · simp only [Fin.snoc_castSucc]
    exact (continuous_apply j).comp continuous_snd

private theorem lintegral_crossoverSumCoordinates {n : ℕ} {f : (Fin (n+1) → ℝ) → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ x, f x) = ∫⁻ s : ℝ, ∫⁻ y : Fin n → ℝ, f (Fin.snoc y (s - ∑ i, y i)) := by
  let p := finRotate (n+1)
  let e₀ := MeasurableEquiv.piCongrLeft (fun _ : Fin (n+1) ↦ ℝ) p
  let e := e₀.symm
  have he : MeasurePreserving e volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) p).symm e₀
  let F (u : ℝ × (Fin n → ℝ)) := f (Fin.snoc u.2 u.1)
  let G (u : ℝ × (Fin n → ℝ)) := f (Fin.snoc u.2 (u.1 - ∑ i, u.2 i))
  have hF : Measurable F := hf.comp (continuous_snoc_pair n).measurable
  have hG : Measurable G := hF.comp
    ((measurable_fst.sub (Finset.measurable_fun_sum _ fun i _ ↦ (measurable_pi_apply i).comp measurable_snd)).prodMk measurable_snd)
  calc
    _ = ∫⁻ x, f (e x) := (he.lintegral_comp hf).symm
    _ = ∫⁻ s : ℝ, ∫⁻ y : Fin n → ℝ, F (s,y) := by
      change (∫⁻ x, (f ∘ e) x ∂Measure.pi (fun _ : Fin (n+1) ↦ volume)) = _
      rw [lintegral_pi_fin_cons volume n (hf.comp e.measurable)]
      apply lintegral_congr
      intro s
      apply lintegral_congr
      intro y
      change f (e (Fin.cons s y)) = f (Fin.snoc y s)
      apply congrArg f
      rw [Fin.snoc_eq_cons_rotate]
      rfl
    _ = _ := by
      change (∫⁻ s, ∫⁻ y, F (s,y)) = ∫⁻ s, ∫⁻ y, G (s,y)
      rw [lintegral_lintegral_swap (f := fun s y ↦ F (s,y)) hF.aemeasurable,
        lintegral_lintegral_swap (f := fun s y ↦ G (s,y)) hG.aemeasurable]
      apply lintegral_congr
      intro y
      rw [← lintegral_add_right_eq_self (f := fun s ↦ G (s,y)) (∑ i, y i)]
      apply lintegral_congr
      intro s
      simp [F, G]

/-- The free cyclic Gaussian has the pinned Gaussian volume times the
one-dimensional Gaussian volume of its total sum. -/
theorem lintegral_crossoverGaussian_release_sum (n : ℕ) {q W : ℝ} (hq : q < 1) (hW : 0 < W) :
    (∫⁻ x : Fin (n+1) → ℝ, ENNReal.ofReal (Real.exp (-W * quadraticRingEnergy q x))) =
      ENNReal.ofReal (Real.sqrt (3 * Real.pi * ((n+1:ℕ):ℝ) / (W * (1 - q)))) *
        ∫⁻ y : Fin n → ℝ, ginibreScalarTangentFreeWeight q W y := by
  let L := ((n+1:ℕ):ℝ)
  let r := W * (1 - q) / (3 * L)
  let f (x : Fin (n+1) → ℝ) := ENNReal.ofReal (Real.exp (-W * quadraticRingEnergy q x))
  let g (s : ℝ) := ENNReal.ofReal (Real.exp (-r * s ^ 2))
  let Z := ∫⁻ y : Fin n → ℝ, ginibreScalarTangentFreeWeight q W y
  have hL : 0 < L := by unfold L; positivity
  have hq' : 0 < 1 - q := sub_pos.mpr hq
  have hr : 0 < r := by unfold r; positivity
  have hf : Measurable f := by
    unfold f
    simp_rw [quadraticRingEnergy_eq]
    fun_prop
  have hG (s : ℝ) : (∫⁻ y : Fin n → ℝ, f (Fin.snoc y (s - ∑ i, y i))) = g s * Z := by
    let m := s / L
    let shift (y : Fin n → ℝ) : Fin n → ℝ := y + fun _ ↦ m
    let w (y : Fin n → ℝ) : RingIncrements (n+1) :=
      ⟨Fin.snoc y (-∑ i, y i), by
        change (∑ i, Fin.snoc y (-∑ j, y j) i) = 0
        rw [Fin.sum_univ_castSucc]
        simp⟩
    rw [← lintegral_add_right_eq_self
      (f := fun y : Fin n → ℝ ↦ f (Fin.snoc y (s - ∑ i, y i))) (fun _ ↦ m)]
    change (∫⁻ y : Fin n → ℝ, f (Fin.snoc (shift y) (s - ∑ i, shift y i))) = _
    have hShift (y : Fin n → ℝ) :
        Fin.snoc (shift y) (s - ∑ i, shift y i) =
          fun i ↦ (w y).val i + m := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [w, shift, Fin.snoc_last, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hm : L * m = s := by unfold m; field_simp
        change s - ((∑ i, y i) + (n:ℝ) * m) = -(∑ i, y i) + m
        dsimp only [L] at hm
        push_cast at hm
        linarith only [hm]
      · simp only [Fin.snoc_castSucc, w, shift, Pi.add_apply]
    have hSplit (y : Fin n → ℝ) :
        f (Fin.snoc (shift y) (s - ∑ i, shift y i)) =
          g s * ginibreScalarTangentFreeWeight q W y := by
      rw [hShift]
      unfold f
      rw [quadraticRingEnergy_add_constant]
      have hExp : -W * (quadraticRingEnergy q (w y).val + (1-q)/3 * ((n+1:ℕ):ℝ) * m^2) =
          -r * s^2 + (-W * quadraticRingEnergy q (w y).val) := by
        unfold r m
        change -W * (quadraticRingEnergy q (w y).val + (1-q)/3 * L * (s/L)^2) = _
        field_simp
        ring
      rw [hExp, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
      rfl
    simp_rw [hSplit]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_crossoverSumCoordinates hf]
  simp_rw [hG]
  have hg : Measurable g := by unfold g; fun_prop
  rw [lintegral_mul_const _ hg, show (∫⁻ s, g s) = ENNReal.ofReal (Real.sqrt (Real.pi / r)) by
    unfold g
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq hr)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), integral_gaussian]]
  congr 3
  unfold r
  field_simp
  ring

end NHBandPoisson
