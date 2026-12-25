module

public import NHBandPoisson.ComplexMassVolume

/-! Radial mass coordinates for a finite block of complex Lebesgue measure. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure
open scoped BigOperators ENNReal

namespace NHBandPoisson

private theorem lintegral_Ioi_add_right (r : ℝ) (F : ℝ → ℝ≥0∞) :
    (∫⁻ x in Set.Ioi (0 : ℝ), F (x + r)) = ∫⁻ x in Set.Ioi r, F x := by
  have hs : (fun x : ℝ ↦ x + r) ⁻¹' Set.Ioi r = Set.Ioi 0 := by
    ext x
    change r < x + r ↔ 0 < x
    constructor <;> intro hx <;> linarith
  rw [← hs]
  exact (measurePreserving_add_right volume r).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.addRight r).measurableEmbedding F (Set.Ioi r)

/-- Integrate a nonnegative integer power over a bounded positive interval. -/
theorem lintegral_Ioo_pow (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (∫⁻ s in Set.Ioo 0 t, ENNReal.ofReal (s ^ n)) =
      ENNReal.ofReal (t ^ (n + 1)) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hm : IntegrableOn (fun s : ℝ ↦ s ^ n) (Set.Ioc 0 t) :=
    ((continuous_id.pow n).intervalIntegrable 0 t).1
  rw [← ofReal_integral_eq_lintegral_ofReal hm, ← intervalIntegral.integral_of_le ht.le,
    integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero,
    ENNReal.ofReal_div_of_pos (by positivity), Nat.cast_add, Nat.cast_one,
    ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one,
    div_eq_mul_inv]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0 : ℝ)) (b := t))] with s hs
  exact pow_nonneg hs.1.le n

private theorem lintegral_triangular_pow {G : ℝ → ℝ≥0∞} (hG : Measurable G) (n : ℕ) :
    (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ n) * ∫⁻ r in Set.Ioi (0 : ℝ), G (r + s)) =
      ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ *
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (n + 1)) * G t := by
  let F : ℝ × ℝ → ℝ≥0∞ := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2}.indicator
    (fun p ↦ ENNReal.ofReal (p.1 ^ n) * G p.2)
  have hpow : Measurable (fun s : ℝ ↦ ENNReal.ofReal (s ^ n)) :=
    ENNReal.measurable_ofReal.comp (continuous_id.pow n).measurable
  have hF : Measurable F :=
    ((hpow.comp measurable_fst).mul (hG.comp measurable_snd)).indicator
      ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_snd))
  calc
    _ = ∫⁻ s : ℝ, ∫⁻ t : ℝ, F (s, t) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro s
      by_cases hs : 0 < s
      · have he : (fun t : ℝ ↦ F (s, t)) =
            (Set.Ioi s).indicator (fun t ↦ ENNReal.ofReal (s ^ n) * G t) := by
          funext t
          simp [F, Set.indicator, hs]
        rw [he, lintegral_indicator measurableSet_Ioi]
        rw [Set.indicator_of_mem (show s ∈ Set.Ioi (0 : ℝ) from hs), lintegral_Ioi_add_right,
          lintegral_const_mul _ hG]
      · have he : (fun t : ℝ ↦ F (s, t)) = 0 := by
          funext t
          simp [F, hs]
        rw [he, lintegral_zero_fun, Set.indicator_of_notMem (show s ∉ Set.Ioi (0 : ℝ) from hs)]
    _ = ∫⁻ t : ℝ, ∫⁻ s : ℝ, F (s, t) := lintegral_lintegral_swap hF.aemeasurable
    _ = _ := by
      have hmeas : Measurable (fun t ↦ ENNReal.ofReal (t ^ (n + 1)) * G t) :=
        (ENNReal.measurable_ofReal.comp (continuous_id.pow (n + 1)).measurable).mul hG
      rw [← lintegral_const_mul _ hmeas, ← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro t
      have he : (fun s : ℝ ↦ F (s, t)) =
          (Set.Ioo 0 t).indicator (fun s ↦ ENNReal.ofReal (s ^ n) * G t) := by
        funext s
        rfl
      rw [he, lintegral_indicator measurableSet_Ioo, lintegral_mul_const _ hpow]
      by_cases ht : 0 < t
      · rw [Set.indicator_of_mem (show t ∈ Set.Ioi (0 : ℝ) from ht), lintegral_Ioo_pow n ht]
        ac_rfl
      · have hempty : Set.Ioo 0 t = ∅ := Set.Ioo_eq_empty_of_le (le_of_not_gt ht)
        rw [hempty, Measure.restrict_empty, lintegral_zero_measure, zero_mul,
          Set.indicator_of_notMem (show t ∉ Set.Ioi (0 : ℝ) from ht)]

/-- The radial volume constant for `n + 1` complex coordinates. -/
noncomputable def complexBlockMassConstant (n : ℕ) : ℝ≥0∞ :=
  (ENNReal.ofReal Real.pi) ^ (n + 1) * ((n.factorial : ℕ) : ℝ≥0∞)⁻¹

theorem complexBlockMassConstant_ne_zero (n : ℕ) : complexBlockMassConstant n ≠ 0 := by
  unfold complexBlockMassConstant
  exact mul_ne_zero (pow_ne_zero _ (by simp [Real.pi_pos])) (by simp)

theorem complexBlockMassConstant_ne_top (n : ℕ) : complexBlockMassConstant n ≠ ∞ := by
  unfold complexBlockMassConstant
  apply ENNReal.mul_ne_top (by finiteness)
  exact ENNReal.inv_ne_top.2 (by exact_mod_cast (Nat.factorial_pos n).ne')

/-- The squared-length pushforward of Lebesgue measure in a complex block of
width `n + 1` has density `π^(n+1) t^n / n!` on the positive half-line. -/
theorem lintegral_complexBlockMass (n : ℕ) {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ x : Fin (n + 1) → ℂ, G (∑ j, ‖x j‖ ^ 2)) =
      complexBlockMassConstant n * ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ n) * G t := by
  induction n generalizing G with
  | zero =>
    let e := MeasurableEquiv.funUnique (Fin 1) ℂ
    have hpres : MeasurePreserving e (volume : Measure (Fin 1 → ℂ)) (volume : Measure ℂ) :=
      volume_preserving_funUnique (Fin 1) ℂ
    have hm : Measurable (fun z : ℂ ↦ G (‖z‖ ^ 2)) :=
      hG.comp ((continuous_norm (E := ℂ)).pow 2).measurable
    have he := hpres.lintegral_comp hm
    simpa [e, Fin.sum_univ_one, complexBlockMassConstant] using
      he.trans (lintegral_squaredModulus_volume hG)
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ ℂ) 0
    have hpres := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) ↦ (volume : Measure ℂ)) 0
    let F (p : ℂ × (Fin (n + 1) → ℂ)) := G (‖p.1‖ ^ 2 + ∑ i, ‖p.2 i‖ ^ 2)
    have hF : Measurable F := by unfold F; fun_prop
    have he : ∀ x : Fin (n + 2) → ℂ, F (e x) = G (∑ i, ‖x i‖ ^ 2) := by
      intro x
      change G (‖x 0‖ ^ 2 + ∑ i, ‖x ((0 : Fin (n + 2)).succAbove i)‖ ^ 2) = _
      rw [(0 : Fin (n + 2)).sum_univ_succAbove]
    rw [volume_pi, ← lintegral_congr he, hpres.lintegral_comp hF,
      lintegral_prod_symm _ hF.aemeasurable, ← volume_pi]
    calc
      _ = ∫⁻ x : Fin (n + 1) → ℂ, ENNReal.ofReal Real.pi *
          ∫⁻ r in Set.Ioi (0 : ℝ), G (r + ∑ i, ‖x i‖ ^ 2) := by
        apply lintegral_congr
        intro x
        have hm : Measurable (fun r ↦ G (r + ∑ i, ‖x i‖ ^ 2)) :=
          hG.comp (continuous_id.add continuous_const).measurable
        exact lintegral_squaredModulus_volume hm
      _ = ENNReal.ofReal Real.pi *
          (complexBlockMassConstant n *
            ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ n) * ∫⁻ r in Set.Ioi (0 : ℝ), G (r + t)) := by
        have hm : Measurable (fun t : ℝ ↦ ∫⁻ r in Set.Ioi (0 : ℝ), G (r + t)) := by
          apply Measurable.lintegral_prod_right
          have hh : Measurable (fun p : ℝ × ℝ ↦ p.2 + p.1) := by fun_prop
          exact hG.comp hh
        have hmx : Measurable (fun x : Fin (n + 1) → ℂ ↦
            ∫⁻ r in Set.Ioi (0 : ℝ), G (r + ∑ i, ‖x i‖ ^ 2)) := hm.comp (by fun_prop)
        rw [lintegral_const_mul _ hmx, ih hm]
      _ = _ := by
        rw [lintegral_triangular_pow hG]
        unfold complexBlockMassConstant
        have hn : ((n.factorial : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
        rw [Nat.factorial_succ, Nat.cast_mul, ENNReal.mul_inv
          (Or.inl (by simp)) (Or.inr hn), pow_succ _ (n + 1)]
        ac_rfl

end NHBandPoisson
