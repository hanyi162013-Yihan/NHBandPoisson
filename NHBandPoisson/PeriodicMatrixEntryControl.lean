module

public import NHBandPoisson.GaussianRowNoiseMoment
public import NHBandPoisson.GaussianJoiningBondMoment

/-! A polynomially large entry cutoff holds with high probability
for the whole periodic matrix. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {W L : ℕ}

theorem ae_matrixLaw_off_band_zero {x y : Site W L} (h : ¬Adjacent x.1 y.1) :
    ∀ᵐ A ∂matrixLaw W L,A x y=0 := by
  rw [matrixLaw]
  have hS : MeasurableSet {A : BandMatrix W L | A x y=0} :=
    (measurableSet_singleton 0).preimage Matrix.measurable_apply
  apply (ae_map_iff (continuous_assemble W L).measurable.aemeasurable hS).mpr
  exact ae_of_all _ (fun X ↦ assemble_zero_off_band X h)

theorem ae_matrixLaw_band_supported (W L : ℕ) :
    ∀ᵐ A ∂matrixLaw W L,∀ x y : Site W L,¬Adjacent x.1 y.1 → A x y=0 := by
  simp only [ae_all_iff]
  intro x y h
  exact ae_matrixLaw_off_band_zero h

theorem lintegral_matrixLaw_entry_norm_sq_le_two (hW : 0<W) (x y : Site W L) :
    (∫⁻ A,ENNReal.ofReal (‖A x y‖^2) ∂matrixLaw W L)≤2 := by
  by_cases h : Adjacent x.1 y.1
  · have hM : MeasurePreserving (fun A : BandMatrix W L ↦ A x y) (matrixLaw W L) (entryLaw W) :=
      ⟨Matrix.measurable_apply,matrixLaw_map_entry h⟩
    have hf : Measurable (fun z : ℂ ↦ ENNReal.ofReal (‖z‖^2)) :=
      (continuous_norm.pow 2).measurable.ennreal_ofReal
    change (∫⁻ A,(fun z : ℂ ↦ ENNReal.ofReal (‖z‖^2)) (A x y) ∂matrixLaw W L)≤2
    rw [hM.lintegral_comp hf]
    have h2 := lintegral_entryLaw_norm_rpow_le_two hW (s:=2) (by norm_num) le_rfl
    simpa only [Real.rpow_two] using h2
  · have hEq : (fun A : BandMatrix W L ↦ ENNReal.ofReal (‖A x y‖^2))=ᵐ[matrixLaw W L] 0 := by
      filter_upwards [ae_matrixLaw_off_band_zero h] with A hA
      simp [hA]
    rw [lintegral_congr_ae hEq]
    simp

theorem lintegral_matrixLaw_squareMass_le (hW : 0<W) :
    (∫⁻ A : BandMatrix W L,ENNReal.ofReal (matrixSquareMass A) ∂matrixLaw W L)≤
      ENNReal.ofReal (2*((W*L:ℕ):ℝ)^2) := by
  simp_rw [matrixSquareMass,ENNReal.ofReal_sum_of_nonneg
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  let f (x y : Site W L) (A : BandMatrix W L) := ENNReal.ofReal (‖A x y‖^2)
  have hf (x y) : Measurable (f x y) := (Matrix.measurable_apply.norm.pow_const 2).ennreal_ofReal
  change (∫⁻ A,∑ y,∑ x,f x y A ∂matrixLaw W L)≤_
  rw [lintegral_finsetSum _ (fun y _ ↦ Finset.measurable_fun_sum _ fun x _ ↦ hf x y)]
  simp_rw [lintegral_finsetSum _ (fun x _ ↦ hf x _)]
  calc
    _≤∑ _y : Site W L,∑ _x : Site W L,(2:ℝ≥0∞) :=
      Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun x _ ↦
        lintegral_matrixLaw_entry_norm_sq_le_two hW x y
    _=_ := by
      simp only [Finset.sum_const,Finset.card_univ,card_site,nsmul_eq_mul]
      rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast]
      norm_num
      ring

theorem measureReal_matrixLaw_large_entry_le (hW : 0<W) (hL : 0<L) :
    (matrixLaw W L).real {A | ∃ x y : Site W L,((W*L:ℕ):ℝ)^2<‖A x y‖}≤
      2/((W*L:ℕ):ℝ)^2 := by
  let μ := matrixLaw W L
  let N : ℝ := ((W*L:ℕ):ℝ)
  let S := {A : BandMatrix W L | ∃ x y : Site W L,N^2<‖A x y‖}
  let H (A : BandMatrix W L) := ENNReal.ofReal (matrixSquareMass A)
  have hN : 0<N := by
    change (0:ℝ)<((W*L:ℕ):ℝ)
    exact_mod_cast Nat.mul_pos hW hL
  have hSub : S⊆{A | ENNReal.ofReal (N^4)≤H A} := by
    rintro A ⟨x,y,hxy⟩
    apply ENNReal.ofReal_le_ofReal
    calc
      N^4 = (N^2)^2 := by ring
      _≤‖A x y‖^2 := pow_le_pow_left₀ (sq_nonneg _) hxy.le 2
      _≤matrixSquareMass A := by
        unfold matrixSquareMass
        exact (Finset.single_le_sum (f:=fun k ↦ ‖A k y‖^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ x)).trans
          (Finset.single_le_sum (f:=fun k ↦ ∑ j : Site W L,‖A j k‖^2)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ y))
  have hH : Measurable H := measurable_matrixSquareMass.ennreal_ofReal
  have hMarkov : ENNReal.ofReal (N^4)*μ S≤ENNReal.ofReal (2*N^2) := by
    refine le_trans ?_ ((mul_meas_ge_le_lintegral hH (ENNReal.ofReal (N^4))).trans
      (lintegral_matrixLaw_squareMass_le hW))
    gcongr
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hMarkov
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)] at hReal
  change (μ S).toReal≤2/N^2
  apply (le_div_iff₀ (sq_pos_of_pos hN)).mpr
  calc
    _=(N^4*(μ S).toReal)/(N^2) := by field_simp
    _≤(2*N^2)/(N^2) := div_le_div_of_nonneg_right hReal (sq_nonneg _)
    _=_ := by field_simp

end NHBandPoisson
