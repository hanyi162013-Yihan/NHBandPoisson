module

public import NHBandPoisson.SpectralJacobianProbe
public import NHBandPoisson.ProfileDirectionalCurvature

/-! The spectral marginal is finite at every prescribed point. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal Polynomial

namespace NHBandPoisson

private theorem periodicEnergy_eq_zero_add {ℓ : ℕ} (q : ℝ) (y : Fin ℓ → ℝ) :
    periodicEnergy q y = periodicEnergy 0 y +
      q * (3 * (∑ j, (neighborhoodRatio (y ((finRotate ℓ).symm j)) (y j))⁻¹) - (ℓ : ℝ)) := by
  unfold periodicEnergy localEnergy ratioEnergy
  simp only [zero_mul, add_zero, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_one]
  congr 2
  simp only [div_eq_mul_inv, Finset.mul_sum]

/-- The non-Jacobian factors consist of the zero-energy density and a bounded
spectral penalty, because each neighborhood ratio is at least one. -/
theorem profileSpectralGibbs_le_at_probe (m n : ℕ) (z w : ℂ) (x : Fin n → ℝ) :
    profileSpectralWeightWidth m n z * profileGibbsEnergyWidth m n (z, x) ≤
      ENNReal.ofReal (Real.exp (3 * ((m + 1 : ℕ) : ℝ) * (n + 1 : ℝ) * ‖w‖ ^ 2)) *
        (profileSpectralWeightWidth m n w * profileGibbsEnergyWidth m n (w, x)) := by
  let W : ℝ := (m + 1 : ℕ)
  let N := (m + 1) * (n + 1)
  let y := (pinnedIncrementEquiv n x).val
  let R (j : Fin (n + 1)) := neighborhoodRatio (y ((finRotate (n + 1)).symm j)) (y j)
  let s := ∑ j, (R j)⁻¹
  let C := (W / Real.pi) ^ N * Real.exp (-W * periodicEnergy 0 y)
  have hS (u : ℂ) : profileSpectralWeightWidth m n u * profileGibbsEnergyWidth m n (u, x) =
      ENNReal.ofReal (C * Real.exp (-3 * W * ‖u‖ ^ 2 * s)) := by
    unfold profileSpectralWeightWidth profileGibbsEnergyWidth
    change ENNReal.ofReal (((W / Real.pi) * Real.exp (-‖u‖ ^ 2)) ^ N) *
      ENNReal.ofReal (Real.exp (-W * periodicEnergy (‖u‖ ^ 2) y)) = _
    rw [← ENNReal.ofReal_mul (by unfold W; positivity), mul_pow, ← Real.exp_nat_mul]
    unfold C
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    rw [periodicEnergy_eq_zero_add]
    apply congrArg Real.exp
    change ((N : ℝ) * (-‖u‖ ^ 2)) + -W *
        (periodicEnergy 0 y + ‖u‖ ^ 2 * (3 * s - ((n + 1 : ℕ) : ℝ))) = _
    have hN : (N : ℝ) = W * (n + 1 : ℝ) := by simp [N, W]
    rw [hN]
    push_cast
    ring
  have hs₀ : 0 ≤ s := Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr (neighborhoodRatio_pos _ _).le
  have hs₁ : s ≤ (n + 1 : ℝ) := by
    calc
      _ ≤ ∑ _j : Fin (n + 1), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        apply inv_le_one_of_one_le₀
        unfold R neighborhoodRatio
        linarith only [Real.exp_pos (-(y ((finRotate (n + 1)).symm j))), Real.exp_pos (y j)]
      _ = _ := by simp
  rw [hS z, hS w, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  change C * Real.exp (-3 * W * ‖z‖ ^ 2 * s) ≤
    Real.exp (3 * W * (n + 1 : ℝ) * ‖w‖ ^ 2) * (C * Real.exp (-3 * W * ‖w‖ ^ 2 * s))
  rw [mul_left_comm, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by unfold C W; positivity)
  apply Real.exp_le_exp.mpr
  have h0 : 0 ≤ 3 * W * ‖z‖ ^ 2 * s := by unfold W; positivity
  have h1 := mul_nonneg (show 0 ≤ 3 * W * ‖w‖ ^ 2 by unfold W; positivity) (sub_nonneg.mpr hs₁)
  nlinarith only [h0, h1]

/-- The unnormalized marginal density of the pointwise log-profile law. -/
noncomputable def pinnedProfilePartition (m n : ℕ) (z : ℂ) : ℝ≥0∞ :=
  ∫⁻ x : Fin n → ℝ, logProfileWeightWidth m n (z, x)

theorem measurable_pinnedProfilePartition (m n : ℕ) : Measurable (pinnedProfilePartition m n) :=
  (measurable_logProfileWeightWidth m n).lintegral_prod_right'

private theorem ae_pinnedProfilePartition_lt_top (m n : ℕ) (hn : 4 ≤ n + 1) :
    ∀ᵐ z : ℂ ∂volume, pinnedProfilePartition m n z < ∞ := by
  have h := lintegral_countingMeasure_logMassDensity_width m n hn
    (F := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
  simp only [lintegral_const, one_mul, mul_one] at h
  change _ = pinnedChartMassConstantWidth m n * ∫⁻ z : ℂ, pinnedProfilePartition m n z at h
  have hfin : (rightEigenpairCountingMeasure (m + 1) (n + 1)) Set.univ < ∞ := by
    rw [rightEigenpairCountingMeasure_univ]
    exact ENNReal.natCast_lt_top _
  apply ae_lt_top (measurable_pinnedProfilePartition m n)
  intro he
  rw [h, he, ENNReal.mul_top (pinnedChartMassConstantWidth_ne_zero m n)] at hfin
  exact lt_irrefl _ hfin

private theorem exists_probe_with_finitePartition (m n d : ℕ) (hn : 4 ≤ n + 1) :
    ∃ w : Fin d → ℂ, Function.Injective w ∧ ∀ j, pinnedProfilePartition m n (w j) ≠ ∞ := by
  let good : Set ℂ := {w | pinnedProfilePartition m n w < ∞}
  have ha : ∀ᵐ z : ℂ ∂volume, z ∈ good := ae_pinnedProfilePartition_lt_top m n hn
  have hInf : good.Infinite := by
    intro hFin
    have h0 : (volume : Measure ℂ) good = 0 := hFin.countable.measure_zero _
    have h1 : (volume : Measure ℂ) goodᶜ = 0 := ae_iff.mp ha
    have h2 : (volume : Measure ℂ) Set.univ ≤ volume good + volume goodᶜ := by
      rw [← Set.union_compl_self good]
      exact measure_union_le _ _
    rw [h0, h1, add_zero, le_zero_iff] at h2
    exact (Measure.measure_univ_ne_zero.mpr (NeZero.ne (volume : Measure ℂ))) h2
  let e := hInf.natEmbedding
  refine ⟨fun j ↦ (e j.val).val, ?_, fun j ↦ (e j.val).property.ne⟩
  intro j k h
  exact Fin.ext (e.injective (Subtype.ext h))

/-- A single polynomial probe family controls the normalization at
every prescribed spectral point, including at width one. -/
theorem pinnedProfilePartition_ne_top (m n : ℕ) (hn : 4 ≤ n + 1) (z : ℂ) :
    pinnedProfilePartition m n z ≠ ∞ := by
  let W := m + 1
  let a : Fin W := 0
  let d := Fintype.card (Site W (n + 1))
  obtain ⟨w, hw, hFin⟩ := exists_probe_with_finitePartition m n (d + 1) hn
  let C (j : Fin (d + 1)) := ENNReal.ofReal (‖(Lagrange.basis Finset.univ w j).eval z‖ ^ 2)
  let B (j : Fin (d + 1)) :=
    ENNReal.ofReal (Real.exp (3 * (W : ℝ) * (n + 1 : ℝ) * ‖w j‖ ^ 2))
  let G (q : ℂ) (x : Fin n → ℝ) := logProfileWeightWidth m n (q, x)
  let S (q : ℂ) (x : Fin n → ℝ) := profileSpectralWeightWidth m n q * profileGibbsEnergyWidth m n (q, x)
  let J (q : ℂ) (x : Fin n → ℝ) := expectedInvariantJacobian q (alignedVector a (pinnedProfileMass x))
  have h (x : Fin n → ℝ) : G z x ≤ ENNReal.ofReal (d + 1 : ℝ) * ∑ j, (C j * B j) * G (w j) x := by
    have hJ : J z x ≤ ENNReal.ofReal (d + 1 : ℝ) * ∑ j, C j * J (w j) x :=
      expectedInvariantJacobian_le_probe_sum a 0 _ (pinnedProfileMass_pos x) rfl w hw z
    have hS (j : Fin (d + 1)) : S z x ≤ B j * S (w j) x :=
      profileSpectralGibbs_le_at_probe m n z (w j) x
    change S z x * J z x ≤ _
    refine (mul_le_mul_of_nonneg_left hJ zero_le).trans ?_
    rw [← mul_left_comm, Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ zero_le
    apply Finset.sum_le_sum
    intro j _
    change S z x * (C j * J (w j) x) ≤ (C j * B j) * (S (w j) x * J (w j) x)
    exact (mul_le_mul_of_nonneg_right (hS j) zero_le).trans_eq (by ac_rfl)
  have hG (j : Fin (d + 1)) : Measurable (G (w j)) :=
    (measurable_logProfileWeightWidth m n).comp (measurable_const.prodMk measurable_id)
  have hT (j : Fin (d + 1)) : Measurable (fun x ↦ (C j * B j) * G (w j) x) :=
    measurable_const.mul (hG j)
  have hSum : Measurable (fun x ↦ ∑ j, (C j * B j) * G (w j) x) :=
    Finset.measurable_fun_sum _ fun j _ ↦ hT j
  have hbd := lintegral_mono (μ := (volume : Measure (Fin n → ℝ))) h
  rw [lintegral_const_mul _ hSum, lintegral_finsetSum _ (fun j _ ↦ hT j)] at hbd
  simp only [lintegral_const_mul _ (hG _)] at hbd
  apply ne_top_of_le_ne_top _ hbd
  apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
  apply ENNReal.sum_ne_top.mpr
  intro j _
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (hFin j)

end NHBandPoisson
