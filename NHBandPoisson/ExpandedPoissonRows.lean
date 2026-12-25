module

public import NHBandPoisson.ExpandedPoissonMarked

/-! Single-row disintegration of the marked measure, including the
normalization by the number of sites and the Gaussian likelihood in (7.2). -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace NHBandPoisson.ExpandedPoisson

variable {W n : ℕ}

theorem M_row_density (hW : 0<W) (hn : 0<n) (i j : Site W n) (z : ℂ)
    {H : ℂ × BandMatrix W n → ℝ≥0∞} (hH : Measurable H) :
    ((W*n:ℕ):ℝ≥0∞) * (∫⁻ p in {p | p.2 = i}, H (z,p.1) ∂M j z) =
      ENNReal.ofReal Real.pi * boxRowMarkedDensity (probeOpenSupport W n) i H z := by
  have hs : MeasurableSet {p : Marked W n | p.2 = i} :=
    measurable_snd (measurableSet_singleton i)
  have hf : Measurable (fun p : Marked W n ↦ H (z,p.1)) :=
    hH.comp (measurable_const.prodMk measurable_fst)
  rw [← lintegral_indicator hs,lintegral_M j z (hf.indicator hs),
    ← lintegral_probeOpenIntensity_row hW hn i j z hH,probeOpenIntensity,
    lintegral_smul_measure,smul_eq_mul]
  have he (X : BandMatrix W n) :
      (∑ l, probeRowWeight l z X * {p : Marked W n | p.2 = i}.indicator
        (fun p ↦ H (z,p.1)) (X,l)) = probeRowWeight i z X * H (z,X) := by
    rw [Finset.sum_eq_single i]
    · simp [Set.indicator]
    · intro l _ hl
      simp [Set.indicator,hl]
    · simp
  simp_rw [he]
  ac_rfl

theorem equation_7_2 (hW : 0<W) (hn : 0<n) (i j : Site W n) (z : ℂ)
    {H : ℂ × BandMatrix W n → ℝ≥0∞} (hH : Measurable H) :
    ((W*n:ℕ):ℝ≥0∞) * (∫⁻ p in {p | p.2 = i}, H (z,p.1) ∂M j z) =
      ∫⁻ x, ENNReal.ofReal (Real.exp (-probeOpenShift i z x)) *
        (∫⁻ y, H (z,probeOpenMatrix i x (gaussianRowAtAction (probeOpenValue i x z) z y))
          ∂probeGaussianLaw (OpenRowColumns i) (probeOpenVariance W)) ∂probeExteriorLaw i := by
  rw [M_row_density hW hn i j z hH,boxRowMarkedDensity,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  unfold gaussianRowMarkedIntensity
  dsimp only
  rw [← mul_assoc,← ENNReal.ofReal_mul Real.pi_pos.le,mul_div_cancel₀ _ Real.pi_ne_zero,
    probeOpenShift,probeShiftCost,probeGaussianScale_sq,neg_div]
  rfl

theorem M_row (hW : 0<W) (hn : 0<n) (i j : Site W n) (z : ℂ) :
    M j z {p | p.2 = i} ≤ ((W*n:ℕ):ℝ≥0∞)⁻¹ := by
  have h := M_row_density hW hn i j z (measurable_const (a:=(1:ℝ≥0∞)))
  rw [setLIntegral_one] at h
  have h0 : ((W*n:ℕ):ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.mul_pos hW hn).ne'
  apply (ENNReal.mul_le_mul_iff_right h0 (ENNReal.natCast_ne_top _)).mp
  rw [h,ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top _)]
  refine (mul_le_mul_right (poisson_openRow_density_le i z) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul Real.pi_pos.le,mul_one_div_cancel Real.pi_ne_zero,ENNReal.ofReal_one]

theorem M_block (hW : 0<W) (hn : 0<n) (k : Fin n) (j : Site W n) (z : ℂ) :
    M j z {p | p.2.1 = k} ≤ (n:ℝ≥0∞)⁻¹ := by
  let E (a : Fin W) := {p : Marked W n | p.2 = (k,a)}
  have h : {p : Marked W n | p.2.1 = k} ⊆ ⋃ a, E a :=
    fun p hp ↦ mem_iUnion.mpr ⟨p.2.2,Prod.ext hp rfl⟩
  refine (measure_mono h).trans ((measure_iUnion_le E).trans ?_)
  rw [tsum_fintype]
  refine (Finset.sum_le_sum (fun a _ ↦ M_row hW hn (k,a) j z)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,
    ENNReal.mul_inv,← mul_assoc,ENNReal.mul_inv_cancel _ (ENNReal.natCast_ne_top _),one_mul]
  · exact_mod_cast hW.ne'
  · exact Or.inr (ENNReal.natCast_ne_top _)
  · exact Or.inl (ENNReal.natCast_ne_top _)

end NHBandPoisson.ExpandedPoisson
