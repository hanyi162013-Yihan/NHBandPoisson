module

public import NHBandPoisson.PoissonTailWindow

/-! Only distances up to W are needed for the inverse ratio estimate
of (4.4). The forward estimate controls both the neighborhood and the
unnormalized sum over the whole path. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

/-- The second inequality of (4.4), restricted to d ≤ W. -/
def PoissonOpenLocalInverseRatio : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C > 0, ∃ W₀ : ℕ, ∀ W n : ℕ,
    W₀ ≤ W → 1 ≤ W → W ≤ n → n ≤ W ^ 2 → ∀ z ∈ bulk δ,
    ∀ i : Site W n, ∀ b : Fin n, openBlockDistance i.1 b ≤ W →
      (∫⁻ A, ENNReal.ofReal (Real.sqrt (blockMass (pinnedRowCandidate A z i) i.1 /
        blockMass (pinnedRowCandidate A z i) b)) ∂openMatrixLaw W n) ≤ ENNReal.ofReal C

private theorem probeWindow_mean_le (k : Fin n) (d : ℕ)
    {f : Fin n → BandMatrix W n → ℝ} (hf : ∀ j,Measurable (f j))
    (hp : ∀ j A,0 ≤ f j A) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ j,openBlockDistance k j ≤ d →
      (∫⁻ A,ENNReal.ofReal (f j A) ∂openMatrixLaw W n) ≤ ENNReal.ofReal C) :
    (∫⁻ A,ENNReal.ofReal (∑ j ∈ probeWindow d k,f j A) ∂openMatrixLaw W n) ≤
      ENNReal.ofReal ((2*(d:ℝ)+1)*C) := by
  have he (A) : ENNReal.ofReal (∑ j ∈ probeWindow d k,f j A) =
      ∑ j ∈ probeWindow d k,ENNReal.ofReal (f j A) :=
    ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hp j A
  have hm (j) : Measurable fun A ↦ ENNReal.ofReal (f j A) := (hf j).ennreal_ofReal
  simp_rw [he]
  rw [lintegral_finsetSum _ fun j _ ↦ hm j]
  refine (Finset.sum_le_sum fun j hj ↦ h j (Finset.mem_filter.mp hj).2).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by exact_mod_cast probeWindow_card_le d k) hC)

private theorem probeTail_combine (hW : 0<W)
    {F G H : BandMatrix W n → ℝ} (hG : Measurable G) (hH : Measurable H)
    (hf : ∀ A,0≤F A) (hg : ∀ A,0≤G A) (hh : ∀ A,0≤H A)
    {C D E : ℝ} (hC : 0≤C) (hD : 0≤D) (hE : 0≤E)
    (h₁ : (∫⁻ A,ENNReal.ofReal (F A) ∂openMatrixLaw W n) ≤ ENNReal.ofReal C)
    (h₂ : (∫⁻ A,ENNReal.ofReal (G A) ∂openMatrixLaw W n) ≤ ENNReal.ofReal (D*W))
    (h₃ : (∫⁻ A,ENNReal.ofReal (H A) ∂openMatrixLaw W n) ≤ ENNReal.ofReal (E*W)) :
    (∫⁻ A,ENNReal.ofReal (F A + G A / W + H A / W) ∂openMatrixLaw W n) ≤
      ENNReal.ofReal (C+D+E) := by
  have hw : 0<(W:ℝ) := by exact_mod_cast hW
  have he (A) : ENNReal.ofReal (F A + G A / W + H A / W) =
      ENNReal.ofReal (F A) + ENNReal.ofReal (W:ℝ)⁻¹ * ENNReal.ofReal (G A) +
        ENNReal.ofReal (W:ℝ)⁻¹ * ENNReal.ofReal (H A) := by
    rw [ENNReal.ofReal_add (add_nonneg (hf A) (div_nonneg (hg A) hw.le)) (div_nonneg (hh A) hw.le),
      ENNReal.ofReal_add (hf A) (div_nonneg (hg A) hw.le),← inv_mul_eq_div,← inv_mul_eq_div,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
  have hm {K : BandMatrix W n → ℝ} (hk : Measurable K) :
      Measurable (fun A ↦ ENNReal.ofReal (W:ℝ)⁻¹ * ENNReal.ofReal (K A)) :=
    measurable_const.mul hk.ennreal_ofReal
  simp_rw [he]
  rw [lintegral_add_right _ (hm hH),lintegral_add_right _ (hm hG),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (add_le_add (add_le_add h₁ (mul_le_mul_right h₂ _)) (mul_le_mul_right h₃ _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    show (W:ℝ)⁻¹*(D*W) = D by field_simp,show (W:ℝ)⁻¹*(E*W) = E by field_simp,
    ENNReal.ofReal_add (by positivity) hE,ENNReal.ofReal_add hC hD]

theorem probeTailCost_mean_le (hW : 0<W) (i : Site W n) (z : ℂ)
    {C c D : ℝ} (hC : 0<C) (hc : 0<c) (hD : 0<D)
    (hr : ∀ j, (∫⁻ A, ENNReal.ofReal (probeMassRatio i j (pinnedRowCandidate A z i))
      ∂openMatrixLaw W n) ≤ ENNReal.ofReal (C * Real.exp (-(c/W) * (openBlockDistance i.1 j:ℝ))))
    (hl : ∀ j, openBlockDistance i.1 j ≤ W →
      (∫⁻ A, ENNReal.ofReal (Real.sqrt (blockMass (pinnedRowCandidate A z i) i.1 /
        blockMass (pinnedRowCandidate A z i) j)) ∂openMatrixLaw W n) ≤ ENNReal.ofReal D) :
    (∫⁻ A,ENNReal.ofReal (probeTailCost i.1 (pinnedRowCandidate A z i)) ∂openMatrixLaw W n) ≤
      ENNReal.ofReal ((2*(↑(1:ℕ):ℝ)+1)*C + 3*D + C*(2*(1+c⁻¹))) := by
  let f (k j : Fin n) (A : BandMatrix W n) := Real.sqrt (blockMass (pinnedRowCandidate A z i) k /
    blockMass (pinnedRowCandidate A z i) j)
  have hf (k j : Fin n) : Measurable (f k j) :=
    ((continuous_blockMass k).measurable.div (continuous_blockMass j).measurable).sqrt.comp
      (measurable_pinnedRowCandidate_fixedParameter z i)
  refine probeTail_combine (F:=fun A ↦ ∑ j ∈ probeWindow 1 i.1,f j i.1 A)
    (G:=fun A ↦ ∑ j ∈ probeWindow W i.1,f i.1 j A)
    (H:=fun A ↦ probeProfileCost i (pinnedRowCandidate A z i)) hW
    (Finset.measurable_fun_sum _ fun j _ ↦ hf _ j)
    ((measurable_probeProfileCost i).comp (measurable_pinnedRowCandidate_fixedParameter z i))
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
    (by positivity) (by positivity) (by positivity) ?_ ?_
    (lintegral_probeProfileCost_le hW i z hC hc hr)
  · refine probeWindow_mean_le i.1 1 (fun j ↦ hf j i.1) (fun _ _ ↦ Real.sqrt_nonneg _) hC.le ?_
    intro j _
    exact (hr j).trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hC.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by positivity)) (by positivity)))))
  · refine (probeWindow_mean_le i.1 W (hf i.1) (fun _ _ ↦ Real.sqrt_nonneg _) hD.le hl).trans ?_
    have h : (1:ℝ) ≤ W := by exact_mod_cast hW
    apply ENNReal.ofReal_le_ofReal
    nlinarith

end NHBandPoisson

