module

public import NHBandPoisson.RevisedCoreShiftWindow
public import NHBandPoisson.RevisedCoreSourceConditional
public import NHBandPoisson.RevisedCoreOrdinaryTest
public import NHBandPoisson.PoissonRatioAll

/-! On an ordinary path, the common scalar of the two inverse windows
cancels. A fractional power of the squared quotient is bounded by the
sum of at most three block-mass ratios from (4.4). -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

private theorem ordinary_ratio_log_bound (v : BandVector W n) (a b : Fin n)
    {p : ℝ} (hp : 0 < p) :
    (blockMass v a / blockMass v b) ^ p ≤ Real.exp (-p * Real.log (blockMass v b / blockMass v a)) := by
  have h (j : Fin n) : 0 ≤ blockMass v j := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases (div_nonneg (h a) (h b)).eq_or_lt with hz|hz
  · rw [← hz,Real.zero_rpow hp.ne']
    exact Real.exp_nonneg _
  rw [Real.rpow_def_of_pos hz,← inv_div,Real.log_inv]
  exact le_of_eq (congrArg Real.exp (by ring))

theorem revisedCore_ordinary_pinned_power (v : BandVector W n) (i : Site W n)
    (k : Fin n) (hv : 0 < blockMass v i.1) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    (‖revisedCoreWindow k v‖ / ‖revisedCoreWindow i.1 v‖) ^ (2*p) ≤
      ∑ a ∈ revisedCoreBlocks k, Real.exp (-p * Real.log (blockMass v i.1 / blockMass v a)) := by
  have hb (a : Fin n) : 0 ≤ blockMass v a := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs : blockMass v i.1 ≤ ‖revisedCoreWindow i.1 v‖^2 := by
    rw [revisedCore_blocks_sq]
    exact Finset.single_le_sum (f:=blockMass v) (fun a _ ↦ hb a)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl rfl⟩)
  rw [Real.rpow_mul (div_nonneg (norm_nonneg _) (norm_nonneg _)),Real.rpow_two,div_pow]
  refine (Real.rpow_le_rpow (div_nonneg (sq_nonneg _) (sq_nonneg _))
    (div_le_div_of_nonneg_left (sq_nonneg _) hv hs) hp.le).trans ?_
  rw [revisedCore_blocks_sq (k,i.2),Finset.sum_div]
  exact (real_finset_sum_rpow_le _ _ (fun a _ ↦ div_nonneg (hb a) hv.le) hp hp').trans
    (Finset.sum_le_sum fun a _ ↦ ordinary_ratio_log_bound v a i.1 hp)

theorem ae_revisedCore_ordinary_power (hW : 0 < W) (w : ℂ) (i : Site W n) (k : Fin n)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    ∀ᵐ X ∂openMatrixLaw W n,
      revisedCoreWindowQuot i k (shiftedBandMatrix X w) ^ (2*p) ≤
      ∑ a ∈ revisedCoreBlocks k, Real.exp (-p * openColumnLogRatio i a w X) := by
  filter_upwards [ae_openShiftedPrincipalMinor_ne_zero hW w i,
    ae_open_shiftedBandMatrix_det_ne_zero hW w] with X hm hd
  have hpin : pinnedRowCandidate (shiftedBandMatrix X w) 0 i = pinnedRowCandidate X w i := by
    simp only [pinnedRowCandidate,shiftedBandMatrix,zero_smul,sub_zero]
  rw [revisedCoreWindowQuot,revisedCore_source_pinned _ _ _ hd hm,hpin]
  exact revisedCore_ordinary_pinned_power _ i k (blockMass_pinnedRowCandidate_pos X w i) hp hp'

/-- The same decay rate as (4.4) for the quotient of the actual inverse
windows, with all norm powers between one half and three halves. -/
theorem revisedCore_ordinary_moment {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → n ≤ W^2 →
      ∀ w ∈ bulk δ, ∀ i : Site W n, ∀ k : Fin n, ∀ l : ℕ,
      (∀ a ∈ revisedCoreBlocks k, l ≤ openBlockDistance i.1 a) →
      ∀ p ∈ Icc (1/4:ℝ) (3/4),
      (∫⁻ X, ENNReal.ofReal (revisedCoreWindowQuot i k (shiftedBandMatrix X w) ^ (2*p))
        ∂openMatrixLaw W n) ≤ ENNReal.ofReal (C * Real.exp (-(l:ℝ)/(32*W))) := by
  obtain ⟨C,hC,h⟩ := poisson_equation_4_4 hδ hδ'
  refine ⟨3*C,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with W hW hw n hn hn' w hz i k l hl p hp
  let B := C * Real.exp (-(l:ℝ)/(32*W))
  let F (a : Fin n) (X : BandMatrix W n) := ENNReal.ofReal (Real.exp (-p * openColumnLogRatio i a w X))
  have hB : 0 ≤ B := by unfold B; positivity
  have hF (a : Fin n) : Measurable (F a) :=
    ((measurable_openColumnLogRatio i a w).const_mul (-p)).exp.ennreal_ofReal
  have hbound (a : Fin n) (ha : a ∈ revisedCoreBlocks k) :
      (∫⁻ X, F a X ∂openMatrixLaw W n) ≤ ENNReal.ofReal B := by
    obtain ⟨hI,hE⟩ := (hW n hn hn' w hz i a).1 p hp
    unfold F
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    exact hE.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr (hl a ha))) (by positivity))) hC.le)
  refine le_trans (b:=∫⁻ X, ∑ a ∈ revisedCoreBlocks k, F a X ∂openMatrixLaw W n) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [ae_revisedCore_ordinary_power hw w i k (p:=p) (by linarith [hp.1])
      (by linarith [hp.2])] with X hX
    exact (ENNReal.ofReal_le_ofReal hX).trans_eq
      (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.exp_nonneg _)
  rw [lintegral_finsetSum _ (fun a _ ↦ hF a)]
  refine (Finset.sum_le_sum hbound).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ hB),Finset.sum_const,nsmul_eq_mul,mul_assoc]
  have hcard : ((revisedCoreBlocks k).card:ℝ) ≤ 3 := by exact_mod_cast card_revisedCoreBlocks_le k
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard hB)

end NHBandPoisson
