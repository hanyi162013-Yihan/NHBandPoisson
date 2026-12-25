module

public import NHBandPoisson.RevisedCoreAbsorb
public import NHBandPoisson.RevisedCoreEntryMomentRatio
public import NHBandPoisson.PoissonDirectionOpenMax

/-! Retain the three-quarter moment of the mass ratio in the endpoint
test. The tail in the operator norm threshold then has an integrable
power, 3/2, uniformly in the bandwidth. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


local notation "μ" => (openMatrixLaw W n)

theorem revisedCore_endpoint_test_moment (hW : 0<W) (w : ℂ) (i : Site W n) (k : Fin n)
    {s d : ℝ} (hs : 0<s) (hd : 0<d) {C : ℝ} (hC : 0≤C)
    (h : ∀ a ∈ revisedCoreBlocks k, (∫⁻ X, ENNReal.ofReal
      ((probeMassRatio i a (pinnedRowCandidate X w i))^(3/2:ℝ)) ∂μ) ≤ ENNReal.ofReal C) :
    μ {X | shiftedBandMatrix X w ∈ revisedCoreEndEvent i k
      (d*(d*revisedCoreRatioLevel s))} ≤
        ENNReal.ofReal (3*C / ((d/3145728)^(3/2:ℝ) * s^(3/2:ℝ))) := by
  let R (a : Fin n) (X : BandMatrix W n) := probeMassRatio i a (pinnedRowCandidate X w i)
  let H (a : Fin n) (X : BandMatrix W n) := ENNReal.ofReal ((R a X)^(3/2:ℝ))
  let F (X : BandMatrix W n) := ∑ a ∈ revisedCoreBlocks k, H a X
  have hm (a : Fin n) : Measurable (H a) :=
    ((((continuous_blockMass a).measurable.div (continuous_blockMass i.1).measurable).sqrt.pow_const
      (3/2:ℝ)).ennreal_ofReal).comp (measurable_pinnedRowCandidate_fixedParameter w i)
  have hF : Measurable F := Finset.measurable_fun_sum _ (fun a _ ↦ hm a)
  have hcard : ((revisedCoreBlocks k).card:ℝ) ≤ 3 := by exact_mod_cast card_revisedCoreBlocks_le k
  have hE : (∫⁻ X, F X ∂μ) ≤ ENNReal.ofReal (3*C) := by
    unfold F
    rw [lintegral_finsetSum _ (fun a _ ↦ hm a)]
    refine (Finset.sum_le_sum h).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ hC),Finset.sum_const,nsmul_eq_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard hC)
  let t := d*(d*revisedCoreRatioLevel s)
  have ht : 0<t := by unfold t revisedCoreRatioLevel; positivity
  refine le_trans (measure_mono_ae ?_) (revisedCore_markov μ F hF.aemeasurable (by positivity) hE)
  filter_upwards [ae_revisedCore_ordinary_test hW w i k ht] with X hX hx
  have hu : 3*(d/3145728*s) ≤ ∑ a ∈ revisedCoreBlocks k, R a X := by
    refine le_trans ?_ (hX hx)
    rw [show t=(d*(s/1048576))^2 by unfold t revisedCoreRatioLevel; ring,
      Real.sqrt_sq (by positivity)]
    exact le_of_eq (by ring)
  obtain ⟨a,ha,hR⟩ : ∃ a ∈ revisedCoreBlocks k, d/3145728*s ≤ R a X := by
    have hn : (revisedCoreBlocks k).Nonempty := ⟨k,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,Or.inl rfl⟩⟩
    by_contra! hbad
    have ht' := Finset.sum_lt_sum_of_nonempty hn hbad
    rw [Finset.sum_const,nsmul_eq_mul] at ht'
    exact (not_lt_of_ge hu) (ht'.trans_le (mul_le_mul_of_nonneg_right hcard (by positivity)))
  refine le_trans ?_ (Finset.single_le_sum (f:=fun j ↦ H j X) (fun _ _ ↦ zero_le) ha)
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.mul_rpow (by positivity) hs.le]
  exact Real.rpow_le_rpow (by positivity) hR (by norm_num)


end NHBandPoisson

