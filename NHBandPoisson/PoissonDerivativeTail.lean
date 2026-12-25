module

public import NHBandPoisson.PoissonTailEnvelopeMean

/-! Lemma 7.1 in the revised paper. Both parts of (7.3) follow from
the ordinary path ratios (4.4). The second part is uniform on every
disk in the bulk, with no lower bound on its radius. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

theorem poissonOpenDerivativeTail_of_ratios (hR : PoissonOpenRatioDecay)
    (hL : PoissonOpenLocalInverseRatio) : PoissonOpenDerivativeTail := by
  intro δ hδ hδ' η hη
  obtain ⟨A,hA,c,hc,N,hN⟩ := hR δ hδ hδ'
  obtain ⟨F,hF,N',hN'⟩ := hL δ hδ hδ'
  obtain ⟨C,hC,_,_,M,_,hInv,_⟩ := exists_secondInverseMarkBounds hδ hδ'
  obtain ⟨D,hD,_,_,_,_,M',_,hd,_⟩ := exists_poissonDensityAndMultipleHitEstimates hδ hδ'
  let E := (2*(↑(1:ℕ):ℝ)+1)*A + 3*F + A*(2*(1+c⁻¹))
  let K := C + 1/Real.pi + E + E + 2*D
  let B := max 1 (K/η)
  have hE : 0 ≤ E := by unfold E; positivity
  have hB : 1 ≤ B := le_max_left _ _
  have hb := zero_lt_one.trans_le hB
  have hη' : B⁻¹ * K ≤ η := by
    rw [inv_mul_le_iff₀ hb]
    exact (div_le_iff₀ hη).mp (le_max_right _ _)
  refine ⟨probeTailThreshold B,probeTailThreshold_pos hb,max (max M M') (max N N'),?_⟩
  intro W n hw hW hn hn' z r _ hz
  refine probeDerivativeShare_disk hW hn hB hη' ?_
  refine probeTailEnvelope_disk hW (hW.trans hn) hC hD hE (by omega) hInv hz ?_ ?_
  · intro w hw'
    refine hd W n hW (by omega) w ?_
    change ‖w‖^2 ≤ 1 - δ/2
    linarith [show ‖w‖^2 ≤ 1 - δ from hz hw']
  · intro i w hw'
    exact probeTailCost_mean_le hW i w hA hc hF
      (hN W n (by omega) hW hn hn' w (hz hw') i)
      (hN' W n (by omega) hW hn hn' w (hz hw') i)

theorem poisson_lemma7_1_of_ratios (hR : PoissonOpenRatioDecay)
    (hL : PoissonOpenLocalInverseRatio) :
    PoissonOpenDerivativeMean ∧ PoissonOpenDerivativeTail :=
  ⟨poissonOpenDerivativeMean_of_ratio_decay hR,poissonOpenDerivativeTail_of_ratios hR hL⟩

end NHBandPoisson

