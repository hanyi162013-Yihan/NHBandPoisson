module

public import NHBandPoisson.RingIncrementPathCell
public import NHBandPoisson.PinnedRingGibbsLogWidthLimit
public import NHBandPoisson.PoissonSwitchBridgeExtremePairLaw

/-! The scaled log-mass range of the ring converges to the range of
the limiting continuous Brownian bridge. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

def unitIntervalPathRange (f : C(unitInterval, ℝ)) : ℝ :=
  (unitIntervalExtremePair f).1+(unitIntervalExtremePair f).2

theorem continuous_unitIntervalPathRange : Continuous unitIntervalPathRange :=
  continuous_unitIntervalExtremePair.fst.add continuous_unitIntervalExtremePair.snd

/-- The maximum log-ratio between two block masses on the ring. -/
def ringLogMassRange {ℓ : ℕ} (y : RingIncrements ℓ) : ℝ :=
  sSup (range fun p : Fin ℓ × Fin ℓ ↦ ringLogMassDiff y p.1 p.2)

private theorem unitIntervalSupremum_ringIncrementPathReadout {ℓ : ℕ} (hℓ : 0 < ℓ)
    (c : ℝ) (y : RingIncrements ℓ) (e : ℝ) :
    sSup (range fun t : unitInterval ↦ e*ringIncrementPathReadout ℓ c y t) =
      sSup (range fun j : Fin ℓ ↦ e*ringIncrementPathReadout ℓ c y (quadraticRingSiteTime j)) := by
  let f := ringIncrementPathReadout ℓ c y
  let g (j : Fin ℓ) := e*f (quadraticRingSiteTime j)
  let _ : Nonempty (Fin ℓ) := ⟨⟨0,hℓ⟩⟩
  have hF : BddAbove (range fun t : unitInterval ↦ e*f t) :=
    (isCompact_range (continuous_const.mul f.continuous)).bddAbove
  have hG : BddAbove (range g) := (finite_range g).bddAbove
  apply le_antisymm
  · apply csSup_le (range_nonempty _)
    rintro _ ⟨t,rfl⟩
    obtain ⟨j,k,θ,hθ,hθ',hEq⟩ := exists_ringIncrementPathReadout_cell hℓ c y t
    change f t = (1-θ)*f (quadraticRingSiteTime j)+θ*f (quadraticRingSiteTime k) at hEq
    have hJ := mul_le_mul_of_nonneg_left (le_csSup hG (mem_range_self j)) (sub_nonneg.mpr hθ')
    have hK := mul_le_mul_of_nonneg_left (le_csSup hG (mem_range_self k)) hθ
    change e*f t ≤ sSup (range g)
    rw [hEq]
    unfold g at hJ hK
    nlinarith only [hJ,hK]
  · apply csSup_le (range_nonempty _)
    rintro _ ⟨j,rfl⟩
    exact le_csSup hF (mem_range_self (quadraticRingSiteTime j))

theorem unitIntervalPathRange_ringIncrementPathReadout {ℓ : ℕ} (hℓ : 0 < ℓ)
    {c : ℝ} (hc : 0 ≤ c) (y : RingIncrements ℓ) :
    unitIntervalPathRange (ringIncrementPathReadout ℓ c y) = c*ringLogMassRange y := by
  let f := ringIncrementPathReadout ℓ c y
  let F (j : Fin ℓ) := f (quadraticRingSiteTime j)
  let G (p : Fin ℓ × Fin ℓ) := ringLogMassDiff y p.1 p.2
  let _ : Nonempty (Fin ℓ) := ⟨⟨0,hℓ⟩⟩
  have hUp : unitIntervalSupremum f = sSup (range F) := by
    simpa only [unitIntervalSupremum,one_mul,F,f] using
      unitIntervalSupremum_ringIncrementPathReadout hℓ c y 1
  have hDown : unitIntervalSupremum (-f) = sSup (range fun j ↦ -F j) := by
    change sSup (range fun t : unitInterval ↦ (-f) t) = _
    simpa only [ContinuousMap.neg_apply,neg_one_mul,F,f] using
      unitIntervalSupremum_ringIncrementPathReadout hℓ c y (-1)
  have hG (p : Fin ℓ × Fin ℓ) : c*G p = F p.1-F p.2 := by
    simp only [G,F,f,ringLogMassDiff,ringIncrementPathReadout_at_site,mul_sub]
  change unitIntervalSupremum f+unitIntervalSupremum (-f) = c*sSup (range G)
  rw [hUp,hDown,mul_csSup_range_of_nonneg hc (finite_range G).bddAbove]
  obtain ⟨j,hJ⟩ := (range_nonempty F).csSup_mem (finite_range F)
  obtain ⟨k,hK⟩ := (range_nonempty fun j ↦ -F j).csSup_mem (finite_range fun j ↦ -F j)
  have hPair : sSup (range F)+sSup (range fun j ↦ -F j) = c*G (j,k) := by
    rw [← hJ,← hK,hG]
    ring
  apply le_antisymm
  · rw [hPair]
    exact le_csSup (finite_range _).bddAbove (mem_range_self (j,k))
  · apply csSup_le (range_nonempty _)
    rintro _ ⟨p,rfl⟩
    change c*G p ≤ _
    rw [hG,sub_eq_add_neg]
    exact add_le_add (le_csSup (finite_range F).bddAbove (mem_range_self p.1))
      (le_csSup (finite_range fun j ↦ -F j).bddAbove (mem_range_self p.2))

theorem tendsto_ringLogMassRangeLaw_of_path {ι : Type*} {l : Filter ι}
    {ℓ : ι → ℕ} (hℓ : ∀ n, 0 < ℓ n) {c : ι → ℝ} (hc : ∀ n, 0 ≤ c n)
    {P : ∀ n, ProbabilityMeasure (RingIncrements (ℓ n))}
    {G : ProbabilityMeasure C(unitInterval, ℝ)}
    (hPath : Tendsto (fun n ↦ (P n).map (ringIncrementPathReadout (ℓ n) (c n))) l (𝓝 G)) :
    Tendsto (fun n ↦ (P n).map (fun y ↦ c n*ringLogMassRange y)) l (𝓝 (G.map unitIntervalPathRange)) := by
  let T (n : ι) := ringIncrementPathReadout (ℓ n) (c n)
  refine ((ProbabilityMeasure.continuous_map continuous_unitIntervalPathRange).continuousAt.tendsto.comp
    hPath).congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  change (((P n : Measure (RingIncrements (ℓ n))).map (T n)).map unitIntervalPathRange) =
    (P n : Measure (RingIncrements (ℓ n))).map (fun y ↦ c n*ringLogMassRange y)
  rw [Measure.map_map continuous_unitIntervalPathRange.measurable
    (continuous_ringIncrementPathReadout _ _).measurable]
  congr 1
  funext y
  exact unitIntervalPathRange_ringIncrementPathReadout (hℓ n) (hc n) y

theorem tendsto_positiveRingReferenceLogMassRangeLaw_of_logWidth
    (z : ℂ) (hBulk : ‖z‖ ^ 2 < 1)
    (k W : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (a : ∀ n, Fin (W n)) (hW : ∀ n, 31 ≤ W n)
    (hScale : Tendsto
      (fun n ↦ ((k n+1:ℕ):ℝ)*(Real.sqrt (Real.log (W n:ℝ)))^3/Real.sqrt (W n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (positiveRingReferenceProbabilityLaw (k n) (a n) z hBulk (hW n)).map
      (fun y ↦ Real.sqrt ((W n:ℝ)/((k n+1:ℕ):ℝ))*ringLogMassRange y))
      atTop (𝓝 ((quadraticRingBrownianBridgePathLaw (‖z‖ ^ 2) (sq_nonneg ‖z‖) hBulk).map
        unitIntervalPathRange)) :=
  tendsto_ringLogMassRangeLaw_of_path (fun _ ↦ Nat.zero_lt_succ _) (fun _ ↦ Real.sqrt_nonneg _)
    (tendsto_positiveRingReferenceInterpolatedPathLaw_of_logWidth z hBulk k W hk hK a hW hScale)

end NHBandPoisson
