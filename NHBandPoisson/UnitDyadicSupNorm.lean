module

public import NHBandPoisson.UnitDyadicGrid
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! The dyadic supremum of the absolute values of a profile is a
measurable readout whenever each grid evaluation is measurable. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

def unitDyadicAbsSup (g : unitInterval → ℝ) : ℝ :=
  (⨆ (m : ℕ) (i : Fin (2^m+1)), ENNReal.ofReal |g (unitDyadicGrid m i)|).toReal

theorem measurable_unitDyadicAbsSup {Ω : Type*} [MeasurableSpace Ω] {G : Ω → unitInterval → ℝ}
    (hG : ∀ (m : ℕ) (i : Fin (2^m+1)), Measurable (fun p ↦ G p (unitDyadicGrid m i))) :
    Measurable (fun p ↦ unitDyadicAbsSup (G p)) := by
  unfold unitDyadicAbsSup
  exact (Measurable.iSup fun m ↦ Measurable.iSup fun i ↦
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hG m i))).ennreal_toReal

private theorem isLUB_unitDyadicAbsSup_of_bound {g : unitInterval → ℝ} {M : ℝ}
    (hM : ∀ (m : ℕ) (i : Fin (2^m+1)), |g (unitDyadicGrid m i)| ≤ M) :
    IsLUB {a : ℝ | ∃ (m : ℕ) (i : Fin (2^m+1)), a = |g (unitDyadicGrid m i)|}
      (unitDyadicAbsSup g) := by
  let S := ⨆ (m : ℕ) (i : Fin (2^m+1)), ENNReal.ofReal |g (unitDyadicGrid m i)|
  have hS : S ≤ ENNReal.ofReal M :=
    iSup_le fun m ↦ iSup_le fun i ↦ ENNReal.ofReal_le_ofReal (hM m i)
  have hFin : S ≠ ∞ := (hS.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨?_,?_⟩
  · rintro a ⟨m,i,rfl⟩
    have h : ENNReal.ofReal |g (unitDyadicGrid m i)| ≤ S :=
      (le_iSup (fun i : Fin (2^m+1) ↦ ENNReal.ofReal |g (unitDyadicGrid m i)|) i).trans
        (le_iSup (fun m ↦ ⨆ i : Fin (2^m+1), ENNReal.ofReal |g (unitDyadicGrid m i)|) m)
    exact ENNReal.toReal_ofReal (abs_nonneg _) ▸ ENNReal.toReal_mono hFin h
  · intro a ha
    have hA : 0 ≤ a := (abs_nonneg _).trans (ha ⟨0,0,rfl⟩)
    exact ENNReal.toReal_le_of_le_ofReal hA
      (iSup_le fun m ↦ iSup_le fun i ↦ ENNReal.ofReal_le_ofReal (ha ⟨m,i,rfl⟩))

theorem abs_unitDyadicAbsSup_sub_norm_le {g : unitInterval → ℝ} {f : C(unitInterval, ℝ)}
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ t : unitInterval, |g t-f t| ≤ ε) :
    |unitDyadicAbsSup g-‖f‖| ≤ ε := by
  have hA (t : unitInterval) : |g t| ≤ ‖f‖+ε := by
    have hG := abs_sub_abs_le_abs_sub (g t) (f t)
    have hF : |f t| ≤ ‖f‖ := by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm t
    linarith [h t]
  have hS := isLUB_unitDyadicAbsSup_of_bound (fun m i ↦ hA (unitDyadicGrid m i))
  have hUpper : unitDyadicAbsSup g ≤ ‖f‖+ε := hS.2 (by rintro a ⟨m,i,rfl⟩; exact hA _)
  have hLower : ‖f‖ ≤ unitDyadicAbsSup g+ε := by
    apply (f.norm_le (add_nonneg ENNReal.toReal_nonneg hε)).mpr
    intro t
    have hT := (continuous_norm.continuousAt.tendsto.comp
      (f.continuous.continuousAt.tendsto.comp (tendsto_unitDyadicLower t)))
    apply le_of_tendsto hT
    apply Eventually.of_forall
    intro m
    let u := unitDyadicLower m t
    have ha : |g u| ≤ unitDyadicAbsSup g := hS.1 ⟨m,unitDyadicIndex m t,rfl⟩
    have hB := abs_sub_abs_le_abs_sub (f u) (g u)
    rw [abs_sub_comm] at hB
    change ‖f u‖ ≤ unitDyadicAbsSup g+ε
    rw [Real.norm_eq_abs]
    linarith [h u]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem unitDyadicAbsSup_eq_csSup {g : unitInterval → ℝ}
    (hB : ∃ M : ℝ, ∀ t : unitInterval, |g t| ≤ M)
    (hG : ∀ t : unitInterval,
      Tendsto (fun m : ℕ ↦ g (unitDyadicLower m t)) atTop (𝓝 (g t))) :
    unitDyadicAbsSup g = sSup (range fun t ↦ |g t|) := by
  obtain ⟨M,hM⟩ := hB
  have hS := isLUB_unitDyadicAbsSup_of_bound (fun m i ↦ hM (unitDyadicGrid m i))
  symm
  apply IsLUB.csSup_eq _ (range_nonempty _)
  refine ⟨?_,?_⟩
  · rintro a ⟨t,rfl⟩
    apply le_of_tendsto (continuous_abs.continuousAt.tendsto.comp (hG t))
    exact Eventually.of_forall fun m ↦ hS.1 ⟨m,unitDyadicIndex m t,rfl⟩
  · intro a ha
    exact hS.2 (by rintro b ⟨m,i,rfl⟩; exact ha (mem_range_self _))

end NHBandPoisson
