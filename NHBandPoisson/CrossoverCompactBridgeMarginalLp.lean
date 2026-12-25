module

public import NHBandPoisson.CrossoverCompactBridgeExit

/-! A stepwise (L^p) bound for the free heat law transfers to every
increment of the actual compact bridge at positive total time. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

theorem exists_eventually_memLp_crossoverCompactBridge_eval_le
    {E : Type*} [NormedAddCommGroup E] (k : ℕ)
    {T : ℝ} (hT : 0<T) (l : ℕ→ℕ) (t : ℕ→ℝ) (ht : ∀ n,0<t n)
    (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T))
    (hl : Tendsto l atTop atTop) (p : ℝ≥0∞) :
    ∃ C : ℝ≥0∞,C≠∞ ∧ ∀ᶠ n in atTop,∀ f : G[k]→E,
      let η := H[k].withDensity (ginibreSpectralHeatKernel k (t n))
      let ν := ginibreSpectralHeatBridge k (t n) (l n)
      MemLp f p η → ∀ i : Fin (l n+1),
        MemLp (fun x ↦ f (x i)) p ν ∧
        eLpNorm (fun x ↦ f (x i)) p ν≤C*eLpNorm f p η := by
  obtain ⟨D,hD,hBound⟩ := exists_crossoverCompactBridge_step_bound k
    (show 0<T/2 by positivity) (show T/2≤2*T by linarith)
  let C := (ENNReal.ofReal D)^((1/p).toReal)
  refine ⟨C,by simp [C],?_⟩
  filter_upwards [ht₀.eventually_le_const (show 0<T/2/2 by positivity),
    (hTime.eventually (lt_mem_nhds (show T/2<T by linarith))).mono fun _ h ↦ h.le,
    hTime.eventually_le_const (show T<2*T by linarith),
    hl.eventually_ge_atTop 1] with n hSmall hLower hUpper hSites
  intro f η ν hf i
  have hm : Measurable (Function.eval i : (Fin (l n+1)→G[k])→G[k]) := measurable_pi_apply i
  have hDom : ν.map (Function.eval i)≤ENNReal.ofReal D • η :=
    hBound _ (ht n) hSmall _ hSites hLower hUpper i
  have hMap : MemLp f p (ν.map (Function.eval i)) :=
    hf.of_measure_le_smul ENNReal.ofReal_ne_top hDom
  have hMP : MeasurePreserving (Function.eval i) ν (ν.map (Function.eval i)) :=
    ⟨hm,rfl⟩
  refine ⟨hMap.comp_measurePreserving hMP,?_⟩
  change eLpNorm (f ∘ Function.eval i) p ν≤C*eLpNorm f p η
  rw [eLpNorm_comp_measurePreserving hMap.aestronglyMeasurable hMP]
  exact eLpNorm_le_of_measure_le_smul hDom

end NHBandPoisson
