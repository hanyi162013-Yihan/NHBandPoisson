module

public import NHBandPoisson.RevisedCoreRefillTail

/-! Integrate the conditional ratio lower bound on the event where
the evaluation operator is large. The same event occurs in every
term on the right, as needed when restoring the deterministic shifts. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {W n : ℕ} {w : ℂ} {s : ℝ}
local notation "R" => Site W 2
local notation "ν" => (revisedCoreEndLaw W)
local notation "μ" => (openMatrixLaw W n)

def revisedCoreLargeEnd (W : ℕ) (hn : 2 ≤ n) (k : Fin n) (w : ℂ) (b : Fin 2) (s : ℝ) :=
  {X : BandMatrix W n | s ≤ revisedCoreHS W (revisedCoreEndMap hn k w b X)}

theorem measurable_revisedCoreLargeEnd (W : ℕ) (hn : 2 ≤ n) (k : Fin n)
    (w : ℂ) (b : Fin 2) (s : ℝ) :
    MeasurableSet (revisedCoreLargeEnd W hn k w b s) :=
  measurableSet_le measurable_const ((measurable_matrixSquareMass.comp
    (measurable_revisedCoreEndMap W hn k w b)).sqrt.div_const _)

theorem revisedCoreLargeEnd_uses (W : ℕ) (hn : 2 ≤ n) (k : Fin n)
    (w : ℂ) (b : Fin 2) (s : ℝ) :
    RevisedCoreUsesRows {j | ¬ revisedCoreEnd j} (revisedCoreLargeEnd W hn k w b s) := by
  intro X Y h
  change (s ≤ revisedCoreHS W (revisedCoreEndMap hn k w b X)) =
    (s ≤ revisedCoreHS W (revisedCoreEndMap hn k w b Y))
  rw [revisedCoreEndMap_uses hn k w b X Y h]

theorem revisedCore_end_probability (hW : 0 < W) (hn : 2 ≤ n)
    (k : Fin n) (w : ℂ) (b : Fin 2) (hs : 0 < s) :
    let S := revisedCoreLargeEnd W hn k w b s
    ENNReal.ofReal ((W:ℝ)/1024) * μ S ≤ ∑ i : R, μ (S ∩ revisedCoreCompletion w ⁻¹'
      revisedCoreEndEvent (revisedCoreEnds W hn i) k (revisedCoreRatioLevel s)) := by
  intro S
  let A (i : R) := S ∩ revisedCoreCompletion w ⁻¹'
    revisedCoreEndEvent (revisedCoreEnds W hn i) k (revisedCoreRatioLevel s)
  have hS := measurable_revisedCoreLargeEnd W hn k w b s
  have hA (i : R) : MeasurableSet (A i) := hS.inter
    (measurable_revisedCoreCompletion W n w (measurable_revisedCoreEndEvent _ _ _))
  have h₀ : MeasurePreserving assembleOpen (openSampleLaw W n) μ :=
    ⟨(continuous_assembleOpen W n).measurable,rfl⟩
  have h₁ := revisedCoreRefill_preserving W hn
  let F (i : R) (x : OpenDirectedEntry W n → ℂ) := ν (revisedCoreRefill hn x ⁻¹' A i)
  have hm (i : R) : Measurable (F i) :=
    measurable_measure_prodMk_left (h₁.measurable (hA i))
  have he (i : R) : μ (A i) = ∫⁻ x, F i x ∂openSampleLaw W n := by
    rw [← h₁.measure_preimage (hA i).nullMeasurableSet,
      Measure.prod_apply (h₁.measurable (hA i))]
    rfl
  change _ ≤ ∑ i, μ (A i)
  simp_rw [he]
  rw [← lintegral_finsetSum _ (fun i _ ↦ hm i),← h₀.measure_preimage hS.nullMeasurableSet,
    ← lintegral_indicator_const (h₀.measurable hS)]
  apply lintegral_mono_ae
  filter_upwards [h₀.quasiMeasurePreserving.ae (ae_revisedCoreDirichlet_det hW w),
    ae_revisedCoreRefill_det hW hn w] with x hx hZ
  by_cases hu : x ∈ assembleOpen ⁻¹' S
  · rw [indicator_of_mem hu]
    refine (revisedCoreRefill_tail hW hn k w b x hx hZ hs hu).trans ?_
    refine Finset.sum_le_sum fun i _ ↦ measure_mono ?_
    intro Z hz
    have hd : S (revisedCoreRefill hn x Z) = S (assembleOpen x) :=
      revisedCoreLargeEnd_uses W hn k w b s _ _
        (fun j hj l ↦ revisedCoreRefill_interior hn x Z j hj l)
    exact ⟨Eq.mpr hd hu,hz⟩
  · rw [indicator_of_notMem hu]
    exact zero_le

end NHBandPoisson
