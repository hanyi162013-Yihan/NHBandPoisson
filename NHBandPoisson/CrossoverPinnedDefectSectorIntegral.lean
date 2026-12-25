module

public import NHBandPoisson.CrossoverPinnedDefectDisintegration
public import NHBandPoisson.CrossoverScalarDefectLikelihoodMass

/-! Absolute integration of one prescribed defect sector once the
pointwise determinant and radial bound is available. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

def crossoverDefectCoordinateDensity {n : ℕ} (D : Finset (Fin n))
    (a B ε : ℝ) (x : D → ℝ × ℝ) : ℝ≥0∞ :=
  let S : Set (D → ℝ × ℝ) := {z | ∀ j, ε ≤ |(z j).1| ∨ ε ≤ |(z j).2|}
  let w (t : ℝ) := ENNReal.ofReal (Real.exp (-3*a*crossoverDefectPenalty t+B*|t|))
  S.indicator (fun z ↦ ∏ j, w (z j).1*w (z j).2) x

private theorem measurableSet_crossoverDefectCoordinateDomain {n : ℕ}
    (D : Finset (Fin n)) (ε : ℝ) :
    MeasurableSet {z : D → ℝ × ℝ | ∀ j, ε ≤ |(z j).1| ∨ ε ≤ |(z j).2|} := by
  let S : Set (ℝ × ℝ) := {x | ε ≤ |x.1| ∨ ε ≤ |x.2|}
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const (continuous_abs.measurable.comp measurable_fst)).union
      (measurableSet_le measurable_const (continuous_abs.measurable.comp measurable_snd))
  have heq : {z : D → ℝ × ℝ | ∀ j, ε ≤ |(z j).1| ∨ ε ≤ |(z j).2|} =
      ⋂ j : D, (fun z : D → ℝ × ℝ ↦ z j) ⁻¹' S := by
    ext z
    simp [S]
  rw [heq]
  exact MeasurableSet.iInter fun j ↦ hS.preimage (measurable_pi_apply j)

theorem measurable_crossoverDefectCoordinateDensity {n : ℕ}
    (D : Finset (Fin n)) (a B ε : ℝ) :
    Measurable (crossoverDefectCoordinateDensity D a B ε) := by
  let w (t : ℝ) := ENNReal.ofReal (Real.exp (-3*a*crossoverDefectPenalty t+B*|t|))
  have hw : Measurable w := by unfold w crossoverDefectPenalty; fun_prop
  exact (Finset.measurable_fun_prod _ fun j _ ↦
    (hw.comp (measurable_fst.comp (measurable_pi_apply j))).mul
      (hw.comp (measurable_snd.comp (measurable_pi_apply j)))).indicator
    (measurableSet_crossoverDefectCoordinateDomain D ε)

theorem lintegral_crossoverDefectCoordinateDensity {n : ℕ}
    (D : Finset (Fin n)) (a B ε : ℝ) :
    (∫⁻ x, crossoverDefectCoordinateDensity D a B ε x) =
      crossoverDefectCoordinateIntegral D a B ε := by
  unfold crossoverDefectCoordinateDensity crossoverDefectCoordinateIntegral
  rw [lintegral_indicator (measurableSet_crossoverDefectCoordinateDomain D ε)]

/-- The coordinates omitted by the two pinned constraints. The
positive array has sum zero and the angular array has sum s. -/
def crossoverPinnedLastPair {n : ℕ} (s : ℝ) (z : Fin n → ℝ × ℝ) : ℝ × ℝ :=
  (-(∑ j, (z j).1), s-∑ j, (z j).2)

theorem lintegral_crossoverPinnedDefectSector_le {n : ℕ}
    (D : Finset (Fin (n+1))) (J : (Fin n → ℝ × ℝ) → ℝ≥0∞) (M : ℝ≥0∞)
    {a B ε s : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (hBa : B ≤ a) (hε : 0 ≤ ε)
    (F₀ F₁ : ({j : Fin (n+1) // j ∉ insert (Fin.last n) D} → ℝ) → ℝ≥0∞)
    (hF₀ : Measurable F₀) (hF₁ : Measurable F₁)
    (hSupp : ∀ z, J z ≠ 0 → Fin.last n ∈ D →
      ε ≤ |(crossoverPinnedLastPair s z).1| ∨ ε ≤ |(crossoverPinnedLastPair s z).2|)
    (hJ : ∀ z,
      let p := crossoverPinnedDefectSplit D z
      let x := crossoverPinnedLastPair s z
      let w (t : ℝ) := Real.exp (-3*a*crossoverDefectPenalty t+B*|t|)
      J z ≤ M*ENNReal.ofReal (w x.1*w x.2)*
        crossoverDefectCoordinateDensity (D.erase (Fin.last n)) a B ε p.1*
        (F₀ (fun j ↦ (p.2 j).1)*F₁ (fun j ↦ (p.2 j).2))) :
    (∫⁻ z, J z) ≤ M*(∫⁻ x, F₀ x)*(∫⁻ x, F₁ x)*
      crossoverDroppedDefectCoordinateMass D (Fin.last n) a B ε := by
  let U := ENNReal.ofReal (crossoverDroppedDefectWeight a B ε (Fin.last n ∈ D))
  let F := crossoverDefectCoordinateDensity (D.erase (Fin.last n)) a B ε
  have hF : Measurable F := measurable_crossoverDefectCoordinateDensity _ _ _ _
  have hBound (z : Fin n → ℝ × ℝ) :
      let p := crossoverPinnedDefectSplit D z
      J z ≤ M*U*F p.1*(F₀ (fun j ↦ (p.2 j).1)*F₁ (fun j ↦ (p.2 j).2)) := by
    intro p
    by_cases hz : J z = 0
    · rw [hz]
      exact zero_le
    · refine (hJ z).trans ?_
      exact mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl
        (ENNReal.ofReal_le_ofReal (crossoverDefectPairWeight_le_dropped ha hB hBa hε _ (hSupp z hz))))
          le_rfl) le_rfl
  refine (lintegral_crossoverPinnedDefectSplit_le D J (M*U) F F₀ F₁ hF hF₀ hF₁ hBound).trans_eq ?_
  unfold F crossoverDroppedDefectCoordinateMass
  rw [lintegral_crossoverDefectCoordinateDensity]
  unfold U
  ac_rfl

end NHBandPoisson
