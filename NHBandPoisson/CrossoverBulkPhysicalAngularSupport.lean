module

public import NHBandPoisson.CrossoverBulkPhysicalSignedHeight
public import NHBandPoisson.GinibrePhysicalAngularCutoff
public import NHBandPoisson.GinibreTranslatedSchurSupportBounds

/-! The hard heat chart maps into the angular support where the finite
Schur formula and its microscopic source factor are regular. -/

@[expose] public noncomputable section

open Matrix Set
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

theorem exists_crossoverBulkPhysicalAngularChart_subset_regular {k : ℕ} {θ : ℝ} (hθ : 0<θ) :
    ∃ R₀>0,∀ (l : ℕ) (q R b : ℝ),R≤R₀ →
      ∀ Y : Fin (l+1)→ComplexUnitary (Fin (k+1)),
        ginibreCyclicHeightIncrements Y∈crossoverBulkPhysicalAngularChart k l q R b →
        Y∉ginibreAngularFieldFailure θ := by
  obtain ⟨R₀,hR₀,hE⟩ := exists_ginibreProductExponential_cyclicTransfer_stepEnergy_lt
    (k+1) (Nat.succ_pos k) hθ
  refine ⟨R₀,hR₀,?_⟩
  intro l q R b hR Y hY hOut
  obtain ⟨v,⟨hv,_⟩,he⟩ := hY
  obtain ⟨i,hi⟩ := hOut
  have h := hE hR v hv i
  rw [he] at h
  exact (not_lt_of_ge hi) h

theorem exists_crossoverBulkPhysicalAngularChart_radialUnits {k : ℕ} {qMax : ℝ} (hqMax : qMax<1) :
    ∃ R₀>0,∀ (l : ℕ),3≤l+1 → ∀ (q R b : ℝ),0≤q → q≤qMax → R≤R₀ →
      ∀ Y : Fin (l+1)→ComplexUnitary (Fin (k+1)),
        ginibreCyclicHeightIncrements Y∈crossoverBulkPhysicalAngularChart k l q R b →
        ∀ i,IsUnit (ginibreRingRadialAngularFactor Y i).det := by
  obtain ⟨δ,hδ,c,hc,hLog⟩ := exists_ginibreRingAngularChart_log_le (k:=k+1) hqMax
  obtain ⟨R₀,hR₀,hE⟩ := exists_crossoverBulkPhysicalAngularChart_subset_regular (k:=k) (sq_pos_of_pos hδ)
  refine ⟨R₀,hR₀,?_⟩
  intro l hl q R b hq hq' hR Y hY i
  have h := ginibreAngularFieldFailure_compl_subset_ringAngularChart hδ.le le_rfl (hE l q R b hR Y hY)
  exact (hLog l hl Y h q hq hq' i).1

end NHBandPoisson
