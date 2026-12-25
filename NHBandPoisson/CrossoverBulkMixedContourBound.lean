module

public import NHBandPoisson.CrossoverBulkSplitDeterminantEnvelope
public import NHBandPoisson.CrossoverBulkPolarSectorNormalization

/-! Apply the radial-sector majorant to the full determinant in each
contour term before taking the sum over the grid evaluations. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped BigOperators ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "U[" k "]" => ComplexUnitary F[k]
local notation "Node[" k "]" => (F[k]×F[k]→Fin ((k+1)*(k+1)+1))

def crossoverBulkMixedContourSector (w : ℝ) (n : ℕ) (z : F[k]→ℂ) (Y : J[l]→U[k])
    (g d : Finset J[l]) (f : (J[l]→M[k])→ℂ) : ℂ :=
  let ξ := ginibreRingRadialShift z Y
  (∏ i∈g,crossoverBulkRegularRadialSitePrefactor w n z Y i) *
    ∑ t : d→Node[k], (∏ i : d,crossoverRadialContourGridWeight w n (ξ i.val) (t i)) *
      ∫ R : J[l]→M[k], f (crossoverBulkMixedRadialReadout g d ξ t R) *
        ∏ i∈Finset.univ \ g,(ginibreRingOrdinaryRedistributedFactor z R Y i)^n
        ∂Measure.pi (crossoverBulkMixedRadialLaw w n g)

theorem enorm_crossoverBulkMixedContourSector_le (w : ℝ) (n : ℕ) (z : F[k]→ℂ) (Y : J[l]→U[k])
    (g d : Finset J[l]) (f : (J[l]→M[k])→ℂ) (M₀ : ℝ≥0∞)
    (hM : ∀ t : d→Node[k],
      (∫⁻ R : J[l]→M[k], (∏ i∈Finset.univ \ g,ENNReal.ofReal (‖ginibreRingOrdinaryRedistributedFactor
          z R Y i‖^n)) * ‖f (crossoverBulkMixedRadialReadout g d (ginibreRingRadialShift z Y) t R)‖ₑ
        ∂Measure.pi (crossoverBulkMixedRadialLaw w n g))≤M₀)
    {ε : ℝ} (hε : 0≤ε)
    (hW : ∀ i∈d,(∑ t : Node[k],‖crossoverRadialContourGridWeight w n
      (ginibreRingRadialShift z Y i) t‖)≤ε) :
    ‖crossoverBulkMixedContourSector w n z Y g d f‖ₑ ≤
      ‖∏ i∈g,crossoverBulkRegularRadialSitePrefactor w n z Y i‖ₑ * (ENNReal.ofReal ε^d.card*M₀) := by
  classical
  unfold crossoverBulkMixedContourSector
  rw [enorm_mul]
  apply mul_le_mul' le_rfl
  refine (enorm_sum_le _ _).trans ?_
  simp only [enorm_mul]
  have hI (t : d→Node[k]) :
      ‖∫ R : J[l]→M[k], f (crossoverBulkMixedRadialReadout g d (ginibreRingRadialShift z Y) t R) *
        ∏ i∈Finset.univ \ g,(ginibreRingOrdinaryRedistributedFactor z R Y i)^n
        ∂Measure.pi (crossoverBulkMixedRadialLaw w n g)‖ₑ≤M₀ := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    refine (lintegral_congr fun R ↦ ?_).le.trans (hM t)
    rw [enorm_mul,mul_comm,enorm_finset_prod_complex]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [← ofReal_norm,norm_pow]
  refine (Finset.sum_le_sum fun t _ ↦ mul_le_mul' le_rfl (hI t)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul' (sum_enorm_crossoverBulkContourCoefficients_le d w n _ hε hW) le_rfl

set_option maxHeartbeats 3600000 in
theorem crossoverBulkMixedContourSector_div (w : ℝ) (n : ℕ) (z : F[k]→ℂ) (Y : J[l]→U[k])
    (g d : Finset J[l]) (f : (J[l]→M[k])→ℂ) (Δ : ℂ) :
    crossoverBulkMixedContourSector w n z Y g d f / Δ =
      crossoverBulkMixedContourSector w n z Y g d (fun R ↦ f R/Δ) := by
  unfold crossoverBulkMixedContourSector
  rw [mul_div_assoc,Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [mul_div_assoc,← integral_div]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun _ ↦ by simp only [div_mul_eq_mul_div]

end NHBandPoisson
