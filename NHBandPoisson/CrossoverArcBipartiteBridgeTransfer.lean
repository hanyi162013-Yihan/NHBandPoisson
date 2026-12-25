module

public import NHBandPoisson.CrossoverArcBridgeCutRegularity

/-! The canonical response for the two actual bridge fields has the
pathwise alternating expansion for a sharp interval source. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

def crossoverArcBridgeResponse (r s : ℂ) (d : ℝ) (m : ℤ) (f : P×P) : ℂ :=
  let q (t : ℝ) := Complex.exp (crossoverArcBridgePhaseOnLine m f t)
  let p (t : ℝ) := crossoverArcIntervalMark d t*Complex.exp (-crossoverArcBridgePhaseOnLine m f t)
  crossoverArcBipartiteResponse r s p q

theorem crossoverArcBridgeResponse_eq_alternatingSeries (r s : ℂ) (hrs : r*s≠0)
    (d : ℝ) (m : ℤ) (f : P×P) :
    crossoverArcBridgeResponse r s d m f =
      ∑' n : ℕ,(r*s)^n*
        (crossoverArcBridgeAlternatingWord (n+1) m false (crossoverArcIntervalMark d) f+
          crossoverArcBridgeAlternatingWord (n+1) m true (crossoverArcIntervalMark d) f) := by
  let q (t : ℝ) := Complex.exp (crossoverArcBridgePhaseOnLine m f t)
  let qInv (t : ℝ) := Complex.exp (-crossoverArcBridgePhaseOnLine m f t)
  let p (t : ℝ) := crossoverArcIntervalMark d t*qInv t
  let S : Set ℝ := {d}
  have hQ : Continuous q := Complex.continuous_exp.comp (continuous_crossoverArcBridgePhaseOnLine m f)
  have hInv : Continuous qInv :=
    Complex.continuous_exp.comp (continuous_crossoverArcBridgePhaseOnLine m f).neg
  have hP (t : ℝ) : IntervalIntegrable p volume 0 t :=
    intervalIntegrable_crossoverArcIntervalMark_mul d qInv hInv t
  have hPm : Measurable p := (measurable_crossoverArcIntervalMark d).mul hInv.measurable
  have hPc (t : ℝ) (ht : t∈Ioo (0:ℝ) 1 \ S) : ContinuousAt p t :=
    (continuousAt_crossoverArcIntervalMark_of_pos ht.1.1 (by simpa only [S,mem_singleton_iff] using ht.2)
      ).mul hInv.continuousAt
  obtain ⟨B,_,hQb,hPb⟩ := exists_crossoverArcBridgeFields_bound m (crossoverArcIntervalMark d) f
    (fun x _ ↦ norm_crossoverArcIntervalMark_le_one d x)
  obtain ⟨R,hR⟩ := exists_norm_bound_crossoverArcBipartiteCoefficient r s p q (B:=B) hPb hQb
  exact crossoverArcBipartiteResponse_eq_alternatingSeries r s hrs p q hP
    (hQ.intervalIntegrable 0) hPm hQ.measurable (countable_singleton d) hPc
    (fun _ _ ↦ hQ.continuousAt) hR

end NHBandPoisson
