module

public import NHBandPoisson.CrossoverArcCausalGridBorder
public import NHBandPoisson.CrossoverArcBipartiteMeshReadout
public import NHBandPoisson.CrossoverArcBipartiteBridgeTransfer

/-! The exact bordered determinant of the ideal rank-one mesh with an
interval source converges to the bridge response. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Matrix
open scoped Topology

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "J[" n "]" => ((Fin (n+1) ×ₗ Fin 2)⊕Fin 2)

def crossoverArcBridgeMeshBorder (r s : ℂ) (d : ℝ) (m : ℤ) (f : P×P) (n : ℕ) :
    Matrix J[n] J[n] ℂ :=
  let q (t : ℝ) := Complex.exp (crossoverArcBridgePhaseOnLine m f t)
  let p (t : ℝ) := crossoverArcIntervalMark d t*Complex.exp (-crossoverArcBridgePhaseOnLine m f t)
  crossoverArcEulerCausalBorder r s ((1/(n+1):ℝ):ℂ)
    (p ∘ crossoverArcMeshTime n) (q ∘ crossoverArcMeshTime n) (n+1)

theorem tendsto_det_crossoverArcBridgeMeshBorder (r s : ℂ) (hrs : r*s≠0)
    (d : ℝ) (m : ℤ) (f : P×P) :
    Tendsto (fun n ↦ (crossoverArcBridgeMeshBorder r s d m f n).det) atTop
      (𝓝 (crossoverArcBridgeResponse r s d m f)) := by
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
  obtain ⟨B,hB,hQb,hPb⟩ := exists_crossoverArcBridgeFields_bound m (crossoverArcIntervalMark d) f
    (fun x _ ↦ norm_crossoverArcIntervalMark_le_one d x)
  obtain ⟨R,hR⟩ := exists_norm_bound_crossoverArcBipartiteCoefficient r s p q (B:=B) hPb hQb
  change Tendsto (fun n : ℕ ↦ (crossoverArcEulerCausalBorder r s ((1/(n+1):ℝ):ℂ)
    (p ∘ crossoverArcMeshTime n) (q ∘ crossoverArcMeshTime n) (n+1)).det) atTop
    (𝓝 (crossoverArcBipartiteResponse r s p q))
  simp_rw [det_crossoverArcEulerCausalBorder]
  exact tendsto_crossoverArcBipartiteEulerReadout_det r s hrs p q hP (hQ.intervalIntegrable 0)
    hPm hQ.measurable (countable_singleton d) hPc (fun _ _ ↦ hQ.continuousAt) hB hPb hQb hR

end NHBandPoisson
