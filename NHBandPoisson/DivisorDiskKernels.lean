module

public import NHBandPoisson.CompanionPoleIntegral
public import Mathlib.Topology.DiscreteSubset

/-! The two locally integrable kernels in the factorization of a
meromorphic function in a disk. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem ae_restrict_of_eventually_codiscreteWithin_compact {K S : Set ℂ}
    (hK : IsCompact K) (hS : S⊆K) (hS' : MeasurableSet S) {p : ℂ → Prop}
    (h : ∀ᶠ z in codiscreteWithin K, p z) :
    ∀ᵐ z ∂(volume : Measure ℂ).restrict S, p z := by
  let E := K \ {z | p z}
  have hE : E.Finite := hK.finite_sdiff_of_mem_codiscreteWithin h
  have hN : ∀ᵐ z : ℂ ∂volume, z∉E := by
    rw [ae_iff]
    push Not
    exact hE.measure_zero volume
  filter_upwards [ae_restrict_of_ae hN,ae_restrict_mem hS'] with z hz hZ
  by_contra hp
  exact hz ⟨hS hZ,hp⟩

theorem lintegral_normalizedLog_dist_le {c u : ℂ} {R : ℝ} (hR : 0<R)
    (hu : u∈closedBall c R) :
    (∫⁻ z in ball c R, ENNReal.ofReal |Real.log (‖z-u‖/(2*R))|)≤
      ENNReal.ofReal (8*Real.pi*R^2) := by
  have hEq (z : ℂ) (hz : z∈ball c R) :
      |Real.log (‖z-u‖/(2*R))| = Real.log ((2*R)*‖z-u‖⁻¹) := by
    by_cases h : z=u
    · subst z
      simp
    · have hn : 0<‖z-u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
      have hNorm : ‖z-u‖≤2*R := by
        rw [← dist_eq_norm]
        exact (dist_triangle z c u).trans
          (by linarith [mem_ball.mp hz,mem_closedBall.mp hu,dist_comm c u])
      have hL : Real.log (‖z-u‖/(2*R))≤0 :=
        Real.log_nonpos (by positivity) (div_le_one_of_le₀ hNorm (by positivity))
      have he : Real.log ((2*R)*‖z-u‖⁻¹)=Real.log (2*R)+Real.log (‖z-u‖⁻¹) :=
        Real.log_mul (by positivity) (inv_ne_zero hn.ne')
      rw [abs_of_nonpos hL,Real.log_div hn.ne' (by positivity),he,Real.log_inv]
      ring
  calc
    _ = ∫⁻ z in ball c R, ENNReal.ofReal (Real.log ((2*R)*‖z-u‖⁻¹)) :=
      setLIntegral_congr_fun measurableSet_ball (fun z hz ↦ congrArg ENNReal.ofReal (hEq z hz))
    _ ≤ ∫⁻ z : ℂ, ENNReal.ofReal (Real.log ((2*R)*‖z-u‖⁻¹)) :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ ≤ _ := (lintegral_log_pole_le u (show 0<2*R by positivity)).trans_eq
      (congrArg ENNReal.ofReal (by ring))

theorem lintegral_inv_dist_le_of_mem_closedBall {c u : ℂ} {R r : ℝ} (hR : 0<R)
    (hr : r≤R) (hu : u∈closedBall c R) :
    (∫⁻ z in ball c r, ENNReal.ofReal (‖z-u‖⁻¹)) ≤ ENNReal.ofReal (4*Real.pi*R) := by
  have hS : ball c r⊆ball u (2*R) := by
    intro z hz
    refine mem_ball.mpr ((dist_triangle z c u).trans_lt ?_)
    linarith [mem_ball.mp hz,mem_closedBall.mp hu,dist_comm c u]
  exact (lintegral_mono' (Measure.restrict_mono hS le_rfl) le_rfl).trans_eq
    ((lintegral_inv_dist_ball u (show 0<2*R by positivity)).trans (congrArg ENNReal.ofReal (by ring)))

end NHBandPoisson
