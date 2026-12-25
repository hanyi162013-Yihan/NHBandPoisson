module

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Homotopy.Lifting

/-! The winding integer of a based unit-circle loop is locally constant
in the uniform topology, as are all winding characters. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

local notation "Path" => C(unitInterval,ℂ)

abbrev CrossoverSourceCircleLoop : Type :=
  {p : Path // p 0=1 ∧ p 1=1 ∧ ∀ t,‖p t‖=1}

protected theorem CrossoverSourceCircleLoop.ne_zero (p : CrossoverSourceCircleLoop) (t : unitInterval) :
    p.val t≠0 := norm_ne_zero_iff.mp (by rw [p.property.2.2 t]; exact one_ne_zero)

theorem existsUnique_crossoverSourceCircleLoop_logLift (p : CrossoverSourceCircleLoop) :
    ∃! F : Path,F 0=0 ∧ Complex.exp ∘ F=p.val := by
  have hConv : Convex ℝ unitInterval := convex_Icc _ _
  let : ContractibleSpace unitInterval := hConv.contractibleSpace ⟨0,by norm_num [unitInterval]⟩
  let : LocallyPathConnectedSpace unitInterval := hConv.locallyPathConnectedSpace
  exact Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts p.val
    (a₀:=0) (e₀:=0) (by rw [Complex.exp_zero,p.property.1])
    (fun t ↦ mem_compl_singleton_iff.mpr (p.ne_zero t))

def crossoverSourceCircleLoopLogLift (p : CrossoverSourceCircleLoop) : Path :=
  (existsUnique_crossoverSourceCircleLoop_logLift p).exists.choose

theorem crossoverSourceCircleLoopLogLift_spec (p : CrossoverSourceCircleLoop) :
    (crossoverSourceCircleLoopLogLift p) 0=0 ∧ Complex.exp ∘ crossoverSourceCircleLoopLogLift p=p.val :=
  (existsUnique_crossoverSourceCircleLoop_logLift p).exists.choose_spec

theorem exists_crossoverSourceCircleLoopWinding (p : CrossoverSourceCircleLoop) :
    ∃ m : ℤ,(crossoverSourceCircleLoopLogLift p) 1=(m:ℂ)*(2*Real.pi*Complex.I) := by
  apply Complex.exp_eq_one_iff.mp
  have h := congrFun (crossoverSourceCircleLoopLogLift_spec p).2 (1:unitInterval)
  exact h.trans p.property.2.1

def crossoverSourceCircleLoopWinding (p : CrossoverSourceCircleLoop) : ℤ :=
  (exists_crossoverSourceCircleLoopWinding p).choose

theorem crossoverSourceCircleLoopWinding_spec (p : CrossoverSourceCircleLoop) :
    (crossoverSourceCircleLoopLogLift p) 1=(crossoverSourceCircleLoopWinding p:ℂ)*(2*Real.pi*Complex.I) :=
  (exists_crossoverSourceCircleLoopWinding p).choose_spec

set_option maxHeartbeats 5200000 in
theorem crossoverSourceCircleLoopWinding_eq_of_dist_lt_one
    {p q : CrossoverSourceCircleLoop} (h : dist q.val p.val<1) :
    crossoverSourceCircleLoopWinding q=crossoverSourceCircleLoopWinding p := by
  let R (t : unitInterval) := q.val t/p.val t
  have hR : Continuous R := q.val.continuous.div p.val.continuous p.ne_zero
  have hSlit (t : unitInterval) : R t∈Complex.slitPlane := by
    apply Complex.ball_one_subset_slitPlane
    rw [Metric.mem_ball,dist_eq_norm,show R t-1=(q.val t-p.val t)/p.val t by
      dsimp [R]; field_simp [p.ne_zero t]]
    rw [norm_div,p.property.2.2,div_one]
    change ‖q.val t-p.val t‖<1
    exact ((q.val-p.val).norm_coe_le_norm t).trans_lt (by rwa [dist_eq_norm] at h)
  let L : Path := ⟨Complex.log ∘ R,continuous_iff_continuousAt.mpr fun t ↦
    (continuousAt_clog (hSlit t)).comp hR.continuousAt⟩
  have hL₀ : L 0=0 := by
    change Complex.log (q.val 0/p.val 0)=0
    rw [q.property.1,p.property.1,div_one,Complex.log_one]
  have hL₁ : L 1=0 := by
    change Complex.log (q.val 1/p.val 1)=0
    rw [q.property.2.1,p.property.2.1,div_one,Complex.log_one]
  have hLift : (crossoverSourceCircleLoopLogLift p+L) 0=0 ∧
      Complex.exp ∘ (crossoverSourceCircleLoopLogLift p+L)=q.val := by
    refine ⟨by rw [ContinuousMap.add_apply,(crossoverSourceCircleLoopLogLift_spec p).1,hL₀,add_zero],?_⟩
    funext t
    change Complex.exp ((crossoverSourceCircleLoopLogLift p) t+Complex.log (R t))=q.val t
    rw [Complex.exp_add,Complex.exp_log (Complex.slitPlane_ne_zero (hSlit t))]
    have hp := congrFun (crossoverSourceCircleLoopLogLift_spec p).2 t
    change Complex.exp ((crossoverSourceCircleLoopLogLift p) t)=p.val t at hp
    rw [hp]
    dsimp [R]
    field_simp [p.ne_zero t]
  obtain ⟨F,hF,hUnique⟩ := existsUnique_crossoverSourceCircleLoop_logLift q
  have hSame : crossoverSourceCircleLoopLogLift q=crossoverSourceCircleLoopLogLift p+L :=
    (hUnique _ (crossoverSourceCircleLoopLogLift_spec q)).trans (hUnique _ hLift).symm
  have hWind := congrArg (fun f : Path ↦ f 1) hSame
  rw [ContinuousMap.add_apply,hL₁,add_zero,crossoverSourceCircleLoopWinding_spec,
    crossoverSourceCircleLoopWinding_spec] at hWind
  exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero hWind

theorem continuous_crossoverSourceCircleLoopWinding : Continuous crossoverSourceCircleLoopWinding := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  refine ⟨1,zero_lt_one,fun q hq ↦ ?_⟩
  rw [crossoverSourceCircleLoopWinding_eq_of_dist_lt_one (show dist q.val p.val<1 from hq),dist_self]
  exact hε

end NHBandPoisson
