module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.MetricSpace.Contracting

/-! A locally contracting recursion along cyclic angular increments. -/

@[expose] public noncomputable section

open Function
open scoped BigOperators NNReal

namespace NHBandPoisson

theorem existsUnique_ginibreCyclicRecursion {J E : Type*} [Fintype J]
    [NormedAddCommGroup E] [CompleteSpace E]
    (prev : J → J) (step : E → E → E) (ζ : J → E) {r s : ℝ} {η : ℝ≥0}
    (S : Set E) (hS : IsClosed S) (h0 : 0 ∈ S)
    (hr : 0 ≤ r) (hη : η < 1) (hζ : ∀ j, ζ j ∈ S ∧ ‖ζ j‖ ≤ s)
    (hSstep : ∀ x z, x ∈ S → z ∈ S → ‖x‖ ≤ r → ‖z‖ ≤ s → step x z ∈ S)
    (hMaps : ∀ x z, ‖x‖ ≤ r → ‖z‖ ≤ s → ‖step x z‖ ≤ r)
    (hLip : ∀ x y z, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖z‖ ≤ s →
      ‖step x z-step y z‖ ≤ η*‖x-y‖) :
    ∃! ξ : J → E, ‖ξ‖ ≤ r ∧ (∀ j, ξ j ∈ S) ∧ ∀ j, ξ j = step (ξ (prev j)) (ζ j) := by
  let ball := Metric.closedBall (0 : J → E) r ∩ {ξ : J → E | ∀ j, ξ j ∈ S}
  let update (ξ : J → E) : J → E := fun j ↦ step (ξ (prev j)) (ζ j)
  have hMem {ξ : J → E} : ξ ∈ ball ↔ ‖ξ‖ ≤ r ∧ ∀ j, ξ j ∈ S := by
    simp [ball, Metric.mem_closedBall, dist_zero_right]
  have hPoint {ξ : J → E} (hξ : ξ ∈ ball) (j : J) : ‖ξ j‖ ≤ r :=
    (norm_le_pi_norm ξ j).trans (hMem.mp hξ).1
  have hPreserves : Set.MapsTo update ball ball := by
    intro ξ hξ
    refine hMem.mpr ⟨(pi_norm_le_iff_of_nonneg hr).mpr (fun j ↦
      hMaps _ _ (hPoint hξ _) (hζ j).2), fun j ↦
      hSstep _ _ ((hMem.mp hξ).2 (prev j)) (hζ j).1 (hPoint hξ _) (hζ j).2⟩
  let T := hPreserves.restrict update ball ball
  have hT : ContractingWith η T := by
    refine ⟨hη, LipschitzWith.of_dist_le_mul fun ξ ψ ↦ ?_⟩
    change dist (update ξ.val) (update ψ.val) ≤ (η:ℝ)*dist ξ.val ψ.val
    simp only [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    change ‖step (ξ.val (prev j)) (ζ j)-step (ψ.val (prev j)) (ζ j)‖ ≤
      (η:ℝ)*‖ξ.val-ψ.val‖
    exact (hLip _ _ _ (hPoint ξ.property _) (hPoint ψ.property _) (hζ j).2).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (ξ.val-ψ.val) (prev j)) η.coe_nonneg)
  have hClosed : IsClosed ball := Metric.isClosed_closedBall.inter <| by
    change IsClosed {ξ : J → E | ∀ j, ξ j ∈ S}
    convert isClosed_iInter (fun j : J ↦ hS.preimage (continuous_apply j)) using 1
    ext ξ
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_preimage]
  let : CompleteSpace ball := hClosed.isComplete.completeSpace_coe
  let : Nonempty ball := ⟨⟨0,hMem.mpr ⟨by simpa using hr,fun _ ↦ h0⟩⟩⟩
  let ξ := hT.fixedPoint T
  have hFixed : IsFixedPt T ξ := hT.fixedPoint_isFixedPt
  refine ⟨ξ.val, ⟨(hMem.mp ξ.property).1, (hMem.mp ξ.property).2, fun j ↦ ?_⟩, fun ψ hψ ↦ ?_⟩
  · exact congrFun (congrArg Subtype.val hFixed.eq).symm j
  · let y : ball := ⟨ψ,hMem.mpr ⟨hψ.1,hψ.2.1⟩⟩
    have hy : IsFixedPt T y := Subtype.ext (funext fun j ↦ (hψ.2.2 j).symm)
    exact congrArg Subtype.val (hT.fixedPoint_unique' hy hFixed)

theorem ginibreCyclicRecursion_iterate_le {J : Type*} (prev : J → J)
    (u v : J → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (hu : ∀ j, u j ≤ η*u (prev j)+v j) (n : ℕ) (j : J) :
    u j ≤ η^n*u (prev^[n] j)+∑ m ∈ Finset.range n, η^m*v (prev^[m] j) := by
  induction n generalizing j with
  | zero => simp
  | succ n hn =>
    calc
      u j ≤ η*u (prev j)+v j := hu j
      _ ≤ η*(η^n*u (prev^[n] (prev j))+
          ∑ m ∈ Finset.range n, η^m*v (prev^[m] (prev j)))+v j :=
        add_le_add_left (mul_le_mul_of_nonneg_left (hn (prev j)) hη) _
      _ = _ := by
        rw [Finset.sum_range_succ',mul_add,Finset.mul_sum,Function.iterate_succ_apply]
        simp only [pow_zero,one_mul,Function.iterate_zero_apply,Function.iterate_succ_apply]
        have hSum : (∑ m ∈ Finset.range n, η * (η^m*v (prev^[m] (prev j)))) =
            ∑ m ∈ Finset.range n, η^(m+1)*v (prev^[m] (prev j)) := by
          apply Finset.sum_congr rfl
          intro m _
          rw [pow_succ',mul_assoc]
        rw [hSum,pow_succ',mul_assoc,add_assoc]

theorem ginibreCyclicRecursion_geometric_le {J : Type*} (prev : J → J)
    (u v : J → ℝ) {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η < 1)
    (hu : ∀ j, u j ≤ η*u (prev j)+v j) {n : ℕ} (hn : n ≠ 0)
    {j : J} (hCycle : prev^[n] j = j) :
    u j ≤ (∑ m ∈ Finset.range n, η^m*v (prev^[m] j))/(1-η^n) := by
  have h := ginibreCyclicRecursion_iterate_le prev u v hη₀ hu n j
  rw [hCycle] at h
  have hDen : 0 < 1-η^n := sub_pos.mpr (pow_lt_one₀ hη₀ hη₁ hn)
  apply (le_div_iff₀ hDen).mpr
  linarith [mul_comm (u j) (η^n)]

end NHBandPoisson
