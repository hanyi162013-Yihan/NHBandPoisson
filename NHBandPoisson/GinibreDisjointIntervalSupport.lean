module

public import NHBandPoisson.GinibreWeightedIntervalSketch

/-! The coefficient vector for a sum over disjoint intervals has
squared Euclidean norm at most the number of sites. -/

@[expose] public noncomputable section

open scoped InnerProductSpace NNReal

namespace NHBandPoisson

variable {I U V T : Type*} [Fintype I] [DecidableEq I] [Fintype U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local notation "H" => EuclideanSpace ℝ U
local notation "E" => EuclideanSpace ℝ (I × U)

def ginibreIntervalNormalizedSketch (B : I → V →L[ℝ] H) (s : Finset I) (v : V) : E :=
  ((ginibreIntervalMaximumWeight B s v:ℝ)⁻¹) • ginibreIntervalSketch B s v

omit [Fintype I] in
@[simp] theorem ginibreIntervalNormalizedSketch_apply
    (B : I → V →L[ℝ] H) (s : Finset I) (v : V) (i : I × U) :
    ginibreIntervalNormalizedSketch B s v i =
      if i.1∈s then (ginibreIntervalMaximumWeight B s v:ℝ)⁻¹ * (B i.1 v) i.2 else 0 := by
  unfold ginibreIntervalNormalizedSketch
  change _ * ginibreIntervalSketch B s v i = _
  by_cases hi : i.1∈s <;> simp [hi]

theorem sum_sq_ginibreIntervalNormalizedSketch_site_le
    (B : I → V →L[ℝ] H) (s : Finset I) (v : V) (i : I) :
    (∑ u : U, (ginibreIntervalNormalizedSketch B s v (i,u))^2)≤1 := by
  let d := (ginibreIntervalMaximumWeight B s v:ℝ)
  have hd : 0≤d := (ginibreIntervalMaximumWeight B s v).coe_nonneg
  by_cases hi : i∈s
  · simp only [ginibreIntervalNormalizedSketch_apply,hi,ite_true,mul_pow,← Finset.mul_sum,
      ← EuclideanSpace.real_norm_sq_eq]
    change d⁻¹^2*‖B i v‖^2≤1
    by_cases h₀ : d=0
    · simp [h₀]
    · have hu : ‖B i v‖≤d := by exact_mod_cast (Finset.le_sup (f:=fun j ↦ ‖B j v‖₊) hi)
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) (sq_nonneg _)).trans_eq ?_
      rw [← mul_pow,inv_mul_cancel₀ h₀,one_pow]
  · simp [ginibreIntervalNormalizedSketch_apply,hi]

theorem sum_sq_ginibreDisjointIntervalSketch_site_le
    (B : I → V →L[ℝ] H) (t : Finset T) (s : T → Finset I) (v : T → V)
    (hd : (t:Set T).PairwiseDisjoint s) (i : I) :
    (∑ u : U, (∑ a∈t, ginibreIntervalNormalizedSketch B (s a) (v a)) (i,u)^2)≤1 := by
  classical
  let A (a : T) := ginibreIntervalNormalizedSketch B (s a) (v a)
  let w := ∑ a∈t, A a
  change (∑ u : U,(w (i,u))^2)≤1
  by_cases hi : ∃ a∈t, i∈s a
  · obtain ⟨a,ha,hai⟩ := hi
    have hCoord (u : U) : w (i,u)=A a (i,u) := by
      change (EuclideanSpace.proj (𝕜:=ℝ) (i,u)) (∑ b∈t, A b)=_
      rw [map_sum]
      apply Finset.sum_eq_single_of_mem a ha
      intro b hb hba
      have hs : i∉s b := fun hbi ↦ Finset.disjoint_left.mp (hd hb ha hba) hbi hai
      change A b (i,u)=0
      simp only [A,ginibreIntervalNormalizedSketch_apply,hs,ite_false]
    simp_rw [hCoord]
    exact sum_sq_ginibreIntervalNormalizedSketch_site_le B (s a) (v a) i
  · have hz (u : U) : w (i,u)=0 := by
      change (EuclideanSpace.proj (𝕜:=ℝ) (i,u)) (∑ b∈t, A b)=0
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro b hb
      have hs : i∉s b := fun hm ↦ hi ⟨b,hb,hm⟩
      change A b (i,u)=0
      simp only [A,ginibreIntervalNormalizedSketch_apply,hs,ite_false]
    simp [hz]

theorem norm_ginibreDisjointIntervalSketch_sum_le
    (B : I → V →L[ℝ] H) (t : Finset T) (s : T → Finset I) (v : T → V)
    (hd : (t:Set T).PairwiseDisjoint s) :
    ‖∑ a∈t, ginibreIntervalNormalizedSketch B (s a) (v a)‖≤Real.sqrt (Fintype.card I:ℝ) := by
  classical
  let A (a : T) := ginibreIntervalNormalizedSketch B (s a) (v a)
  let w := ∑ a∈t, A a
  change ‖w‖≤_
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,Real.sq_sqrt (by positivity),Fintype.sum_prod_type]
  exact (Finset.sum_le_sum fun i _ ↦
    sum_sq_ginibreDisjointIntervalSketch_site_le B t s v hd i).trans_eq (by simp)

def ginibreDisjointIntervalVectors (B : I → V →L[ℝ] H) (J : Set (Finset I)) (j : ℕ) : Set E :=
  {z | ∃ (s : Finset (Finset I)) (v : Finset I → V), s.card≤j ∧ (∀ a∈s, a∈J) ∧
    (s:Set (Finset I)).PairwiseDisjoint id ∧ z=∑ a∈s, ginibreIntervalNormalizedSketch B a (v a)}

omit [Fintype I] in
theorem ginibreDisjointIntervalVectors_nonempty (B : I → V →L[ℝ] H) (J : Set (Finset I)) (j : ℕ) :
    (ginibreDisjointIntervalVectors B J j).Nonempty := by
  refine ⟨0,∅,fun _ ↦ 0,by simp,by simp,?_,by simp⟩
  simp

theorem norm_le_of_mem_ginibreDisjointIntervalVectors
    (B : I → V →L[ℝ] H) (J : Set (Finset I)) (j : ℕ) {z : E} (hz : z∈ginibreDisjointIntervalVectors B J j) :
    ‖z‖≤Real.sqrt (Fintype.card I:ℝ) := by
  obtain ⟨s,v,_,_,hs,rfl⟩ := hz
  exact norm_ginibreDisjointIntervalSketch_sum_le B s id v hs

end NHBandPoisson
