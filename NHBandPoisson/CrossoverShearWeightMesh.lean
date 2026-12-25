module

public import NHBandPoisson.CrossoverFreeGaussianRingPathLimit
public import NHBandPoisson.GaussianWeightedPrefixPath

/-! A fixed mesh of weights acts continuously on the interpolated
driver. On the lattice this readout is the exact weighted prefix path. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology BigOperators

namespace NHBandPoisson

variable {J 𝕜 E : Type*} [Fintype J] [NormedField 𝕜]
variable [NormedAddCommGroup E] [NormedSpace 𝕜 E]

def crossoverWeightedMeshPath (a b : J→unitInterval) (w : J→𝕜)
    (f : C(unitInterval,E)) : C(unitInterval,E) :=
  ∑ j,w j • (f.comp ⟨fun t ↦ min t (b j),continuous_id.min continuous_const⟩-
    f.comp ⟨fun t ↦ min t (a j),continuous_id.min continuous_const⟩)

theorem crossoverWeightedMeshPath_apply (a b : J→unitInterval) (w : J→𝕜)
    (f : C(unitInterval,E)) (t : unitInterval) :
    crossoverWeightedMeshPath a b w f t=∑ j,w j • (f (min t (b j))-f (min t (a j))) := by
  simp only [crossoverWeightedMeshPath,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
    ContinuousMap.sub_apply,ContinuousMap.comp_apply,ContinuousMap.coe_mk]

theorem continuous_crossoverWeightedMeshPath :
    Continuous (fun p : ((J→unitInterval)×(J→unitInterval)×(J→𝕜))×C(unitInterval,E) ↦
      crossoverWeightedMeshPath p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let T := (((J→unitInterval)×(J→unitInterval)×(J→𝕜))×C(unitInterval,E))×unitInterval
  change Continuous (fun p : T ↦ crossoverWeightedMeshPath p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2)
  simp_rw [crossoverWeightedMeshPath_apply]
  apply continuous_finsetSum
  intro j _
  have ha : Continuous (fun p : T ↦ p.1.1.1 j) := by fun_prop
  have hb : Continuous (fun p : T ↦ p.1.1.2.1 j) := by fun_prop
  have hw : Continuous (fun p : T ↦ p.1.1.2.2 j) := by fun_prop
  have hf : Continuous (fun p : T ↦ p.1.2) := by fun_prop
  have hA : Continuous (fun p : T ↦ p.1.2 (min p.2 (p.1.1.1 j))) :=
    continuous_eval.comp (hf.prodMk (continuous_snd.min ha))
  have hB : Continuous (fun p : T ↦ p.1.2 (min p.2 (p.1.1.2.1 j))) :=
    continuous_eval.comp (hf.prodMk (continuous_snd.min hb))
  exact continuous_smul.comp (hw.prodMk (hB.sub hA))

theorem tendsto_crossoverWeightedMeshPathLaw
    [CompleteSpace E] [SecondCountableTopology E]
    {α : Type*} {L : Filter α}
    (p : α→(J→unitInterval)×(J→unitInterval)×(J→𝕜))
    (P : α→ProbabilityMeasure C(unitInterval,E))
    {p₀ : (J→unitInterval)×(J→unitInterval)×(J→𝕜)}
    {P₀ : ProbabilityMeasure C(unitInterval,E)}
    (hp : Tendsto p L (𝓝 p₀)) (hP : Tendsto P L (𝓝 P₀)) :
    Tendsto (fun n ↦ (P n).map (crossoverWeightedMeshPath (p n).1 (p n).2.1 (p n).2.2)) L
      (𝓝 (P₀.map (crossoverWeightedMeshPath p₀.1 p₀.2.1 p₀.2.2))) :=
  (continuous_probabilityMeasure_map_of_joint_continuous
    continuous_crossoverWeightedMeshPath).continuousAt.tendsto.comp (hp.prodMk_nhds hP)

def crossoverGridEndpoint (l : ℕ) (j : Fin (l+2)) : unitInterval :=
  ⟨(j.val:ℝ)/(l+1:ℝ),by
    refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
    exact_mod_cast (show j.val ≤ l+1 by omega)⟩

theorem quadraticRingPrefixWeight_at_grid_endpoint (l : ℕ) (j : Fin (l+2))
    (i : Fin (l+1)) :
    quadraticRingPrefixWeight (l+1) (crossoverGridEndpoint l j : ℝ) i=
      if i.val < j.val then 1 else 0 := by
  have hL : 0<(l+1:ℝ) := by positivity
  change min 1 (max 0 (((l+1:ℕ):ℝ)*((j.val:ℝ)/(l+1:ℝ))-i.val))=_
  rw [Nat.cast_add,Nat.cast_one,mul_div_cancel₀ _ hL.ne']
  split_ifs with hi
  · have h : 1 ≤ (j.val:ℝ)-i.val := by
      have := (show (i.val:ℝ)+1 ≤ (j.val:ℝ) by exact_mod_cast hi)
      linarith
    rw [max_eq_right (zero_le_one.trans h),min_eq_left h]
  · have h : (j.val:ℝ) ≤ (i.val:ℝ) := by exact_mod_cast (le_of_not_gt hi)
    rw [max_eq_left (sub_nonpos.mpr h),min_eq_right zero_le_one]

private theorem quadraticRingPrefixWeight_min_grid_endpoint (l : ℕ) (j : Fin (l+2))
    (i : Fin (l+1)) (t : unitInterval) :
    quadraticRingPrefixWeight (l+1) (min t (crossoverGridEndpoint l j) : unitInterval) i=
      if i.val < j.val then quadraticRingPrefixWeight (l+1) (t:ℝ) i else 0 := by
  change quadraticRingPrefixWeight (l+1) (min (t:ℝ) (crossoverGridEndpoint l j:ℝ)) i=_
  rw [(monotone_quadraticRingPrefixWeight (l+1) i).map_min,quadraticRingPrefixWeight_at_grid_endpoint]
  split_ifs with hi
  · exact min_eq_left (quadraticRingPrefixWeight_le_one _ _ _)
  · exact min_eq_right (quadraticRingPrefixWeight_nonneg _ _ _)

set_option maxHeartbeats 3200000 in
theorem gaussianWeightedPrefixPath_eq_crossoverWeightedMeshPath (l : ℕ)
    (a b : J→Fin (l+2)) (h : ∀ j,(a j).val ≤ (b j).val) (w : J→ℝ)
    (x : EuclideanSpace ℝ (Fin (l+1))) :
    gaussianWeightedPrefixPath
      (fun i ↦ ∑ j,if (a j).val ≤ i.val ∧ i.val < (b j).val then w j else 0) x=
    crossoverWeightedMeshPath (crossoverGridEndpoint l ∘ a) (crossoverGridEndpoint l ∘ b) w
      (quadraticOpenInterpolatedPath l 1 x) := by
  ext t
  rw [gaussianWeightedPrefixPath_apply,crossoverWeightedMeshPath_apply]
  simp only [smul_eq_mul,quadraticOpenInterpolatedPath_apply,one_mul,Function.comp_apply]
  simp_rw [quadraticRingPrefixWeight_min_grid_endpoint,← Finset.sum_sub_distrib,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  by_cases hA : i.val < (a j).val
  · have hB : i.val < (b j).val := hA.trans_le (h j)
    simp [hA,hB,not_le_of_gt hA]
  · by_cases hB : i.val < (b j).val
    · simp [hA,hB,le_of_not_gt hA]
      ring
    · simp [hA,hB]

end NHBandPoisson
