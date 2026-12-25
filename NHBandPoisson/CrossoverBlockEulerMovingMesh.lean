module

public import NHBandPoisson.CrossoverBlockEulerResponseLimit
public import NHBandPoisson.CrossoverArcEulerPerturbation
public import NHBandPoisson.CrossoverPathODEExistence

/-! The weighted matrix Euler determinant is stable under uniform
changes of both continuous fields, including changes with the mesh. -/

@[expose] public noncomputable section

open Matrix Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology

namespace NHBandPoisson

variable {r : ℕ}
local notation "F" => Fin r
local notation "M" => Matrix F F ℂ
local notation "N" => Matrix (F⊕F) (F⊕F) ℂ
local notation "PC" => C(unitInterval,M)
local notation "PN" => C(unitInterval,N)
local notation "proj" => Set.projIcc (0:ℝ) 1 zero_le_one

def crossoverBlockEulerAugmentedPath (C E : PC) : PN :=
  ⟨fun t ↦ Matrix.fromBlocks (C t) 0 (E t) (0:M),
    C.continuous.matrix_fromBlocks continuous_const E.continuous continuous_const⟩

def crossoverBlockEulerSample (n : ℕ) (A : PN) (j : ℕ) : N :=
  (1/(n+1):ℝ) • A (proj (crossoverArcMeshTime n j))

def crossoverBlockEulerSampledDeterminant (n : ℕ) (C E : PC) : ℂ :=
  (crossoverBlockEulerBorder
    (fun j ↦ (1/(n+1):ℝ) • C (proj (crossoverArcMeshTime n j)))
    (fun j ↦ (1/(n+1):ℝ) • E (proj (crossoverArcMeshTime n j))) (n+1)).det

theorem crossoverBlockEulerSampledDeterminant_eq_augmented (n : ℕ) (C E : PC) :
    crossoverBlockEulerSampledDeterminant n C E=
      (crossoverBlockEuler (crossoverBlockEulerSample n (crossoverBlockEulerAugmentedPath C E))
        (n+1)).toBlocks₂₁.det := by
  have hStep (j : ℕ) :
      crossoverBlockEulerSample n (crossoverBlockEulerAugmentedPath C E) j=
        Matrix.fromBlocks ((1/(n+1):ℝ) • C (proj (crossoverArcMeshTime n j))) 0
          ((1/(n+1):ℝ) • E (proj (crossoverArcMeshTime n j))) 0 := by
    simp only [crossoverBlockEulerSample,crossoverBlockEulerAugmentedPath,ContinuousMap.coe_mk,
      Matrix.fromBlocks_smul,smul_zero]
  rw [funext hStep]
  rw [crossoverBlockEuler_augmented,Matrix.toBlocks_fromBlocks₂₁,crossoverBlockEulerSampledDeterminant,
    det_crossoverBlockEulerBorder]

theorem continuous_crossoverBlockEulerAugmentedPath :
    Continuous (fun p : PC×PC ↦ crossoverBlockEulerAugmentedPath p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_fst.fst.eval continuous_snd).matrix_fromBlocks
    continuous_const (continuous_fst.snd.eval continuous_snd) continuous_const

theorem continuous_crossoverBlockEulerSampledDeterminant (n : ℕ) :
    Continuous (fun p : PC×PC ↦ crossoverBlockEulerSampledDeterminant n p.1 p.2) := by
  simp only [crossoverBlockEulerSampledDeterminant,det_crossoverBlockEulerBorder]
  have hEuler (j : ℕ) : Continuous (fun p : PC×PC ↦ crossoverBlockEuler
      (fun i ↦ (1/(n+1):ℝ) • p.1 (proj (crossoverArcMeshTime n i))) j) := by
    induction j with
    | zero => exact continuous_const
    | succ j hj =>
      simp only [crossoverBlockEuler]
      exact (continuous_const.add (((continuous_eval_const (proj (crossoverArcMeshTime n j))).comp continuous_fst).const_smul (1/(n+1):ℝ))).mul hj
  apply Continuous.matrix_det
  apply continuous_finsetSum
  intro j _
  exact (((continuous_eval_const (proj (crossoverArcMeshTime n j))).comp continuous_snd).const_smul (1/(n+1):ℝ)).mul (hEuler j)

theorem tendsto_crossoverBlockEulerSampledDeterminant_varyingPath [NeZero r]
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop) (x : ℕ→PC×PC) (p : PC×PC)
    (hx : Tendsto x atTop (𝓝 p)) (Φ : ℝ→M)
    (hΦc : Continuous Φ)
    (hΦ : ∀ t∈unitInterval,Φ t=1+(∫ s in (0:ℝ)..t,p.1 (proj s)*Φ s)) :
    Tendsto (fun n ↦ crossoverBlockEulerSampledDeterminant (L n) (x n).1 (x n).2) atTop
      (𝓝 (∫ s in (0:ℝ)..1,p.2 (proj s)*Φ s).det) := by
  let A (p : PC×PC) := crossoverBlockEulerAugmentedPath p.1 p.2
  let P n := A (x n)
  let Q := A p
  let U n := crossoverBlockEuler (crossoverBlockEulerSample (L n) (P n))
  let V n := crossoverBlockEuler (crossoverBlockEulerSample (L n) Q)
  let ε n := ‖P n-Q‖
  have hP : Tendsto P atTop (𝓝 Q) := (continuous_crossoverBlockEulerAugmentedPath.tendsto p).comp hx
  obtain ⟨B,hB⟩ := hP.isCompact_insert_range.isBounded.exists_norm_le
  have hB₀ : 0≤B := (norm_nonneg Q).trans (hB _ (mem_insert _ _))
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero] using (hP.sub_const Q).norm
  have hV := (tendsto_crossoverBlockEulerAugmented
    (p.1 ∘ proj) (p.2 ∘ proj) Φ (p.1.continuous.comp continuous_projIcc)
    (p.2.continuous.comp continuous_projIcc) hΦc hΦ).comp hL
  have hU := tendsto_crossoverArcEuler_of_uniform_factor_error_on_meshes L U V
    (fun n ↦ crossoverBlockEulerSample (L n) (P n))
    (fun n ↦ crossoverBlockEulerSample (L n) Q) ε hB₀ hε (fun n ↦ norm_nonneg _)
    (fun _ ↦ rfl) (fun _ ↦ rfl) ?_ ?_ (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) ?_ hV
  rotate_left
  · intro n j _
    rw [crossoverBlockEulerSample,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((P n).norm_coe_le_norm _ |>.trans
      (hB _ (mem_insert_of_mem _ (mem_range_self n)))) (by positivity)
  · intro n j _
    rw [crossoverBlockEulerSample,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((Q.norm_coe_le_norm _).trans (hB _ (mem_insert _ _))) (by positivity)
  · intro n j _
    rw [crossoverBlockEulerSample,crossoverBlockEulerSample,← smul_sub,norm_smul,
      Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((P n-Q).norm_coe_le_norm _) (by positivity)
  · have hRead : Continuous (fun B : N ↦ B.toBlocks₂₁.det) := by
      apply Continuous.matrix_det
      apply continuous_matrix
      intro i j
      change Continuous (fun A : N ↦ A (Sum.inr i) (Sum.inl j))
      exact (continuous_apply (Sum.inl j)).comp (continuous_apply (Sum.inr i))
    have h := (hRead.continuousAt.tendsto.comp hU)
    simp_rw [crossoverBlockEulerSampledDeterminant_eq_augmented]
    simpa only [Function.comp_def,hRead,U,P,A,Matrix.toBlocks_fromBlocks₂₁] using h

end NHBandPoisson
