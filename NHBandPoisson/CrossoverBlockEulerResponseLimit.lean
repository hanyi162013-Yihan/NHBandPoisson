module

public import NHBandPoisson.CrossoverBlockCausalGridBorder
public import NHBandPoisson.CrossoverArcEulerConsistency
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The finite causal determinant converges to the determinant of
the weighted path response. The proof treats the transfer and its
accumulated output as a single triangular Euler system. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory Set
open scoped BigOperators Matrix.Norms.L2Operator Topology

namespace NHBandPoisson

variable {r : ℕ}
local notation "F" => Fin r
local notation "M" => Matrix F F ℂ
local notation "N" => Matrix (F⊕F) (F⊕F) ℂ

private theorem crossover_intervalIntegral_matrix_entry {I : Type*} [Fintype I] [DecidableEq I]
    (A : ℝ→Matrix I I ℂ) {t : ℝ} (hA : IntervalIntegrable A volume 0 t) (i j : I) :
    (∫ s in (0:ℝ)..t,A s) i j=∫ s in (0:ℝ)..t,A s i j := by
  let L : Matrix I I ℂ →L[ℂ] ℂ :=
    ({ toFun := fun B ↦ B i j, map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } : Matrix I I ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap
  exact (L.intervalIntegral_comp_comm hA).symm

theorem crossoverBlockEuler_augmented (C E : ℕ→M) (j : ℕ) :
    crossoverBlockEuler (fun i ↦ Matrix.fromBlocks (C i) 0 (E i) (0:M)) j=
      Matrix.fromBlocks (crossoverBlockEuler C j) 0
        (∑ i ∈ Finset.range j,E i*crossoverBlockEuler C i) (1:M) := by
  induction j with
  | zero => simp [crossoverBlockEuler,Matrix.fromBlocks_one]
  | succ j hj =>
    rw [crossoverBlockEuler,hj,← Matrix.fromBlocks_one,Matrix.fromBlocks_add,Matrix.fromBlocks_multiply,
      crossoverBlockEuler,Finset.sum_range_succ]
    simp only [add_zero,zero_add,Matrix.mul_zero,Matrix.zero_mul,Matrix.one_mul,add_comm]

theorem tendsto_crossoverBlockEulerAugmented [NeZero r] (C E Φ : ℝ→M)
    (hC : Continuous C) (hE : Continuous E) (hΦc : Continuous Φ)
    (hΦ : ∀ t∈Icc (0:ℝ) 1,Φ t=1+(∫ s in (0:ℝ)..t,C s*Φ s)) :
    Tendsto (fun n : ℕ ↦ crossoverBlockEuler
      (fun i ↦ (1/(n+1):ℝ) • Matrix.fromBlocks (C (crossoverArcMeshTime n i)) 0
        (E (crossoverArcMeshTime n i)) (0:M)) (n+1))
      atTop (𝓝 (Matrix.fromBlocks (Φ 1) 0 (∫ s in (0:ℝ)..1,E s*Φ s) (1:M))) := by
  let A (t : ℝ) : N := Matrix.fromBlocks (C t) 0 (E t) 0
  let F₀ (t : ℝ) : M := ∫ s in (0:ℝ)..t,E s*Φ s
  let Ψ (t : ℝ) : N := Matrix.fromBlocks (Φ t) 0 (F₀ t) 1
  let Y (n : ℕ) (j : ℕ) : N :=
    crossoverBlockEuler (fun i ↦ (1/(n+1):ℝ) • A (crossoverArcMeshTime n i)) j
  have hA : Continuous A := hC.matrix_fromBlocks continuous_const hE continuous_const
  have hEΦ : Continuous (fun s ↦ E s*Φ s) := hE.mul hΦc
  have hF₀ : Continuous F₀ := intervalIntegral.continuous_primitive hEΦ.intervalIntegrable 0
  have hΨ : Continuous Ψ := hΦc.matrix_fromBlocks continuous_const hF₀ continuous_const
  have hG : Continuous (fun s ↦ A s*Ψ s) := hA.mul hΨ
  obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨D,hD⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).exists_bound_of_continuousOn hG.continuousOn
  have hB₀ : 0≤B := (norm_nonneg _).trans (hB _ ⟨le_rfl,zero_le_one⟩)
  have hSol (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : Ψ t=1+∫ s in (0:ℝ)..t,A s*Ψ s := by
    have hMat (s : ℝ) : A s*Ψ s=Matrix.fromBlocks (C s*Φ s) 0 (E s*Φ s) (0:M) := by
      simp only [A,Ψ,Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero]
    ext (i|i) (j|j) <;>
      rw [Matrix.add_apply,crossover_intervalIntegral_matrix_entry _ (hG.intervalIntegrable 0 t)] <;>
      simp only [Ψ,F₀,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,Matrix.one_apply,Sum.inl.injEq,Sum.inr.injEq,
        Sum.inl_ne_inr,Sum.inr_ne_inl,ite_false,hMat,intervalIntegral.integral_zero,add_zero,zero_add]
    · have h := congrArg (fun V : M ↦ V i j) (hΦ t ht)
      change Φ t i j=((1:M)+(∫ s in (0:ℝ)..t,C s*Φ s)) i j at h
      rw [Matrix.add_apply,Matrix.one_apply] at h
      exact h.trans (congrArg (_ + ·) (crossover_intervalIntegral_matrix_entry
        (fun s : ℝ ↦ C s*Φ s) ((hC.mul hΦc).intervalIntegrable 0 t) i j))
    · exact crossover_intervalIntegral_matrix_entry _ (hEΦ.intervalIntegrable 0 t) i j
  have hY : Tendsto (fun n ↦ Y n (n+1)) atTop (𝓝 (Ψ 1)) :=
    tendsto_crossoverArcEuler_mesh_of_integral A Ψ Y hB₀ hB
      (fun t _ ↦ hG.intervalIntegrable 0 t) hG.measurable hD
      (.of_forall fun _ ↦ hG.continuousAt) hSol (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  exact hY

theorem tendsto_det_crossoverBlockEulerBorder [NeZero r] (C E Φ : ℝ→M)
    (hC : Continuous C) (hE : Continuous E) (hΦc : Continuous Φ)
    (hΦ : ∀ t∈Icc (0:ℝ) 1,Φ t=1+(∫ s in (0:ℝ)..t,C s*Φ s)) :
    Tendsto (fun n : ℕ ↦ (crossoverBlockEulerBorder
      (fun j ↦ (1/(n+1):ℝ) • C (crossoverArcMeshTime n j))
      (fun j ↦ (1/(n+1):ℝ) • E (crossoverArcMeshTime n j)) (n+1)).det)
      atTop (𝓝 (∫ s in (0:ℝ)..1,E s*Φ s).det) := by
  let A (t : ℝ) : N := Matrix.fromBlocks (C t) 0 (E t) 0
  let F₀ (t : ℝ) : M := ∫ s in (0:ℝ)..t,E s*Φ s
  let Y (n : ℕ) (j : ℕ) : N :=
    crossoverBlockEuler (fun i ↦ (1/(n+1):ℝ) • A (crossoverArcMeshTime n i)) j
  have hY := tendsto_crossoverBlockEulerAugmented C E Φ hC hE hΦc hΦ
  let bottom : N→M := Matrix.toBlocks₂₁
  have hBottom : Continuous bottom := by
    apply continuous_matrix
    intro i j
    change Continuous (fun A : N ↦ A (Sum.inr i) (Sum.inl j))
    exact (continuous_apply (Sum.inl j)).comp (continuous_apply (Sum.inr i))
  have hLim := ((hBottom.matrix_det).continuousAt.tendsto.comp hY)
  have hEq (n : ℕ) :
      bottom (Y n (n+1)) = ∑ j ∈ Finset.range (n+1),
        ((1/(n+1):ℝ) • E (crossoverArcMeshTime n j))*
          crossoverBlockEuler (fun i ↦ (1/(n+1):ℝ) • C (crossoverArcMeshTime n i)) j := by
    have hStep (j : ℕ) : (1/(n+1):ℝ) • A (crossoverArcMeshTime n j)=
        Matrix.fromBlocks ((1/(n+1):ℝ) • C (crossoverArcMeshTime n j)) 0
          ((1/(n+1):ℝ) • E (crossoverArcMeshTime n j)) 0 := by
      ext (i|i) (k|k) <;> simp [A]
    unfold Y
    simp_rw [hStep]
    rw [crossoverBlockEuler_augmented]
    rfl
  simp_rw [det_crossoverBlockEulerBorder]
  change Tendsto (fun n ↦ (bottom (Y n (n+1))).det) atTop (𝓝 (F₀ 1).det) at hLim
  simpa only [hEq,F₀] using hLim

end NHBandPoisson
