module

public import PeriodicBands.TestedColumnSampling

/-! # Independent original labels with a different tested interval in every row -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

def splitRowwiseTestedColumns {Ω : Type*} {r w m : ℕ} (c : Fin r → Fin m ↪o Fin w)
    (x : Fin r → Fin w → Ω) : (Fin r → Fin (w - m) → Ω) × (Fin r → Fin m → Ω) :=
  (fun i j => x i (untestedColumnEmbedding (c i) j), fun i j => x i (c i j))

def assembleRowwiseTestedColumns {Ω : Type*} {r w m : ℕ} (c : Fin r → Fin m ↪o Fin w)
    (outside : Fin r → Fin (w - m) → Ω) (fresh : Fin r → Fin m → Ω) : Fin r → Fin w → Ω :=
  fun i j => Sum.elim (outside i) (fresh i) ((testedColumnPartition (c i)).symm j)

theorem splitRowwiseTestedColumns_measurePreserving {Ω : Type*} [MeasurableSpace Ω] {r w m : ℕ}
    (μ : Fin r → Fin w → Measure Ω) [∀ i j, IsProbabilityMeasure (μ i j)]
    (c : Fin r → Fin m ↪o Fin w) :
    MeasurePreserving (splitRowwiseTestedColumns c) (Measure.pi (fun i => Measure.pi (μ i)))
      ((Measure.pi (fun i => Measure.pi (fun j => μ i (untestedColumnEmbedding (c i) j)))).prod
        (Measure.pi (fun i => Measure.pi (fun j => μ i (c i j))))) := by
  let μO := fun i : Fin r => Measure.pi (fun j => μ i (untestedColumnEmbedding (c i) j))
  let μF := fun i : Fin r => Measure.pi (fun j => μ i (c i j))
  have hPi := measurePreserving_pi (fun i => Measure.pi (μ i)) (fun i => (μO i).prod (μF i))
    (fun i => splitTestedColumnRow_measurePreserving (μ i) (c i))
  exact (measurePreserving_arrowProdEquivProdArrow (Fin (w - m) → Ω) (Fin m → Ω) (Fin r) μO μF).comp hPi

theorem assembleRowwiseTestedColumns_selected {Ω : Type*} {r w m : ℕ}
    (c : Fin r → Fin m ↪o Fin w) (outside : Fin r → Fin (w - m) → Ω) (fresh : Fin r → Fin m → Ω)
    (i : Fin r) (j : Fin m) : assembleRowwiseTestedColumns c outside fresh i (c i j) = fresh i j := by
  unfold assembleRowwiseTestedColumns
  rw [← testedColumnPartition_inr (c i) j, Equiv.symm_apply_apply]
  rfl

theorem assembleRowwiseTestedColumns_untested {Ω : Type*} {r w m : ℕ}
    (c : Fin r → Fin m ↪o Fin w) (outside : Fin r → Fin (w - m) → Ω) (fresh : Fin r → Fin m → Ω)
    (i : Fin r) (j : Fin (w - m)) :
    assembleRowwiseTestedColumns c outside fresh i (untestedColumnEmbedding (c i) j) = outside i j := by
  unfold assembleRowwiseTestedColumns
  rw [← testedColumnPartition_inl (c i) j, Equiv.symm_apply_apply]
  rfl

theorem assembleRowwiseTestedColumns_split {Ω : Type*} {r w m : ℕ}
    (c : Fin r → Fin m ↪o Fin w) (x : Fin r → Fin w → Ω) :
    assembleRowwiseTestedColumns c (splitRowwiseTestedColumns c x).1 (splitRowwiseTestedColumns c x).2 = x := by
  funext i j
  let e := testedColumnPartition (c i)
  have h := e.apply_symm_apply j
  rcases hj : e.symm j with k | k
  · have hJ : untestedColumnEmbedding (c i) k = j := by
      rw [hj] at h
      change testedColumnPartition (c i) (Sum.inl k) = j at h
      rwa [testedColumnPartition_inl] at h
    rw [← hJ, assembleRowwiseTestedColumns_untested]
    rfl
  · have hJ : c i k = j := by
      rw [hj] at h
      change testedColumnPartition (c i) (Sum.inr k) = j at h
      rwa [testedColumnPartition_inr] at h
    rw [← hJ, assembleRowwiseTestedColumns_selected]
    rfl

theorem assembleRowwiseTestedColumns_measurable {Ω : Type*} [MeasurableSpace Ω] {r w m : ℕ}
    (c : Fin r → Fin m ↪o Fin w) :
    Measurable (fun p : (Fin r → Fin (w - m) → Ω) × (Fin r → Fin m → Ω) =>
      assembleRowwiseTestedColumns c p.1 p.2) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  unfold assembleRowwiseTestedColumns
  cases h : (testedColumnPartition (c i)).symm j with
  | inl k => exact (measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_fst)
  | inr k => exact (measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_snd)

theorem assembleRowwiseTestedColumns_outside_agreement {Ω : Type*} {r w m : ℕ}
    (c : Fin r → Fin m ↪o Fin w) (outside : Fin r → Fin (w - m) → Ω)
    (fresh fresh' : Fin r → Fin m → Ω) (i : Fin r) (j : Fin w)
    (hj : j ∉ testedColumnSupport (c i)) :
    assembleRowwiseTestedColumns c outside fresh i j = assembleRowwiseTestedColumns c outside fresh' i j := by
  have h := (testedColumnPartition (c i)).apply_symm_apply j
  cases hk : (testedColumnPartition (c i)).symm j with
  | inl k => simp only [assembleRowwiseTestedColumns, hk, Sum.elim_inl]
  | inr k =>
    rw [hk, testedColumnPartition_inr] at h
    apply False.elim
    apply hj
    rw [← h]
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩

end PeriodicBands
