module

public import PeriodicBands.TestedColumnSampling
public import PeriodicBands.TwoFrameRectangle

/-! # The tested rectangle and all outside labels have their exact independent laws -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

abbrev TestedRectangleOutside (Ω : Type*) (n m r : ℕ) :=
  (Fin n → Fin (m - r) → Ω) × (Fin (n - r) → Fin r → Ω)

def splitTestedRectangle {Ω : Type*} {n m r : ℕ}
    (I : Fin r ↪o Fin n) (J : Fin r ↪o Fin m) (x : Fin n → Fin m → Ω) :
    TestedRectangleOutside Ω n m r × (Fin r → Fin r → Ω) :=
  ((fun i j => x i (untestedColumnEmbedding J j), fun i j => x (untestedColumnEmbedding I i) (J j)),
    fun i j => x (I i) (J j))

def assembleTestedRectangle {Ω : Type*} {n m r : ℕ}
    (I : Fin r ↪o Fin n) (J : Fin r ↪o Fin m) (outside : TestedRectangleOutside Ω n m r)
    (fresh : Fin r → Fin r → Ω) (i : Fin n) (j : Fin m) : Ω :=
  match (testedColumnPartition J).symm j with
  | Sum.inl j₀ => outside.1 i j₀
  | Sum.inr j₁ => match (testedColumnPartition I).symm i with
      | Sum.inl i₀ => outside.2 i₀ j₁
      | Sum.inr i₁ => fresh i₁ j₁

theorem untestedColumnEmbedding_not_tested {w r : ℕ} (I : Fin r ↪o Fin w) (i : Fin (w - r)) :
    untestedColumnEmbedding I i ∉ testedColumnSupport I := by
  intro h
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
  have hEq : testedColumnPartition I (Sum.inl i) = testedColumnPartition I (Sum.inr j) := by
    rw [testedColumnPartition_inl, testedColumnPartition_inr]
    exact hj.symm
  cases (testedColumnPartition I).injective hEq

theorem testedColumnPartition_symm_untested {w r : ℕ} (I : Fin r ↪o Fin w) (i : Fin (w - r)) :
    (testedColumnPartition I).symm (untestedColumnEmbedding I i) = Sum.inl i := by
  rw [← testedColumnPartition_inl, Equiv.symm_apply_apply]

theorem testedColumnPartition_symm_tested {w r : ℕ} (I : Fin r ↪o Fin w) (i : Fin r) :
    (testedColumnPartition I).symm (I i) = Sum.inr i := by
  rw [← testedColumnPartition_inr, Equiv.symm_apply_apply]

theorem assembleTestedRectangle_split {Ω : Type*} {n m r : ℕ}
    (I : Fin r ↪o Fin n) (J : Fin r ↪o Fin m) (x : Fin n → Fin m → Ω) :
    assembleTestedRectangle I J (splitTestedRectangle I J x).1 (splitTestedRectangle I J x).2 = x := by
  funext i j
  obtain ⟨i', rfl⟩ := (testedColumnPartition I).surjective i
  obtain ⟨j', rfl⟩ := (testedColumnPartition J).surjective j
  cases i' <;> cases j' <;>
    simp only [assembleTestedRectangle, Equiv.symm_apply_apply, splitTestedRectangle,
      testedColumnPartition_inl, testedColumnPartition_inr,
      testedColumnPartition_symm_untested, testedColumnPartition_symm_tested]

theorem offTestedRectangle_assembled {Ω : Type*} [Zero Ω] {n m r : ℕ}
    (I : Fin r ↪o Fin n) (J : Fin r ↪o Fin m) (outside : TestedRectangleOutside Ω n m r)
    (fresh : Fin r → Fin r → Ω) :
    offTestedRectangle (assembleTestedRectangle I J outside fresh) I J = assembleTestedRectangle I J outside 0 := by
  funext i j
  obtain ⟨i', rfl⟩ := (testedColumnPartition I).surjective i
  obtain ⟨j', rfl⟩ := (testedColumnPartition J).surjective j
  cases i' <;> cases j' <;>
    simp only [offTestedRectangle, assembleTestedRectangle, Equiv.symm_apply_apply,
      testedColumnPartition_inl, testedColumnPartition_inr,
      testedColumnPartition_symm_untested, testedColumnPartition_symm_tested,
      untestedColumnEmbedding_not_tested, false_and, and_false, if_false] <;>
    simp [testedColumnSupport]

theorem offTestedRectangle_eq_assembled_outside {Ω : Type*} [Zero Ω] {n m r : ℕ}
    (I : Fin r ↪o Fin n) (J : Fin r ↪o Fin m) (Z : Matrix (Fin n) (Fin m) Ω) :
    offTestedRectangle Z I J = assembleTestedRectangle I J (splitTestedRectangle I J Z).1 0 := by
  have h := offTestedRectangle_assembled I J (splitTestedRectangle I J Z).1 (splitTestedRectangle I J Z).2
  rw [assembleTestedRectangle_split] at h
  exact h

theorem splitTestedRectangle_measurePreserving {Ω : Type*} [MeasurableSpace Ω] {n m r : ℕ}
    (μ : Fin n → Fin m → Measure Ω) [∀ i j, IsProbabilityMeasure (μ i j)]
    (I : Fin r ↪o Fin n) (J : Fin r ↪o Fin m) :
    MeasurePreserving (splitTestedRectangle (Ω := Ω) I J)
      (Measure.pi (fun i => Measure.pi (μ i)))
      (((Measure.pi (fun i => Measure.pi (fun j => μ i (untestedColumnEmbedding J j)))).prod
          (Measure.pi (fun i => Measure.pi (fun j => μ (untestedColumnEmbedding I i) (J j))))).prod
        (Measure.pi (fun i => Measure.pi (fun j => μ (I i) (J j))))) := by
  let μC := Measure.pi (fun i => Measure.pi (fun j => μ i (untestedColumnEmbedding J j)))
  let μR := Measure.pi (fun i => Measure.pi (fun j => μ (untestedColumnEmbedding I i) (J j)))
  let μF := Measure.pi (fun i => Measure.pi (fun j => μ (I i) (J j)))
  have hColumns := splitTestedColumns_measurePreserving μ J
  have hRows := splitTestedColumnRow_measurePreserving (fun i => Measure.pi (fun j => μ i (J j))) I
  have h := ((measurePreserving_prodAssoc μC μR μF).symm).comp
    (((MeasurePreserving.id μC).prod hRows).comp hColumns)
  exact h

theorem assembleTestedRectangle_measurable {Ω : Type*} [MeasurableSpace Ω] {n m r : ℕ}
    (I : Fin r ↪o Fin n) (J : Fin r ↪o Fin m) :
    Measurable (fun p : TestedRectangleOutside Ω n m r × (Fin r → Fin r → Ω) =>
      assembleTestedRectangle I J p.1 p.2) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  cases hj : (testedColumnPartition J).symm j with
  | inl j₀ => simp only [assembleTestedRectangle, hj]; fun_prop
  | inr j₁ =>
      cases hi : (testedColumnPartition I).symm i with
      | inl i₀ => simp only [assembleTestedRectangle, hj, hi]; fun_prop
      | inr i₁ => simp only [assembleTestedRectangle, hj, hi]; fun_prop

end PeriodicBands
