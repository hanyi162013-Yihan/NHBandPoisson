module

public import NHBandPoisson.BlockMaximizerCoordinate
public import NHBandPoisson.PeriodicEigenlineBlockMass

/-! Uniform weights on all maximizing blocks respect cyclic rotation,
including when several blocks tie. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Classical ENNReal Matrix

namespace NHBandPoisson

variable {W L : ℕ}

def blockMaximizerSet (f : Fin L → ℝ) : Finset (Fin L) :=
  Finset.univ.filter (IsBlockMassMaximizer f)

theorem blockMaximizerSet_nonempty (hL : 0 < L) (f : Fin L → ℝ) :
    (blockMaximizerSet f).Nonempty := by
  obtain ⟨b, hb⟩ := exists_firstBlockMassMaximizer hL f
  exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.1⟩⟩

def blockMaximizerWeight (f : Fin L → ℝ) (b : Fin L) : ℝ≥0∞ :=
  if b ∈ blockMaximizerSet f then ((blockMaximizerSet f).card : ℝ≥0∞)⁻¹ else 0

theorem sum_blockMaximizerWeight (hL : 0 < L) (f : Fin L → ℝ) :
    ∑ b, blockMaximizerWeight f b = 1 := by
  let S := blockMaximizerSet f
  have hP : 0 < S.card := Finset.card_pos.mpr (blockMaximizerSet_nonempty hL f)
  change (∑ b, if b ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0) = _
  rw [← Finset.sum_filter, show Finset.univ.filter (fun b ↦ b ∈ S) = S by ext b; simp,
    Finset.sum_const, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast hP.ne') (ENNReal.natCast_ne_top _)

theorem measurable_blockMaximizerWeight {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → Fin L → ℝ} (hf : Measurable f) (b : Fin L) :
    Measurable (fun x ↦ blockMaximizerWeight (f x) b) := by
  have hM (b : Fin L) : MeasurableSet {x | b ∈ blockMaximizerSet (f x)} := by
    have hE : {x | b ∈ blockMaximizerSet (f x)} = ⋂ j, {x | f x j ≤ f x b} := by
      ext x
      simp [blockMaximizerSet, IsBlockMassMaximizer]
    rw [hE]
    exact MeasurableSet.iInter fun j ↦ measurableSet_le (hf.eval (a := j)) (hf.eval (a := b))
  have hC : Measurable (fun x ↦ (blockMaximizerSet (f x)).card) := by
    simp only [blockMaximizerSet, Finset.card_filter]
    apply Finset.measurable_fun_sum
    intro j _
    have h := hM j
    simp only [blockMaximizerSet, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact Measurable.ite h measurable_const measurable_const
  have hCR : Measurable (fun x ↦ ((blockMaximizerSet (f x)).card : ℝ≥0∞)) :=
    (Measurable.of_discrete : Measurable (fun n : ℕ ↦ (n : ℝ≥0∞))).comp hC
  exact Measurable.ite (hM b) hCR.inv measurable_const

theorem blockMaximizerWeight_comp_equiv (f : Fin L → ℝ) (e : Fin L ≃ Fin L) (b : Fin L) :
    blockMaximizerWeight (f ∘ e) b = blockMaximizerWeight f (e b) := by
  have hM (j : Fin L) : j ∈ blockMaximizerSet (f ∘ e) ↔ e j ∈ blockMaximizerSet f := by
    simp only [blockMaximizerSet, Finset.mem_filter, Finset.mem_univ, true_and, IsBlockMassMaximizer,
      Function.comp_apply]
    exact ⟨fun h i ↦ (e.apply_symm_apply i) ▸ h (e.symm i), fun h i ↦ h (e i)⟩
  have hC : (blockMaximizerSet (f ∘ e)).card = (blockMaximizerSet f).card := by
    let S := blockMaximizerSet (f ∘ e)
    let T := blockMaximizerSet f
    let E : S ≃ T := Equiv.subtypeEquiv e hM
    simpa only [Fintype.card_coe] using Fintype.card_congr E
  unfold blockMaximizerWeight
  rw [hC]
  by_cases h : b ∈ blockMaximizerSet (f ∘ e)
  · rw [ite_eq_left h, ite_eq_left ((hM b).mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt (hM b).mpr h)]

def orderedLineMaximizerWeight (A : BandMatrix W L)
    (j : Fin (Fintype.card (Site W L))) (b : Fin L) : ℝ≥0∞ :=
  blockMaximizerWeight (markedBlockMass (orderedRightLine A j)) b

theorem measurable_orderedLineMaximizerWeight (j : Fin (Fintype.card (Site W L))) (b : Fin L) :
    Measurable (fun A : BandMatrix W L ↦ orderedLineMaximizerWeight A j b) :=
  measurable_blockMaximizerWeight (Measurable.of_eval fun c ↦
    (continuous_markedBlockMass c).measurable.comp (measurable_orderedRightLine j)) b

theorem orderedLineMaximizerWeight_blockRotation [NeZero L] (A : BandMatrix W L)
    (j : Fin (Fintype.card (Site W L))) (a b : Fin L) :
    orderedLineMaximizerWeight (A.submatrix (ringBlockRotation W a) (ringBlockRotation W a)) j b =
      orderedLineMaximizerWeight A j (b + a) := by
  unfold orderedLineMaximizerWeight
  rw [orderedRightLine_submatrix_siteEquiv]
  have h : markedBlockMass ((orderedRightLine A j).submatrix (ringBlockRotation W a) (ringBlockRotation W a)) =
      markedBlockMass (orderedRightLine A j) ∘ Equiv.addRight a :=
    funext fun c ↦ markedBlockMass_ringBlockRotation (orderedRightLine A j) a c
  rw [h]
  exact blockMaximizerWeight_comp_equiv _ _ _

end NHBandPoisson
