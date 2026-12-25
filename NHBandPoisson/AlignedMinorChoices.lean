module

public import NHBandPoisson.AlignedCycleAmplitude

/-! Reindex the amplitude selection by blocks and keep its transverse coefficient. -/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace NHBandPoisson

variable {W n : ℕ}

/-- A transverse shift pattern and an amplitude-row choice of the required size. -/
abbrev AlignedMinorChoice (a : Fin W) (n : ℕ) :=
  Σ s : {s : Finset (Site W (n + 1)) // s ∈ transverseDiagonalSubsets a},
    {rows : Finset {i : Site W (n + 1) // i ∉ s.val} //
      rows.card = (survivingAmplitudeColumns a s.val).card}

/-- Row order compatible with the canonical order of the amplitude columns. -/
noncomputable def amplitudeChoiceRows (a : Fin W) (c : AlignedMinorChoice a n) :
    Fin (n + 1) ≃ {i : {i : Site W (n + 1) // i ∉ c.1.val} // i ∈ c.2.val} :=
  (survivingAmplitudeEquiv a c.1.property).trans
    (assignmentEquiv c.2.val (survivingAmplitudeColumns a c.1.val) c.2.property).symm

/-- The block of each selected amplitude row. -/
noncomputable def amplitudeChoiceBlock (a : Fin W) (c : AlignedMinorChoice a n) (i : Fin (n + 1)) :
    Fin (n + 1) :=
  (amplitudeChoiceRows a c i).val.val.1

/-- The transverse minor attached to one choice. -/
noncomputable def transverseChoiceMoment (a : Fin W) (c : AlignedMinorChoice a n) : ℂ :=
  let cols := survivingAmplitudeColumns a c.1.val
  let g := assignmentComplEquiv c.2.val cols c.2.property
  determinantMoment (fun i : {j : {i : Site W (n + 1) // i ∉ c.1.val} // j ∉ c.2.val} ↦
    (transverseMinorMoments a c.1.val i.val).submatrix (fun j ↦ (g j).val) (fun j ↦ (g j).val))

theorem transverseMinorMoments_posSemidef (a : Fin W) (s : Finset (Site W (n + 1)))
    (r : {i : Site W (n + 1) // i ∉ s}) : (transverseMinorMoments a s r).PosSemidef := by
  let d (i : {j : Site W (n + 1) // j ∉ s}) : ℂ :=
    if i.val.2 ≠ a ∧ Adjacent r.val.1 i.val.1 then (entryVariance W : ℂ) else 0
  have he : transverseMinorMoments a s r = Matrix.diagonal d := by
    ext i j
    by_cases he : i = j
    · subst j
      simp [transverseMinorMoments, d]
    · simp [transverseMinorMoments, he]
  rw [he]
  apply Matrix.PosSemidef.diagonal
  intro i
  change 0 ≤ d i
  unfold d
  split_ifs
  · exact Complex.zero_le_real.mpr (entryVariance_nonneg W)
  · exact le_rfl

theorem re_transverseChoiceMoment_nonneg (a : Fin W) (c : AlignedMinorChoice a n) :
    0 ≤ (transverseChoiceMoment a c).re :=
  determinantMoment_nonneg _ fun i ↦ (transverseMinorMoments_posSemidef a c.1.val i.val).submatrix _

theorem im_transverseChoiceMoment (a : Fin W) (c : AlignedMinorChoice a n) :
    (transverseChoiceMoment a c).im = 0 :=
  determinantMoment_im_eq_zero _ fun i ↦ (transverseMinorMoments_posSemidef a c.1.val i.val).submatrix _

/-- The transverse and shift coefficient is independent of the profile. -/
noncomputable def alignedChoiceWeight (a : Fin W) (c : AlignedMinorChoice a n) (z : ℂ) : ℝ :=
  (‖z‖ ^ 2) ^ c.1.val.card * (transverseChoiceMoment a c).re

theorem alignedChoiceWeight_nonneg (a : Fin W) (c : AlignedMinorChoice a n) (z : ℂ) :
    0 ≤ alignedChoiceWeight a c z :=
  mul_nonneg (by positivity) (re_transverseChoiceMoment_nonneg a c)

theorem re_assignedMinorProduct_aligned (a : Fin W) (c : AlignedMinorChoice a n)
    (b : Fin (n + 1)) (z : ℂ) (μ : Fin (n + 1) → ℝ)
    (hμ : ∀ j, 0 < μ j) (hb : μ b = 1) :
    (assignedMinorProduct (fun r ↦ maskMoment (survivingAmplitudeColumns a c.1.val)
          (spreadAlignedMoments b a z μ c.1.val r)) (transverseMinorMoments a c.1.val)
        c.2.val (survivingAmplitudeColumns a c.1.val) c.2.property).re =
      (∏ i, alignedAmplitudeScale a μ (amplitudeChoiceBlock a c i)) *
        (determinantMoment (fun i ↦ normalizedAlignedAmplitudeMoment b a z μ c.1.val
          (amplitudeChoiceBlock a c i))).re * (transverseChoiceMoment a c).re := by
  let s := c.1.val
  let cols := survivingAmplitudeColumns a s
  let f := assignmentEquiv c.2.val cols c.2.property
  let e := amplitudeChoiceRows a c
  let ι (j : Fin (n + 1)) := (survivingAmplitudeEquiv a c.1.property j).val
  let U (r : {j : {i : Site W (n + 1) // i ∉ s} // j ∈ c.2.val}) :=
    (maskMoment cols (spreadAlignedMoments b a z μ s r.val)).submatrix
      (fun j ↦ (f j).val) (fun j ↦ (f j).val)
  change (determinantMoment U * transverseChoiceMoment a c).re = _
  rw [Complex.mul_re, im_transverseChoiceMoment, mul_zero, sub_zero]
  congr 1
  rw [← determinantMoment_reindex U e]
  have hfe (i : Fin (n + 1)) : f (e i) = survivingAmplitudeEquiv a c.1.property i :=
    f.apply_symm_apply _
  have hu (i : Fin (n + 1)) :
      (U (e i)).submatrix e e = (spreadAlignedMoments b a z μ s (e i).val).submatrix ι ι := by
    ext j l
    have hj : ι j ∈ cols := (survivingAmplitudeEquiv a c.1.property j).property
    have hl : ι l ∈ cols := (survivingAmplitudeEquiv a c.1.property l).property
    simp only [U, Matrix.submatrix_apply, hfe, maskMoment, Matrix.of_apply,
      show ∀ j, (survivingAmplitudeEquiv a c.1.property j).val = ι j from fun _ ↦ rfl, hj, hl,
      and_self, ite_true]
  have hM : (fun i ↦ (U (e i)).submatrix e e) = fun i ↦
      alignedAmplitudeScale a μ (amplitudeChoiceBlock a c i) •
        normalizedAlignedAmplitudeMoment b a z μ s (amplitudeChoiceBlock a c i) := by
    funext i
    rw [hu i]
    exact spreadAlignedMoments_amplitudeSubmatrix b a z μ hμ hb c.1.property (e i).val
  rw [hM]
  simp only [← Complex.coe_smul, determinantMoment_scaleRows, ← Complex.ofReal_prod,
    Complex.re_ofReal_mul]
  rfl

end NHBandPoisson
