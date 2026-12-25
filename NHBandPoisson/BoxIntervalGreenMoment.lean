module

public import NHBandPoisson.BoxIntervalCutGeometry
public import NHBandPoisson.ResolventRestrictionEnvelope

/-! Couple a Gaussian box to its actual principal interval and compare
their Green entries away from the cut. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ r : ℕ}

noncomputable def boxGreenEntry (z : ℂ) (u v : Site W ℓ) (A : BandMatrix W ℓ) : ℂ :=
  (shiftedBandMatrix A z)⁻¹ u v

theorem measurable_boxGreenEntry (z : ℂ) (u v : Site W ℓ) :
    Measurable (boxGreenEntry z u v) :=
  (measurable_complexMatrixInverse.comp (continuous_shiftedBandMatrix z).measurable).eval_matrix
    (i := u) (j := v)

noncomputable def boxIntervalGreenDifference (e : Site W r ↪ Site W ℓ) (z : ℂ) (x y : Site W r)
    (A : BandMatrix W ℓ) : ℂ :=
  boxGreenEntry z (e x) (e y) A - boxGreenEntry z x y (A.submatrix e e)

theorem measurable_boxIntervalGreenDifference (e : Site W r ↪ Site W ℓ)
    (z : ℂ) (x y : Site W r) : Measurable (boxIntervalGreenDifference e z x y) :=
  (measurable_boxGreenEntry z (e x) (e y)).sub
    ((measurable_boxGreenEntry z x y).comp (continuous_id.matrix_submatrix e e).measurable)

theorem lintegral_boxGreenEntry_le_blockMoment (μ : Measure (BandMatrix W ℓ)) (z : ℂ)
    (u v : Site W ℓ) {q : ℝ} (hq : 0≤q) :
    (∫⁻ A, scalarSquarePower q (boxGreenEntry z u v A) ∂μ)≤boxResolventBlockMoment μ u.1 v.1 z q :=
  lintegral_mono fun A ↦ scalarSquarePower_le_squareMassPower hq
    (extractBlock (shiftedBandMatrix A z)⁻¹ u.1 v.1) u.2 v.2

theorem blockMomentEnvelope_le_prefactor {W d : ℕ} {C c : ℝ} (hC : 0≤C) (hc : 0≤c) :
    blockMomentEnvelope W C c d ≤ ENNReal.ofReal (C*(W:ℝ)^17) := by
  have h := blockMomentEnvelope_antitone_distance (W := W) (d := 0) (e := d) hC hc (Nat.zero_le d)
  simpa only [blockMomentEnvelope,Nat.cast_zero,mul_zero,zero_div,Real.exp_zero,mul_one] using h

theorem lintegral_boxIntervalGreenDifference_le (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (hW : 0<W) (z : ℂ) (e : Site W r ↪ Site W ℓ) (x y : Site W r) (D : ℕ)
    (hNear : ∀ u : Site W r, ∀ v : RestrictionExterior e, R (e u).1 v.val.1 →
      D≤openBlockDistance x.1 u.1)
    (hSize : (restrictionCrossingPairs R e).card≤6*W^2)
    {q C c : ℝ} (hq : 0<q) (hq' : q≤1) (_hC : 0<C) (hc : 0≤c)
    (hMap : MeasurePreserving (fun A : BandMatrix W ℓ ↦ A.submatrix e e)
      (supportedBoxLaw (fun v : Site W ℓ × Site W ℓ ↦ R v.1.1 v.2.1)) (openMatrixLaw W r))
    (hSupp : ∀ᵐ A ∂supportedBoxLaw (fun v : Site W ℓ × Site W ℓ ↦ R v.1.1 v.2.1),
      ∀ i j : Site W ℓ, ¬R i.1 j.1 → A i j=0)
    (hDet : ∀ᵐ A ∂supportedBoxLaw (fun v : Site W ℓ × Site W ℓ ↦ R v.1.1 v.2.1),
      (shiftedBandMatrix A z).det≠0 ∧ ((shiftedBandMatrix A z).submatrix e e).det≠0)
    (hOpen : ∀ b d : Fin r, boxResolventBlockMoment (openMatrixLaw W r) b d z q≤
      blockMomentEnvelope W C c (openBlockDistance b d))
    (hFull : ∀ b d : Fin ℓ, boxResolventBlockMoment
      (supportedBoxLaw (fun v : Site W ℓ × Site W ℓ ↦ R v.1.1 v.2.1)) b d z q≤ENNReal.ofReal (C*(W:ℝ)^17)) :
    (∫⁻ A, scalarSquarePower (q/3) (boxIntervalGreenDifference e z x y A)
      ∂supportedBoxLaw (fun v : Site W ℓ × Site W ℓ ↦ R v.1.1 v.2.1))≤
      ENNReal.ofReal (12*(max 1 C)^2*(W:ℝ)^37*Real.exp (-(c/3)*D/W)) := by
  classical
  let P : BoxEntrySupport W ℓ := fun v ↦ R v.1.1 v.2.1
  let : DecidablePred P := fun _ ↦ inferInstanceAs (Decidable (R _ _))
  let μ := supportedBoxLaw P
  let B := max 1 C*(W:ℝ)^17
  let S := restrictionCrossingPairs R e
  have hw : (1:ℝ)≤W := by exact_mod_cast hW
  have hB : 1≤B := by
    simpa only [one_mul] using mul_le_mul (le_max_left (1:ℝ) C) (one_le_pow₀ hw : 1≤(W:ℝ)^17)
      zero_le_one (by positivity)
  have hShift (A : BandMatrix W ℓ) : (shiftedBandMatrix A z).submatrix e e=shiftedBandMatrix (A.submatrix e e) z :=
    submatrix_shiftedBandMatrix A z e
  have hElt (A : BandMatrix W ℓ) (u : Site W r) (v : RestrictionExterior e) :
      shiftedBandMatrix A z (e u) v.val=A (e u) v.val := by
    have hne : e u≠v.val := fun h ↦ v.property ⟨u,h⟩
    simp [shiftedBandMatrix,hne]
  have hS : ∀ᵐ A ∂μ, ∀ u : Site W r, ∀ v : RestrictionExterior e, (u,v)∉S →
      shiftedBandMatrix A z (e u) v.val=0 := by
    filter_upwards [hSupp] with A hA u v huv
    rw [hElt]
    exact hA _ _ ((mem_restrictionCrossingPairs_iff R e u v).not.mp huv)
  have hA (b : Site W r × RestrictionExterior e) (hb : b∈S) :
      (∫⁻ A, scalarSquarePower q (((shiftedBandMatrix A z).submatrix e e)⁻¹ x b.1) ∂μ)≤
        ENNReal.ofReal (B*Real.exp (-c*D/W)) := by
    let F (A : BandMatrix W r) := scalarSquarePower q (boxGreenEntry z x b.1 A)
    have hF : Measurable F := (measurable_scalarSquarePower q).comp (measurable_boxGreenEntry z x b.1)
    simp_rw [hShift]
    calc
      _ = ∫⁻ A, F A ∂openMatrixLaw W r := hMap.lintegral_comp hF
      _ ≤ _ := (lintegral_boxGreenEntry_le_blockMoment _ z x b.1 hq.le).trans
        ((hOpen x.1 b.1.1).trans ((blockMomentEnvelope_mono (le_max_right (1:ℝ) C)
          (zero_le_one.trans (le_max_left (1:ℝ) C)) le_rfl).trans
          (blockMomentEnvelope_antitone_distance (zero_le_one.trans (le_max_left (1:ℝ) C)) hc
            (hNear b.1 b.2 ((mem_restrictionCrossingPairs_iff R e b.1 b.2).mp hb)))))
  have hL (b : Site W r × RestrictionExterior e) (hb : b∈S) :
      (∫⁻ A, scalarSquarePower q (shiftedBandMatrix A z (e b.1) b.2.val) ∂μ)≤ENNReal.ofReal (2*(W:ℝ)) := by
    simp_rw [hElt]
    exact lintegral_supportedBoxEntry_squarePower_le P hW (e b.1) b.2.val
      (fun _ _ ↦ (mem_restrictionCrossingPairs_iff R e b.1 b.2).mp hb) hq.le hq'
  have hG (b : Site W r × RestrictionExterior e) :
      (∫⁻ A, scalarSquarePower q ((shiftedBandMatrix A z)⁻¹ b.2.val (e y)) ∂μ)≤ENNReal.ofReal B :=
    (lintegral_boxGreenEntry_le_blockMoment μ z b.2.val (e y) hq.le).trans
      ((hFull b.2.val.1 (e y).1).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))))
  have h := lintegral_inverseRestrictionDifference_decay μ (fun A ↦ shiftedBandMatrix A z)
    (continuous_shiftedBandMatrix z).measurable e x y hq hq' S hW hSize hB hDet hS hA hL (fun b _ ↦ hG b)
  simp_rw [hShift] at h
  refine h.trans_eq ?_
  congr 1
  unfold B
  ring

end NHBandPoisson
