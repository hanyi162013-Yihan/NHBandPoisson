module

public import NHBandPoisson.BoxIntervalMinorCutGeometry
public import NHBandPoisson.BoxIntervalGreenLocality

/-! The resolvent comparison across a cut also holds after omitting the pin
inside the coupled interval. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ r : ℕ}

noncomputable def boxMinorGreenEntry (z : ℂ) (a : Site W ℓ) (x y : DeletedSite a)
    (A : BandMatrix W ℓ) : ℂ :=
  (principalMinor (shiftedBandMatrix A z) a)⁻¹ x y

theorem measurable_boxMinorGreenEntry (z : ℂ) (a : Site W ℓ) (x y : DeletedSite a) :
    Measurable (boxMinorGreenEntry z a x y) :=
  (measurable_complexMatrixInverse.comp
    ((continuous_id.matrix_submatrix (Subtype.val : DeletedSite a → Site W ℓ)
      (Subtype.val : DeletedSite a → Site W ℓ)).measurable.comp
        (continuous_shiftedBandMatrix z).measurable)).eval_matrix (i := x) (j := y)

noncomputable def boxIntervalMinorGreenDifference (e : Site W r ↪ Site W ℓ) (z : ℂ)
    (a : Site W r) (x y : DeletedSite a) (A : BandMatrix W ℓ) : ℂ :=
  boxMinorGreenEntry z (e a) (restrictionOmitEmbedding e a x) (restrictionOmitEmbedding e a y) A -
    boxMinorGreenEntry z a x y (A.submatrix e e)

theorem measurable_boxIntervalMinorGreenDifference (e : Site W r ↪ Site W ℓ)
    (z : ℂ) (a : Site W r) (x y : DeletedSite a) :
    Measurable (boxIntervalMinorGreenDifference e z a x y) :=
  (measurable_boxMinorGreenEntry z (e a) (restrictionOmitEmbedding e a x)
      (restrictionOmitEmbedding e a y)).sub
    ((measurable_boxMinorGreenEntry z a x y).comp (continuous_id.matrix_submatrix e e).measurable)

theorem lintegral_boxIntervalMinorGreenDifference_le (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (hW : 0<W) (z : ℂ) (e : Site W r ↪ Site W ℓ) (a : Site W r) (x y : DeletedSite a) (D : ℕ)
    (hNear : ∀ u : Site W r, ∀ v : RestrictionExterior e, R (e u).1 v.val.1 →
      D≤openBlockDistance x.val.1 u.1)
    (hSize : (restrictionCrossingPairs R e).card≤6*W^2)
    {q C c : ℝ} (hq : 0<q) (hq' : q≤1) (_hC : 0<C) (hc : 0≤c)
    (hMap : MeasurePreserving (fun A : BandMatrix W ℓ ↦ A.submatrix e e)
      (supportedBoxLaw (fun v : Site W ℓ × Site W ℓ ↦ R v.1.1 v.2.1)) (openMatrixLaw W r))
    (hSupp : ∀ᵐ A ∂supportedBoxLaw (fun v : Site W ℓ × Site W ℓ ↦ R v.1.1 v.2.1),
      ∀ i j : Site W ℓ, ¬R i.1 j.1 → A i j=0)
    (hDet : ∀ᵐ A ∂supportedBoxLaw (fun v : Site W ℓ × Site W ℓ ↦ R v.1.1 v.2.1),
      (principalMinor (shiftedBandMatrix A z) (e a)).det≠0)
    (hOpen : ∀ u v : DeletedSite a,
      (∫⁻ A, scalarSquarePower q (boxMinorGreenEntry z a u v A) ∂openMatrixLaw W r) ≤
        ENNReal.ofReal (C*(W:ℝ)^38*Real.exp (-c*openBlockDistance u.val.1 v.val.1/W)))
    (hFull : ∀ u v : DeletedSite (e a),
      (∫⁻ A, scalarSquarePower q (boxMinorGreenEntry z (e a) u v A)
        ∂supportedBoxLaw (fun v : Site W ℓ × Site W ℓ ↦ R v.1.1 v.2.1))≤ENNReal.ofReal (C*(W:ℝ)^38)) :
    (∫⁻ A, scalarSquarePower (q/3) (boxIntervalMinorGreenDifference e z a x y A)
      ∂supportedBoxLaw (fun v : Site W ℓ × Site W ℓ ↦ R v.1.1 v.2.1))≤
      ENNReal.ofReal (12*(max 1 C)^2*(W:ℝ)^79*Real.exp (-(c/3)*D/W)) := by
  classical
  let P : BoxEntrySupport W ℓ := fun v ↦ R v.1.1 v.2.1
  let : DecidablePred P := fun _ ↦ inferInstanceAs (Decidable (R _ _))
  let μ := supportedBoxLaw P
  let e' := restrictionOmitEmbedding e a
  let S := minorCrossingPairs R e a
  let T (A : BandMatrix W ℓ) := principalMinor (shiftedBandMatrix A z) (e a)
  let B := max 1 C*(W:ℝ)^38
  have hT : Measurable T :=
    (continuous_id.matrix_submatrix (Subtype.val : DeletedSite (e a) → Site W ℓ)
      (Subtype.val : DeletedSite (e a) → Site W ℓ)).measurable.comp (continuous_shiftedBandMatrix z).measurable
  have hw : (1:ℝ)≤W := by exact_mod_cast hW
  have hB : 1≤B := by
    simpa only [one_mul] using mul_le_mul (le_max_left (1:ℝ) C) (one_le_pow₀ hw : 1≤(W:ℝ)^38)
      zero_le_one (by positivity)
  have hWide : C*(W:ℝ)^38≤B := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  have hSub (A : BandMatrix W ℓ) : (T A).submatrix e' e' = principalMinor (shiftedBandMatrix (A.submatrix e e) z) a := by
    have h := submatrix_shiftedBandMatrix A z e
    change (shiftedBandMatrix A z).submatrix e e = shiftedBandMatrix (A.submatrix e e) z at h
    rw [← h]
    exact (principalMinor_submatrix_eq_restriction (shiftedBandMatrix A z) e a).symm
  have hD : ∀ᵐ A ∂μ, (T A).det≠0 ∧ ((T A).submatrix e' e').det≠0 := by
    filter_upwards [hDet,hMap.quasiMeasurePreserving.ae (ae_openShiftedPrincipalMinor_ne_zero hW z a)]
      with A h1 h2
    exact ⟨h1,by rw [hSub]; exact h2⟩
  have hElt (A : BandMatrix W ℓ) (u : DeletedSite a) (v : RestrictionExterior e') :
      T A (e' u) v.val=A (e u.val) v.val.val := by
    have hne : e u.val≠v.val.val := fun h ↦ (restrictionOmitExteriorEquiv e a v).property ⟨u.val,h⟩
    change shiftedBandMatrix A z (e u.val) v.val.val=A (e u.val) v.val.val
    simp [shiftedBandMatrix,hne]
  have hS : ∀ᵐ A ∂μ, ∀ u : DeletedSite a, ∀ v : RestrictionExterior e', (u,v)∉S → T A (e' u) v.val=0 := by
    filter_upwards [hSupp] with A hA u v huv
    rw [hElt]
    exact hA _ _ ((mem_minorCrossingPairs_iff R e a u v).not.mp huv)
  have hA (b : DeletedSite a × RestrictionExterior e') (hb : b∈S) :
      (∫⁻ A, scalarSquarePower q (((T A).submatrix e' e')⁻¹ x b.1) ∂μ)≤
        ENNReal.ofReal (B*Real.exp (-c*D/W)) := by
    let F (A : BandMatrix W r) := scalarSquarePower q (boxMinorGreenEntry z a x b.1 A)
    have hF : Measurable F := (measurable_scalarSquarePower q).comp (measurable_boxMinorGreenEntry z a x b.1)
    simp_rw [hSub]
    calc
      _ = ∫⁻ A, F A ∂openMatrixLaw W r := hMap.lintegral_comp hF
      _ ≤ _ := (hOpen x b.1).trans (ENNReal.ofReal_le_ofReal (mul_le_mul hWide (Real.exp_le_exp.mpr (by
        have hDist := hNear b.1.val (restrictionOmitExteriorEquiv e a b.2)
          ((mem_minorCrossingPairs_iff R e a b.1 b.2).mp hb)
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonpos_left (by exact_mod_cast hDist) (neg_nonpos.mpr hc)) (by positivity)))
        (Real.exp_nonneg _) (zero_le_one.trans hB)))
  have hL (b : DeletedSite a × RestrictionExterior e') (hb : b∈S) :
      (∫⁻ A, scalarSquarePower q (T A (e' b.1) b.2.val) ∂μ)≤ENNReal.ofReal (2*(W:ℝ)) := by
    simp_rw [hElt]
    exact lintegral_supportedBoxEntry_squarePower_le P hW (e b.1.val) b.2.val.val
      (fun _ _ ↦ (mem_minorCrossingPairs_iff R e a b.1 b.2).mp hb) hq.le hq'
  have hG (b : DeletedSite a × RestrictionExterior e') :
      (∫⁻ A, scalarSquarePower q ((T A)⁻¹ b.2.val (e' y)) ∂μ)≤ENNReal.ofReal B :=
    (hFull b.2.val (e' y)).trans (ENNReal.ofReal_le_ofReal hWide)
  have hSize' : S.card≤6*W^2 := (card_minorCrossingPairs_le R e a).trans hSize
  have h := lintegral_inverseRestrictionDifference_decay μ T hT e' x y hq hq' S hW hSize' hB hD hS hA hL
    (fun b _ ↦ hG b)
  simp_rw [hSub] at h
  refine h.trans_eq ?_
  congr 1
  unfold B
  ring

end NHBandPoisson
