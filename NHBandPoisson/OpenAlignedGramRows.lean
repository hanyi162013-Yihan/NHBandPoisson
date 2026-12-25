module

public import NHBandPoisson.OpenAlignedSpreadForm
public import NHBandPoisson.AlignedMassNumerator

/-! Express each surviving open-chain row as a single Gram mixture after
clearing its local denominator. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

namespace NHBandPoisson

variable {W n : ℕ}

abbrev OpenSurvivingSite (s : Finset (Site W (n+1))) := {i : Site W (n+1) // i ∉ s}

abbrev OpenRowGramTerm (s : Finset (Site W (n+1))) (r : OpenSurvivingSite s) :=
  AmplitudeGramTerm (Fin (n+1)) (amplitudeDrawSize s r.val.1) ⊕ OpenSurvivingSite s

noncomputable def openRowGramWeight (a : Fin W) (s : Finset (Site W (n+1))) (z : ℂ)
    (x : Fin n → ℝ) (r : OpenSurvivingSite s) : OpenRowGramTerm s r → ℝ
  | .inl t => entryVariance W *
      amplitudeGramWeight r.val.1 (alignedAmplitudeMultiplier s r.val.1) z
        (openSupportedMass (pinnedProfileMass x) r.val.1) t
  | .inr t => if t.val.2 ≠ a ∧ OpenAdjacent r.val.1 t.val.1 then
      entryVariance W * openAlignedMass (pinnedProfileMass x) r.val.1 ^ amplitudeDrawSize s r.val.1
    else 0

noncomputable def openRowGramVector (a : Fin W) (s : Finset (Site W (n+1))) (z : ℂ)
    (r : OpenSurvivingSite s) : OpenRowGramTerm s r → OpenSurvivingSite s → ℂ
  | .inl t => fun c ↦ if c.val.2 = a then amplitudeGramVector 0 r.val.1 z t c.val.1 else 0
  | .inr t => Pi.single t 1

noncomputable def openGramRow (a : Fin W) (s : Finset (Site W (n+1))) (z : ℂ)
    (x : Fin n → ℝ) (r : OpenSurvivingSite s) :
    Matrix (OpenSurvivingSite s) (OpenSurvivingSite s) ℂ :=
  rowGramMixture (openRowGramWeight a s z x r) (openRowGramVector a s z r)

theorem openSupportedMass_logConvex (k j : Fin (n+1)) :
    NonnegativeMidpointLogConvex (fun x : Fin n → ℝ ↦ openSupportedMass (pinnedProfileMass x) k j) := by
  by_cases h : OpenAdjacent k j
  · simpa [openSupportedMass,h] using pinnedProfileMass_logConvex j
  · simpa [openSupportedMass,h] using
      (NonnegativeMidpointLogConvex.const (E := Fin n → ℝ) (le_refl (0:ℝ)))

theorem openAlignedMass_logConvex (k : Fin (n+1)) :
    NonnegativeMidpointLogConvex (fun x : Fin n → ℝ ↦ openAlignedMass (pinnedProfileMass x) k) :=
  NonnegativeMidpointLogConvex.sum _ _ fun j _ ↦ openSupportedMass_logConvex k j

theorem openGramRow_determinant_logConvex (a : Fin W) (s : Finset (Site W (n+1)))
    (hs : s ∈ transverseDiagonalSubsets a) (z : ℂ) (hz : ‖z‖≤1) :
    NonnegativeMidpointLogConvex (fun x : Fin n → ℝ ↦ (determinantMoment (openGramRow a s z x)).re) := by
  apply determinantMoment_gramMixtures_logConvex
  intro r t
  let k := r.val.1
  let hτ := NonnegativeMidpointLogConvex.const (E := Fin n → ℝ) (entryVariance_nonneg W)
  cases t with
  | inl t =>
    have hd := (by decide : 0<3).trans_le (three_le_amplitudeDrawSize a hs k)
    have hν : 0 ≤ alignedAmplitudeMultiplier s k := by
      linarith only [three_le_alignedAmplitudeMultiplier a hs k]
    exact hτ.mul (amplitudeGramWeight_logConvex hd k _ hν (alignedAmplitudeMultiplier_le_drawSize s k)
      z hz (fun x ↦ openSupportedMass (pinnedProfileMass x) k) (openSupportedMass_logConvex k) t)
  | inr t =>
    by_cases h : t.val.2≠a ∧ OpenAdjacent r.val.1 t.val.1
    · simpa [openRowGramWeight,h] using hτ.mul ((openAlignedMass_logConvex k).pow (amplitudeDrawSize s k))
    · simpa [openRowGramWeight,h] using
        (NonnegativeMidpointLogConvex.const (E := Fin n → ℝ) (le_refl (0:ℝ)))

private theorem openAmplitudeCleared_eq_gram (a : Fin W) (s : Finset (Site W (n+1)))
    (hs : s ∈ transverseDiagonalSubsets a) (z : ℂ) (x : Fin n → ℝ) (k : Fin (n+1)) :
    (openAlignedMass (pinnedProfileMass x) k ^ amplitudeDrawSize s k *
      openAlignedScale (W := W) (pinnedProfileMass x) k) •
      openNormalizedAmplitudeMoment 0 a z (pinnedProfileMass x) s k =
      rowGramMixture (T := AmplitudeGramTerm (Fin (n+1)) (amplitudeDrawSize s k))
        (fun t ↦ entryVariance W * amplitudeGramWeight k (alignedAmplitudeMultiplier s k) z
          (openSupportedMass (pinnedProfileMass x) k) t)
        (amplitudeGramVector 0 k z) := by
  let μ := pinnedProfileMass x
  let d := amplitudeDrawSize s k
  let S := openAlignedMass μ k
  let ν := alignedAmplitudeMultiplier s k
  let p := openAlignedShare μ k
  have hμ := pinnedProfileMass_pos x
  have hd := (by decide : 2≤3).trans (three_le_amplitudeDrawSize a hs k)
  have hp := sum_openAlignedShare μ hμ k
  have hS : 0 < S := openAlignedMass_pos μ hμ k
  have hP (j : Fin (n+1)) : openSupportedMass μ k j = S * p j := by
    change openSupportedMass μ k j = S * (openSupportedMass μ k j / S)
    field_simp
  change (S^d * (entryVariance W * S)) • amplitudeSiteMoment 0 k p (ν*p k) z = _
  rw [amplitudeSiteMoment_eq_homogeneousGramSum hd 0 k ν z p hp]
  have hfun : openSupportedMass μ k = (fun j ↦ S * p j) := funext hP
  rw [hfun]
  simp only [rowGramMixture,amplitudeGramWeight_smul hd,Finset.smul_sum,smul_smul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [pow_succ]
  congr 1
  ring

private theorem rowGramMixture_coordinate {I : Type*} [Fintype I] [DecidableEq I]
    (w : I → ℝ) (c d : I) :
    rowGramMixture w (fun i ↦ Pi.single i 1) c d = if c=d then (w c : ℂ) else 0 := by
  by_cases h : c=d
  · subst d
    simp only [rowGramMixture,Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,
      Complex.real_smul,Pi.star_apply,Complex.star_def,ite_true]
    have h (i : I) : (w i : ℂ) * ((Pi.single i (1:ℂ) : I → ℂ) c * conj ((Pi.single i (1:ℂ) : I → ℂ) c)) =
        if c=i then (w i : ℂ) else 0 := by
      by_cases hi : c=i <;> simp [hi]
    simp only [h]
    rw [Finset.sum_eq_single c]
    · simp
    · intro b _ hb
      exact ite_eq_right (Ne.symm hb)
    · simp
  · simp only [rowGramMixture,Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,
      Complex.real_smul,Pi.star_apply,Complex.star_def,ite_eq_right h]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : c=i
    · subst i
      simp [Pi.single_eq_of_ne (Ne.symm h)]
    · simp [Pi.single_eq_of_ne hi]

theorem openGramRow_eq_smul_spread (a : Fin W) (s : Finset (Site W (n+1)))
    (hs : s ∈ transverseDiagonalSubsets a) (z : ℂ) (x : Fin n → ℝ) (r : OpenSurvivingSite s) :
    openGramRow a s z x r =
      openAlignedMass (pinnedProfileMass x) r.val.1 ^ amplitudeDrawSize s r.val.1 •
        openSpreadAlignedMoments 0 a z (pinnedProfileMass x) s r := by
  let μ := pinnedProfileMass x
  let k := r.val.1
  let S := openAlignedMass μ k
  let D := S ^ amplitudeDrawSize s k
  let w (t : OpenSurvivingSite s) := openRowGramWeight a s z x r (.inr t)
  let wA (t : AmplitudeGramTerm (Fin (n+1)) (amplitudeDrawSize s k)) := openRowGramWeight a s z x r (.inl t)
  let vA (t : AmplitudeGramTerm (Fin (n+1)) (amplitudeDrawSize s k)) := openRowGramVector a s z r (.inl t)
  have hμ := pinnedProfileMass_pos x
  have h0 : μ 0 = 1 := rfl
  have hCleared := openAmplitudeCleared_eq_gram a s hs z x k
  have hW (c : OpenSurvivingSite s) : w c = if c.val.2 ≠ a ∧ OpenAdjacent k c.val.1 then entryVariance W * D else 0 :=
    rfl
  unfold openGramRow rowGramMixture
  rw [Fintype.sum_sum_type]
  change rowGramMixture wA vA + rowGramMixture w (fun i ↦ Pi.single i 1) = _
  ext c d
  simp only [Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,rowGramMixture_coordinate,hW]
  have hAmp (c : OpenSurvivingSite s) (hc : c.val.2=a) :
      (survivingAmplitudeEquiv a hs c.val.1).val = c := Subtype.ext (Prod.ext rfl hc.symm)
  by_cases hc : c.val.2 = a <;> by_cases hd : d.val.2 = a
  · have hEntry := congrArg (fun M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ ↦ M c.val.1 d.val.1) hCleared
    have hUa : rowGramMixture wA vA c d =
        rowGramMixture wA (amplitudeGramVector 0 k z) c.val.1 d.val.1 := by
      simp [rowGramMixture,Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,vA,
        openRowGramVector,hc,hd,Pi.star_apply,k]
    change (D * openAlignedScale (W := W) μ k : ℝ) •
        openNormalizedAmplitudeMoment 0 a z μ s k c.val.1 d.val.1 =
      rowGramMixture wA (amplitudeGramVector 0 k z) c.val.1 d.val.1 at hEntry
    rw [hUa,← hEntry]
    have hAmpEntry := openSpreadAlignedMoments_amplitude 0 a z μ hμ h0 hs r c.val.1 d.val.1
    rw [hAmp c hc,hAmp d hd] at hAmpEntry
    rw [hAmpEntry]
    simp only [hc,ne_eq,not_true_eq_false,false_and,ite_false,Complex.ofReal_zero,ite_self,
      add_zero,Complex.real_smul,Complex.ofReal_mul]
    ring
  · have hCD : c≠d := fun h ↦ hd (h ▸ hc)
    rw [openSpreadAlignedMoments_mixed 0 a z μ hμ s r c d (Or.inl ⟨hc,hd⟩)]
    simp [rowGramMixture,Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,vA,
      openRowGramVector,hd,hCD,Pi.star_apply]
  · have hCD : c≠d := fun h ↦ hc (h.symm ▸ hd)
    rw [openSpreadAlignedMoments_mixed 0 a z μ hμ s r c d (Or.inr ⟨hc,hd⟩)]
    simp [rowGramMixture,Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,vA,
      openRowGramVector,hc,hCD,Pi.star_apply]
  · rw [openSpreadAlignedMoments_transverse 0 a z μ hμ s r c d hc hd]
    simp only [rowGramMixture,Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,vA,
      openRowGramVector,hc,ite_false,zero_mul,smul_zero,Finset.sum_const_zero,zero_add,
      Pi.star_apply]
    by_cases h : c=d
    · subst d
      have he : OpenAdjacent r.val.1 c.val.1 ↔ OpenAdjacent k c.val.1 := Iff.rfl
      by_cases j : OpenAdjacent k c.val.1
      · simp [hc,j,Complex.ofReal_mul,mul_comm,D,S,k,μ]
      · simp [hc,j,he]
    · simp [h]

end NHBandPoisson
