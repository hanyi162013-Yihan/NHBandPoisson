module

public import NHBandPoisson.OpenAlignedMoments

/-! Amplitude and transverse blocks of the scaled open-chain row moments. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def openAlignedScale {W : ℕ} (μ : Fin ℓ → ℝ) (k : Fin ℓ) : ℝ :=
  entryVariance W * openAlignedMass μ k

private theorem complex_sqrt_sq (x : ℝ) (hx : 0 ≤ x) : (Real.sqrt x : ℂ) ^ 2 = (x : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt hx]

/-- The normalized centered covariance has the pinned share projection. -/
theorem openCenteredAlignedMoment_amplitude (b : Fin ℓ) (a : Fin W)
    (μ : Fin ℓ → ℝ) (hμ : ∀ k, 0 < μ k) (r : Site W ℓ) (j l : Fin ℓ) :
    let p := openAlignedShare μ r.1
    let q (v : Fin ℓ) := (pinnedAmplitudeShare b p v : ℂ)
    openCenteredAlignedMoment b a μ r (j, a) (l, a) =
      (openAlignedScale (W := W) μ r.1 : ℂ) * ((if j = l then q j else 0) - q j * q l) := by
  dsimp only
  rw [openCenteredAlignedMoment_projection b a μ hμ]
  by_cases hjb : j = b
  · subst j
    simp [pinnedAmplitudeShare]
  by_cases hlb : l = b
  · subst l
    simp [pinnedAmplitudeShare, hjb]
  have hjpin : (j, a) ≠ (b, a) := fun h ↦ hjb (congrArg Prod.fst h)
  have hlpin : (l, a) ≠ (b, a) := fun h ↦ hlb (congrArg Prod.fst h)
  by_cases hj : OpenAdjacent r.1 j
  · by_cases hl : OpenAdjacent r.1 l
    · simp only [pinnedAmplitudeShare, hjb, hlb, ite_false, ne_eq, not_false_eq_true, hj, hl, and_self,
        ite_true, openAlignedScale, openAlignedShare, openSupportedMass, alignedColumnFactors, alignedVector,
        Pi.single_eq_same, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_div, Prod.mk.injEq, and_true]
      let Sj := (Real.sqrt (μ j) : ℂ)
      let Sl := (Real.sqrt (μ l) : ℂ)
      let S := (openAlignedMass μ r.1 : ℂ)
      have hS : S ≠ 0 := by
        dsimp only [S]
        exact_mod_cast (openAlignedMass_pos μ hμ r.1).ne'
      have hj2 : Sj ^ 2 = (μ j : ℂ) := complex_sqrt_sq _ (hμ j).le
      have hl2 : Sl ^ 2 = (μ l : ℂ) := complex_sqrt_sq _ (hμ l).le
      change Sj * Sl * ((entryVariance W : ℂ) * ((if j = l then 1 else 0) - Sj * Sl / S)) =
        (entryVariance W : ℂ) * S * ((if j = l then (μ j : ℂ) / S else 0) -
          ((μ j : ℂ) / S) * ((μ l : ℂ) / S))
      rw [← hj2, ← hl2]
      by_cases h : j = l
      · subst l
        simp only [ite_true, Sl, Sj, mul_div_assoc]
        field_simp
      · simp only [h, ite_false]
        field_simp
        ring
    · have hne : j ≠ l := fun h ↦ hl (h ▸ hj)
      simp [hne, pinnedAmplitudeShare, openAlignedShare, openSupportedMass, hjb, hlb, hjpin, hlpin, hj, hl]
  · simp [pinnedAmplitudeShare, openAlignedShare, openSupportedMass, hjb, hlb, hjpin, hlpin, hj]

private theorem openAlignedMean_transverse_column (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (r c : Site W ℓ) (hc : c.2≠a) :
    openScaledAlignedMean b a z μ r c=if c=r then -z else 0 := by
  have hPin : c≠(b,a) := fun h ↦ hc (congrArg Prod.snd h)
  have hV : alignedVector a μ c=0 := by simp [alignedVector,hc]
  by_cases hs : OpenAdjacent r.1 c.1
  · have he : openKernelDiagonalLabel r=(⟨c,hs⟩ : OpenKernelActive r) ↔ r=c :=
      ⟨fun h ↦ congrArg Subtype.val h,fun h ↦ Subtype.ext h⟩
    simp only [openScaledAlignedMean,openRightAffineRowOffset,openRightAffineRowAnchor,
      openAmplitudeColumnFactors,ite_eq_right hPin,alignedColumnFactors,ite_eq_right hc,
      Pi.sub_apply,Pi.smul_apply,Pi.single_eq_of_ne hPin,smul_eq_mul,Matrix.col_apply,
      openRightAffineRowLinear,hs,dite_true,Matrix.of_apply,gaussianResidualCoefficients,
      he,hV,map_zero,zero_div,zero_mul,sub_zero,one_mul,zero_sub]
    by_cases h : r=c
    · subst c; simp
    · simp [h,Ne.symm h]
  · have he : c≠r := fun h ↦ hs (Or.inl (congrArg Prod.fst h).symm)
    simp [openScaledAlignedMean,openRightAffineRowOffset,openRightAffineRowAnchor,
      openAmplitudeColumnFactors,openRightAffineRowLinear,hPin,hs,he]

theorem openScaledAlignedMean_transverse_row (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (r : Site W ℓ) (hr : r.2≠a) :
    openScaledAlignedMean b a z μ r=Pi.single r (-z) := by
  funext c
  by_cases hc : c.2=a
  · have he : c≠r := fun h ↦ hr (h ▸ hc)
    have hV : alignedVector a μ r=0 := by simp [alignedVector,hr]
    rw [Pi.single_eq_of_ne he]
    by_cases hPin : c=(b,a)
    · subst c
      simp [openScaledAlignedMean,openRightAffineRowOffset,openRightAffineRowAnchor,openRightAffineRowLinear,hV]
    by_cases hs : OpenAdjacent r.1 c.1
    · have hd : openKernelDiagonalLabel r≠(⟨c,hs⟩ : OpenKernelActive r) :=
        fun h ↦ he (congrArg Subtype.val h).symm
      have hdv : alignedVector a μ (openKernelDiagonalLabel r).val = 0 := hV
      simp [openScaledAlignedMean,openRightAffineRowOffset,openRightAffineRowAnchor,
        openRightAffineRowLinear,hPin,hs,gaussianResidualCoefficients,hd,hdv]
    · simp [openScaledAlignedMean,openRightAffineRowOffset,openRightAffineRowAnchor,
        openRightAffineRowLinear,hPin,hs]
  · rw [openAlignedMean_transverse_column b a z μ r c hc,Pi.single_apply]

theorem openScaledAlignedMean_amplitude_transverse (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (k : Fin ℓ) (c : Site W ℓ) (hc : c.2≠a) :
    openScaledAlignedMean b a z μ (k,a) c=0 := by
  have he : c≠(k,a) := fun h ↦ hc (congrArg Prod.snd h)
  rw [openAlignedMean_transverse_column b a z μ (k,a) c hc,ite_eq_right he]

theorem openScaledAlignedMean_amplitude (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (hμ : ∀ j, 0 < μ j) (hb : μ b=1) (k j : Fin ℓ) :
    openScaledAlignedMean b a z μ (k,a) (j,a)=
      (Real.sqrt (μ k) : ℂ)*amplitudeSiteMean b k (openAlignedShare μ k) z j := by
  by_cases hj : j=b
  · subst j
    simp [openScaledAlignedMean,openRightAffineRowOffset,openRightAffineRowAnchor,
      openRightAffineRowLinear,openAmplitudeColumnFactors,alignedColumnFactors,
      alignedVector,amplitudeSiteMean,hb]
  have hPin : (j,a)≠(b,a) := fun h ↦ hj (congrArg Prod.fst h)
  by_cases hs : OpenAdjacent k j
  · let r : Site W ℓ := (k,a)
    let c : Site W ℓ := (j,a)
    let d := openKernelDiagonalLabel r
    have he : d=(⟨c,hs⟩ : OpenKernelActive r) ↔ j=k :=
      ⟨fun h ↦ (congrArg (fun t : OpenKernelActive r ↦ t.val.1) h).symm,
        fun h ↦ Subtype.ext (Prod.ext h.symm rfl)⟩
    have hM := openActive_alignedVector_normSq a μ (fun j ↦ (hμ j).le) r
    have hLinear : openRightAffineRowLinear (alignedVector a μ) (b,a) r c d =
        (if j=k then 1 else 0) -
          ((Real.sqrt (μ j) : ℂ)/(openAlignedMass μ k : ℂ))*(Real.sqrt (μ k) : ℂ) := by
      have hC : c ≠ (b,a) := hPin
      have hS : OpenAdjacent r.1 c.1 := hs
      simp only [openRightAffineRowLinear,Matrix.of_apply,hC,ite_false,hS,dite_true]
      change (if d = (⟨c,hs⟩ : OpenKernelActive r) then 1 else 0) -
          (conj (alignedVector a μ c) /
            ((∑ q : OpenKernelActive r, ‖alignedVector a μ q.val‖^2 : ℝ) : ℂ)) *
              alignedVector a μ r = _
      rw [hM]
      simp only [he,c,r,alignedVector,Pi.single_eq_same,Complex.conj_ofReal]
    have hC : c ≠ (b,a) := hPin
    have hOffset : openRightAffineRowOffset (alignedVector a μ) z (b,a) r c =
        -(z * openRightAffineRowLinear (alignedVector a μ) (b,a) r c d) := by
      simp [openRightAffineRowOffset,openRightAffineRowAnchor,Pi.single_eq_of_ne hC,Matrix.col_apply,d]
    change openScaledAlignedMean b a z μ r c=_
    rw [openScaledAlignedMean,hOffset,hLinear]
    simp only [openAmplitudeColumnFactors,hC,ite_false,alignedColumnFactors,c,ite_true,
      amplitudeSiteMean,hj,openAlignedShare,openSupportedMass,hs,Complex.ofReal_div]
    have hSq := complex_sqrt_sq (μ j) (hμ j).le
    rw [← hSq]
    by_cases h : j=k
    · subst j
      simp only [ite_true]
      ring
    · simp only [ite_eq_right h]
      ring
  · have he : j≠k := fun h ↦ hs (h ▸ (Or.inl rfl : OpenAdjacent k k))
    simp [openScaledAlignedMean,openRightAffineRowOffset,openRightAffineRowAnchor,
      openRightAffineRowLinear,hPin,hs,amplitudeSiteMean,hj,he,openAlignedShare,openSupportedMass]

end NHBandPoisson
