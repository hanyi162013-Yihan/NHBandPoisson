module

public import NHBandPoisson.MassPolynomialGram
public import NHBandPoisson.OpenAlignedMassNumerator

/-! The ring and open-chain Jacobian numerators are actual polynomials
with nonnegative coefficients in the mass variables. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {W n : ℕ}

private theorem supportedProfileMass_hasPolynomial (k j : Fin (n+1)) :
    HasNonnegativeMassPolynomial (pinnedProfileMass (k := n)) (fun x ↦ supportedProfileMass k x j) := by
  by_cases h : Adjacent k j
  · simpa [supportedProfileMass,h] using
      HasNonnegativeMassPolynomial.coordinate (μ := pinnedProfileMass (k := n)) j
  · simpa [supportedProfileMass,h] using
      HasNonnegativeMassPolynomial.const (μ := pinnedProfileMass (k := n)) (le_refl (0:ℝ))

private theorem alignedRowMass_hasPolynomial (a : Fin W) (k : Fin (n+1)) :
    HasNonnegativeMassPolynomial (pinnedProfileMass (k := n))
      (fun x ↦ alignedRowMass a (pinnedProfileMass x) (k,a)) := by
  have h : (fun x ↦ alignedRowMass a (pinnedProfileMass x) (k,a)) =
      fun x ↦ ∑ j, supportedProfileMass k x j := by
    funext x
    exact alignedRowMass_eq_supportedMass a _ (fun j ↦ (pinnedProfileMass_pos x j).le) (k,a)
  rw [h]
  exact HasNonnegativeMassPolynomial.sum _ _ fun j _ ↦ supportedProfileMass_hasPolynomial k j

private theorem alignedAmplitudeGramNumerator_hasPolynomial (a : Fin W) (c : AlignedMinorChoice a n)
    (z : ℂ) (hz : ‖z‖≤1) :
    HasNonnegativeMassPolynomial (pinnedProfileMass (k := n))
      (fun x ↦ (determinantMoment (alignedAmplitudeGramNumerator a c z x)).re) := by
  let b := amplitudeChoiceBlock a c
  let d (i : Fin (n+1)) := amplitudeDrawSize c.1.val (b i)
  let w (x : Fin n → ℝ) (i : Fin (n+1)) :=
    amplitudeGramWeight (d := d i) (b i) (alignedAmplitudeMultiplier c.1.val (b i)) z
      (supportedProfileMass (b i) x)
  have hw (i : Fin (n+1)) (t : AmplitudeGramTerm (Fin (n+1)) (d i)) :
      HasNonnegativeMassPolynomial (pinnedProfileMass (k := n)) (fun x ↦ w x i t) := by
    have hd : 0<d i := (by decide : 0<3).trans_le (three_le_amplitudeDrawSize a c.1.property (b i))
    exact amplitudeGramWeight_hasMassPolynomial hd (b i) _
      (by linarith only [three_le_alignedAmplitudeMultiplier a c.1.property (b i)])
      (alignedAmplitudeMultiplier_le_drawSize c.1.val (b i)) z hz (supportedProfileMass (b i))
      (supportedProfileMass_hasPolynomial (b i)) t
  exact determinantMoment_gramMixtures_hasMassPolynomial w
    (fun x i t ↦ (hw i t).nonneg x (fun j ↦ (pinnedProfileMass_pos x j).le)) hw
    (fun i ↦ amplitudeGramVector 0 (b i) z)

theorem alignedMinorMassNumerator_hasPolynomial (a : Fin W) (z : ℂ) (hz : ‖z‖≤1) :
    HasNonnegativeMassPolynomial (pinnedProfileMass (k := n)) (alignedMinorMassNumerator a z) := by
  rw [show alignedMinorMassNumerator a z = _ from funext (alignedMinorMassNumerator_eq_sum a z)]
  apply HasNonnegativeMassPolynomial.sum
  intro c _
  exact ((HasNonnegativeMassPolynomial.const
    (mul_nonneg (alignedChoiceWeight_nonneg a c z) (pow_nonneg (entryVariance_nonneg W) _))).mul
    (alignedAmplitudeGramNumerator_hasPolynomial a c z hz)).mul
    (HasNonnegativeMassPolynomial.prod _ _ fun k _ ↦
      (alignedRowMass_hasPolynomial a k).pow (5*W-amplitudeChoiceDegree a c k))

private theorem openSupportedMass_hasPolynomial (k j : Fin (n+1)) :
    HasNonnegativeMassPolynomial (pinnedProfileMass (k := n))
      (fun x ↦ openSupportedMass (pinnedProfileMass x) k j) := by
  by_cases h : OpenAdjacent k j
  · simpa [openSupportedMass,h] using
      HasNonnegativeMassPolynomial.coordinate (μ := pinnedProfileMass (k := n)) j
  · simpa [openSupportedMass,h] using
      HasNonnegativeMassPolynomial.const (μ := pinnedProfileMass (k := n)) (le_refl (0:ℝ))

private theorem openAlignedMass_hasPolynomial (k : Fin (n+1)) :
    HasNonnegativeMassPolynomial (pinnedProfileMass (k := n))
      (fun x ↦ openAlignedMass (pinnedProfileMass x) k) :=
  HasNonnegativeMassPolynomial.sum _ _ fun j _ ↦ openSupportedMass_hasPolynomial k j

private theorem openRowGramWeight_hasPolynomial (a : Fin W) (s : Finset (Site W (n+1)))
    (hs : s∈transverseDiagonalSubsets a) (z : ℂ) (hz : ‖z‖≤1) (r : OpenSurvivingSite s)
    (t : OpenRowGramTerm s r) :
    HasNonnegativeMassPolynomial (pinnedProfileMass (k := n)) (fun x ↦ openRowGramWeight a s z x r t) := by
  let k := r.val.1
  let hτ := HasNonnegativeMassPolynomial.const (μ := pinnedProfileMass (k := n)) (entryVariance_nonneg W)
  cases t with
  | inl t =>
    have hd := (by decide : 0<3).trans_le (three_le_amplitudeDrawSize a hs k)
    have hν : 0≤alignedAmplitudeMultiplier s k := by
      linarith only [three_le_alignedAmplitudeMultiplier a hs k]
    exact hτ.mul (amplitudeGramWeight_hasMassPolynomial hd k _ hν
      (alignedAmplitudeMultiplier_le_drawSize s k) z hz (fun x ↦ openSupportedMass (pinnedProfileMass x) k)
      (openSupportedMass_hasPolynomial k) t)
  | inr t =>
    by_cases h : t.val.2≠a ∧ OpenAdjacent r.val.1 t.val.1
    · simpa [openRowGramWeight,h] using hτ.mul ((openAlignedMass_hasPolynomial k).pow (amplitudeDrawSize s k))
    · simpa [openRowGramWeight,h] using
        HasNonnegativeMassPolynomial.const (μ := pinnedProfileMass (k := n)) (le_refl (0:ℝ))

theorem openAlignedMassNumerator_hasPolynomial (a : Fin W) (z : ℂ) (hz : ‖z‖≤1) :
    HasNonnegativeMassPolynomial (pinnedProfileMass (k := n)) (openAlignedMassNumerator a z) := by
  rw [show openAlignedMassNumerator a z = _ from funext (openAlignedMassNumerator_eq_sum a z)]
  apply HasNonnegativeMassPolynomial.sum
  intro s hs
  have hw := openRowGramWeight_hasPolynomial a s hs z hz
  have h₀ (x : Fin n → ℝ) (r : OpenSurvivingSite s) (t : OpenRowGramTerm s r) :
      0≤openRowGramWeight a s z x r t :=
    (hw r t).nonneg x (fun j ↦ (pinnedProfileMass_pos x j).le)
  have hGram := determinantMoment_gramMixtures_hasMassPolynomial (fun x ↦ openRowGramWeight a s z x) h₀
    hw (openRowGramVector a s z)
  exact (HasNonnegativeMassPolynomial.const (pow_nonneg (sq_nonneg ‖z‖) s.card)).mul
    (hGram.mul (HasNonnegativeMassPolynomial.prod _ _ fun k _ ↦
      (openAlignedMass_hasPolynomial k).pow (5*W-openBlockDenominatorDegree s k)))

end NHBandPoisson
