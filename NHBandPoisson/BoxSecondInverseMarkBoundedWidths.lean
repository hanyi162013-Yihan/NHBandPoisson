module

public import NHBandPoisson.PinnedSecondMomentBoundedWidths
public import NHBandPoisson.PoissonFromPairAndInverseMoments

/-! The per-row spatial bounds give Proposition 5.1's marked moment
for every bounded range of widths. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem ae_boxSecondInverseMark_le_of_pinnedWeightMean
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (μ : Measure (BandMatrix W ℓ)) [IsFiniteMeasure μ]
    (hW : 0<W) (hℓ : 0<ℓ) (hR : ∀ b, R b b)
    (hS : ∀ᵐ A ∂μ, A.charpoly.Separable)
    (hCopr : ∀ᵐ A ∂μ, ∀ i, IsCoprime A.charpoly (principalMinor A i).charpoly)
    (hμ : let P : BoxEntrySupport W ℓ := fun p ↦ R p.1.1 p.2.1
      ∀ i, μ = ((Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W)).prod
        (Measure.pi (fun _ : BoxRowColumns P i ↦ entryLaw W))).map (assembleSplitBoxRow P i))
    {δ C : ℝ} (h : ∀ (i : Site W ℓ) z, z∈bulk δ → pinnedWeightMean R μ i 2 z≤C) :
    ∀ᵐ z : ℂ ∂volume, z∈bulk δ →
      boxMarkedDensity (W := W) (fun p ↦ R p.1.1 p.2.1) (boxSpectralInversePowerMark R 2) z≤ENNReal.ofReal C := by
  let n := ((W*ℓ:ℕ):ℝ≥0∞)
  have hn : n≠0 := by simp [n,hW.ne',hℓ.ne']
  have hn' : n≠⊤ := ENNReal.natCast_ne_top _
  have hEq := eventually_all.mpr (fun (i : Site W ℓ) ↦
    ae_boxRowInverseWeightDensity_eq_pinnedWeightMean R μ hW hR i 2 hS hCopr (hμ i))
  filter_upwards [hEq] with z hz
  intro hBulk
  change n⁻¹*(∑ i, boxRowInverseWeightDensity R i 2 z)≤_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ ↦ ENNReal.ofReal C) (fun i _ ↦ ?_)) zero_le).trans_eq ?_
  · rw [hz i]
    exact ENNReal.ofReal_le_ofReal (h i z hBulk)
  · rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,card_site,← mul_assoc,
      ENNReal.inv_mul_cancel hn hn',one_mul]

theorem exists_boxSecondInverseMark_le_boundedWidths {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1)
    (W₀ : ℕ) :
    ∃ C>0, ∀ W : ℕ, 0<W → W≤W₀ →
      (∀ ℓ>0, ∀ᵐ z : ℂ ∂volume, z∈bulk δ → openSecondInverseMarkDensity W ℓ z≤ENNReal.ofReal C) ∧
      (∀ ℓ≥4, ∀ᵐ z : ℂ ∂volume, z∈bulk δ →
        boxMarkedDensity (W := W) (ℓ := ℓ) (fun p ↦ Adjacent p.1.1 p.2.1)
          (boxSpectralInversePowerMark Adjacent 2) z≤ENNReal.ofReal C) := by
  obtain ⟨A,hA,hPin⟩ := exists_pinnedSecondMoment_le_polynomial hδ hδ'
  refine ⟨A*(max 1 (W₀:ℝ))^140, by positivity, ?_⟩
  intro W hW hW₀
  have hW' : (W:ℝ)≤max 1 (W₀:ℝ) :=
    (show (W:ℝ)≤W₀ by exact_mod_cast hW₀).trans (le_max_right _ _)
  have hMono : A*(W:ℝ)^140≤A*(max 1 (W₀:ℝ))^140 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg W) hW' _) hA.le
  constructor
  · intro ℓ hℓ
    exact ae_boxSecondInverseMark_le_of_pinnedWeightMean OpenAdjacent (openMatrixLaw W ℓ)
      hW hℓ (fun _ ↦ Or.inl rfl) (ae_openCharpoly_separable hW) (ae_openCharpoly_coprime_principalMinors hW)
      (openMatrixLaw_eq_map_splitBoxRow W ℓ) (fun i z hz ↦ ((hPin W hW z hz).1 ℓ i).trans hMono)
  · intro ℓ hℓ
    have hℓ₀ : 0<ℓ := by omega
    have hIndex : (ℓ-3)+3=ℓ := by omega
    apply ae_boxSecondInverseMark_le_of_pinnedWeightMean Adjacent (matrixLaw W ℓ)
      hW hℓ₀ (fun _ ↦ Or.inl rfl) (ae_charpoly_separable hW)
      (ae_charpoly_coprime_principalMinors hW hℓ) (matrixLaw_eq_map_splitBoxRow W ℓ)
    intro i z hz
    refine le_trans ?_ hMono
    exact (hIndex ▸ (hPin W hW z hz).2 (ℓ-3)) i

end NHBandPoisson
