module

public import NHBandPoisson.RevisedCoreWrappedLaw
public import NHBandPoisson.RevisedCorePowerComparison

/-! Section 6.2, equation (6.4), for any consecutive interval of the
ring. Rotating the whole input retains the joint coupling of its
resolvent with the subpath resolvent. Thus the estimate has exactly
the constants of the initial interval, uniformly in its origin. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {W L n : ℕ}

theorem revisedCoreWrapped_gap_eq (s : Fin L) (hn : n ≤ L) (i : Site W n) (w : ℂ) :
    let e := revisedCoreWrappedEmbedding W s hn
    let p := boxIntervalSiteEmbedding W 0 (show 0+n ≤ L by omega)
    (∫⁻ X, ENNReal.ofReal (revisedCoreWindowGap e i w X
      (cutPeriodicWrap (X.submatrix e e))) ∂matrixLaw W L) =
    ∫⁻ X, ENNReal.ofReal (revisedCoreWindowGap p i w X
      ((cutPeriodicWrap X).submatrix p p)) ∂matrixLaw W L := by
  let : NeZero L := ⟨(lt_of_le_of_lt (Nat.zero_le _) s.isLt).ne'⟩
  intro e p
  have hF := (measurable_revisedCoreWindowGap p i w
    ((continuous_cutPeriodicWrap W L).matrix_submatrix p p).measurable).ennreal_ofReal
  refine Eq.trans ?_ ((revisedCoreWrapped_rotationLaw W s).lintegral_comp hF)
  apply lintegral_congr
  intro X
  dsimp only [revisedCoreWindowGap,e]
  rw [revisedCoreWrapped_column s hn,revisedCoreWrapped_cut_eq s hn]

theorem revisedCore_power_ring_wrapped :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ d > 0, ∃ C ≥ 0, ∀ K : ℕ, ∃ B ≥ 0,
    ∀ W L r n : ℕ, 1 ≤ W → L ≤ W^2 → W ≤ r → ∀ s : Fin L, ∀ hn : n ≤ L,
    ∀ i : Site W n, 3*r ≤ i.1.val → i.1.val+3*r < n → ∀ w ∈ bulk δ,
    let e := revisedCoreWrappedEmbedding W s hn
    (∫⁻ X, ENNReal.ofReal (revisedCoreWindowGap e i w X
      (cutPeriodicWrap (X.submatrix e e))) ∂matrixLaw W L) ≤
      ENNReal.ofReal (C * Real.exp (-d*(r:ℝ)/W) + B/(W:ℝ)^K) := by
  intro δ hδ hδ'
  obtain ⟨d,hd,C,hC,h⟩ := revisedCore_power_ring_interval δ hδ hδ'
  refine ⟨d,hd,C,hC,?_⟩
  intro K
  obtain ⟨B,hB,hK⟩ := h K
  refine ⟨B,hB,?_⟩
  intro W L r n hW hL hr s hn i hi hi' w hw
  exact (revisedCoreWrapped_gap_eq s hn i w).trans_le
    (hK W L r n 0 hW hL hr (by omega) i hi hi' w hw)

/-- Equation (6.4) for the consecutive blocks beginning at an arbitrary
residue `s`, up to and including one full circuit. The cut in the local
coordinates removes the closing bond in the full-circuit case. -/
theorem revisedCore_equation_6_4_wrapped :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ d > 0, ∃ C ≥ 0, ∀ K : ℕ, ∃ B ≥ 0,
    ∀ W L r n : ℕ, 1 ≤ W → L ≤ W^2 → W ≤ r → ∀ s : Fin L, ∀ hn : n ≤ L,
    ∀ i : Site W n, 3*r ≤ i.1.val → i.1.val+3*r < n → ∀ w ∈ bulk δ,
    let e := revisedCoreWrappedEmbedding W s hn
    let F (X : BandMatrix W L) := ‖revisedCoreWindow i.1
      (revisedCoreColumn X w (e i) ∘ e - revisedCoreColumn (cutPeriodicWrap (X.submatrix e e)) w i)‖
    Integrable F (matrixLaw W L) ∧ (∫ X, F X ∂matrixLaw W L) / Real.sqrt W ≤
      C * Real.exp (-d*(r:ℝ)/W) + B/(W:ℝ)^K := by
  intro δ hδ hδ'
  obtain ⟨d,hd,C,hC,h⟩ := revisedCore_power_ring_wrapped δ hδ hδ'
  refine ⟨d,hd,C,hC,?_⟩
  intro K
  obtain ⟨B,hB,hK⟩ := h K
  refine ⟨B,hB,?_⟩
  intro W L r n hW hL hr s hn i hi hi' w hw e
  exact revisedCoreWindowGap_mean hW _ e i w (revisedCoreWrapped_pathLaw W s hn).measurable
    (by positivity) (hK W L r n hW hL hr s hn i hi hi' w hw)

/-- On a proper consecutive interval, the result also holds for the
principal submatrix itself, including intervals that cross residue zero. -/
theorem revisedCore_equation_6_4_principal :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ d > 0, ∃ C ≥ 0, ∀ K : ℕ, ∃ B ≥ 0,
    ∀ W L r n : ℕ, 1 ≤ W → L ≤ W^2 → W ≤ r → ∀ s : Fin L, ∀ hn : n < L,
    ∀ i : Site W n, 3*r ≤ i.1.val → i.1.val+3*r < n → ∀ w ∈ bulk δ,
    let e := revisedCoreWrappedEmbedding W s hn.le
    let F (X : BandMatrix W L) := ‖revisedCoreWindow i.1
      (revisedCoreColumn X w (e i) ∘ e - revisedCoreColumn (X.submatrix e e) w i)‖
    Integrable F (matrixLaw W L) ∧ (∫ X, F X ∂matrixLaw W L) / Real.sqrt W ≤
      C * Real.exp (-d*(r:ℝ)/W) + B/(W:ℝ)^K := by
  intro δ hδ hδ'
  obtain ⟨d,hd,C,hC,h⟩ := revisedCore_power_ring_wrapped δ hδ hδ'
  refine ⟨d,hd,C,hC,?_⟩
  intro K
  obtain ⟨B,hB,hK⟩ := h K
  refine ⟨B,hB,?_⟩
  intro W L r n hW hL hr s hn i hi hi' w hw e
  refine revisedCoreWindowGap_mean hW _ e i w (revisedCoreWrapped_principalLaw W s hn).measurable
    (by positivity) (le_trans ?_ (hK W L r n hW hL hr s hn.le i hi hi' w hw))
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [revisedCoreWrapped_proper_ae W s hn] with X hX
  exact congrArg (fun Q ↦ ENNReal.ofReal (revisedCoreWindowGap e i w X Q)) hX.symm

end NHBandPoisson
