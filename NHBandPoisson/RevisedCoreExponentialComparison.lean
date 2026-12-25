module

public import NHBandPoisson.RevisedCoreExponentialInterval
public import NHBandPoisson.RevisedCoreWrappedComparison

/-! Strengthening of (6.4) for any consecutive interval of either graph.
The full normalized first moment has pure exponential decay, uniformly
for lengths up to W², including short distances. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

theorem revisedCore_exponential_comparison :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ d > 0, ∃ C ≥ 0,
    ∀ W L r n s : ℕ, 1 ≤ W → L ≤ W^2 → ∀ h : s+n ≤ L,
    ∀ i : Site W n, 3*r ≤ i.1.val → i.1.val+3*r < n → ∀ w ∈ bulk δ,
    let e := boxIntervalSiteEmbedding W s h
    let R := C * Real.exp (-d*(r:ℝ)/W)
    (∫⁻ X, ENNReal.ofReal (revisedCoreWindowGap e i w X
      ((cutPeriodicWrap X).submatrix e e)) ∂matrixLaw W L) ≤ ENNReal.ofReal R ∧
    (∫⁻ Y, ENNReal.ofReal (revisedCoreWindowGap e i w Y
      (Y.submatrix e e)) ∂openMatrixLaw W L) ≤ ENNReal.ofReal R := by
  intro δ hδ hδ'
  obtain ⟨d,hd,C,hC,h⟩ := revisedCore_exponential_ring_interval δ hδ hδ'
  refine ⟨d,hd,2*C,by positivity,?_⟩
  intro W L r n s hW hL hs i hi hi' w hw e R
  let D := C * Real.exp (-d*(r:ℝ)/W)
  have hD : 0 ≤ D := by unfold D; positivity
  have he : ENNReal.ofReal R = ENNReal.ofReal D + ENNReal.ofReal D := by
    rw [← ENNReal.ofReal_add hD hD]
    unfold R D
    congr 1
    ring
  have h₀ := h W L r n s hW hL hs i hi hi' w hw
  have hx : (e i).1.val = s+i.1.val := rfl
  have h₁ := h W L r L 0 hW hL (by omega) (e i) (by omega) (by omega) w hw
  dsimp only at h₁
  rw [revisedCore_full_embedding] at h₁
  rw [he]
  exact ⟨le_add_right h₀,(revisedCoreWindowGap_open hs i w).trans (add_le_add h₁ h₀)⟩

/-- Equation (6.4). For every source at least 3r blocks from both ends
of the chosen interval, compare its actual resolvent column on the
three neighboring blocks with the restricted resolvent column. Both
untruncated norms are integrable. The first estimate is periodic and
the second is for the ordinary path. -/
theorem revisedCore_exponential_6_4 :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ d > 0, ∃ C ≥ 0,
    ∀ W L r n s : ℕ, 1 ≤ W → L ≤ W^2 → ∀ h : s+n ≤ L,
    ∀ i : Site W n, 3*r ≤ i.1.val → i.1.val+3*r < n → ∀ w ∈ bulk δ,
    let e := boxIntervalSiteEmbedding W s h
    let F (X : BandMatrix W L) (Q : BandMatrix W n) :=
      ‖revisedCoreWindow i.1 (revisedCoreColumn X w (e i) ∘ e - revisedCoreColumn Q w i)‖
    let Fper X := F X ((cutPeriodicWrap X).submatrix e e)
    let Fop X := F X (X.submatrix e e)
    let R := C * Real.exp (-d*(r:ℝ)/W)
    (Integrable Fper (matrixLaw W L) ∧ (∫ X, Fper X ∂matrixLaw W L) / Real.sqrt W ≤ R) ∧
    (Integrable Fop (openMatrixLaw W L) ∧ (∫ X, Fop X ∂openMatrixLaw W L) / Real.sqrt W ≤ R) := by
  intro δ hδ hδ'
  obtain ⟨d,hd,C,hC,h⟩ := revisedCore_exponential_comparison δ hδ hδ'
  refine ⟨d,hd,C,hC,?_⟩
  intro W L r n s hW hL hs i hi hi' w hw e F Fper Fop R
  obtain ⟨hper,hop⟩ := h W L r n s hW hL hs i hi hi' w hw
  have hR : 0 ≤ R := by unfold R; positivity
  exact ⟨revisedCoreWindowGap_mean hW _ e i w
      ((continuous_cutPeriodicWrap W L).matrix_submatrix e e).measurable hR hper,
    revisedCoreWindowGap_mean hW _ e i w
      (continuous_id.matrix_submatrix e e).measurable hR hop⟩

theorem revisedCore_exponential_ring_wrapped :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ d > 0, ∃ C ≥ 0,
    ∀ W L r n : ℕ, 1 ≤ W → L ≤ W^2 → ∀ s : Fin L, ∀ hn : n ≤ L,
    ∀ i : Site W n, 3*r ≤ i.1.val → i.1.val+3*r < n → ∀ w ∈ bulk δ,
    let e := revisedCoreWrappedEmbedding W s hn
    (∫⁻ X, ENNReal.ofReal (revisedCoreWindowGap e i w X
      (cutPeriodicWrap (X.submatrix e e))) ∂matrixLaw W L) ≤
      ENNReal.ofReal (C * Real.exp (-d*(r:ℝ)/W)) := by
  intro δ hδ hδ'
  obtain ⟨d,hd,C,hC,h⟩ := revisedCore_exponential_ring_interval δ hδ hδ'
  refine ⟨d,hd,C,hC,?_⟩
  intro W L r n hW hL s hn i hi hi' w hw
  exact (revisedCoreWrapped_gap_eq s hn i w).trans_le
    (h W L r n 0 hW hL (by omega) i hi hi' w hw)

/-- Equation (6.4) for the consecutive blocks beginning at an arbitrary
residue `s`, up to and including one full circuit. The cut in the local
coordinates removes the closing bond in the full-circuit case. -/
theorem revisedCore_exponential_6_4_wrapped :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ d > 0, ∃ C ≥ 0,
    ∀ W L r n : ℕ, 1 ≤ W → L ≤ W^2 → ∀ s : Fin L, ∀ hn : n ≤ L,
    ∀ i : Site W n, 3*r ≤ i.1.val → i.1.val+3*r < n → ∀ w ∈ bulk δ,
    let e := revisedCoreWrappedEmbedding W s hn
    let F (X : BandMatrix W L) := ‖revisedCoreWindow i.1
      (revisedCoreColumn X w (e i) ∘ e - revisedCoreColumn (cutPeriodicWrap (X.submatrix e e)) w i)‖
    Integrable F (matrixLaw W L) ∧ (∫ X, F X ∂matrixLaw W L) / Real.sqrt W ≤
      C * Real.exp (-d*(r:ℝ)/W) := by
  intro δ hδ hδ'
  obtain ⟨d,hd,C,hC,h⟩ := revisedCore_exponential_ring_wrapped δ hδ hδ'
  refine ⟨d,hd,C,hC,?_⟩
  intro W L r n hW hL s hn i hi hi' w hw e
  exact revisedCoreWindowGap_mean hW _ e i w (revisedCoreWrapped_pathLaw W s hn).measurable
    (by positivity) (h W L r n hW hL s hn i hi hi' w hw)

/-- On a proper consecutive interval, the result also holds for the
principal submatrix itself, including intervals that cross residue zero. -/
theorem revisedCore_exponential_6_4_principal :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ d > 0, ∃ C ≥ 0,
    ∀ W L r n : ℕ, 1 ≤ W → L ≤ W^2 → ∀ s : Fin L, ∀ hn : n < L,
    ∀ i : Site W n, 3*r ≤ i.1.val → i.1.val+3*r < n → ∀ w ∈ bulk δ,
    let e := revisedCoreWrappedEmbedding W s hn.le
    let F (X : BandMatrix W L) := ‖revisedCoreWindow i.1
      (revisedCoreColumn X w (e i) ∘ e - revisedCoreColumn (X.submatrix e e) w i)‖
    Integrable F (matrixLaw W L) ∧ (∫ X, F X ∂matrixLaw W L) / Real.sqrt W ≤
      C * Real.exp (-d*(r:ℝ)/W) := by
  intro δ hδ hδ'
  obtain ⟨d,hd,C,hC,h⟩ := revisedCore_exponential_ring_wrapped δ hδ hδ'
  refine ⟨d,hd,C,hC,?_⟩
  intro W L r n hW hL s hn i hi hi' w hw e
  refine revisedCoreWindowGap_mean hW _ e i w (revisedCoreWrapped_principalLaw W s hn).measurable
    (by positivity) (le_trans ?_ (h W L r n hW hL s hn.le i hi hi' w hw))
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [revisedCoreWrapped_proper_ae W s hn] with X hX
  exact congrArg (fun Q ↦ ENNReal.ofReal (revisedCoreWindowGap e i w X Q)) hX.symm

end NHBandPoisson

