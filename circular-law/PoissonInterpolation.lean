module

public import PoissonCountContinuity
public import CrossoverCountUniform
public import NHBandPoisson.DilatedPoissonBorelCounts

/-! Uniform interpolation in Corollary 16.2. The width and number of
blocks are the actual sizes. The comparison includes arbitrarily large
effective times in Wasserstein distance. The total variation clause is
restricted to bounded times. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

variable {I : Type} [Fintype I]
local notation "V" => I → ℕ

def expandedCrossoverTime (W L : ℕ) (a : ℂ) : ℝ :=
  ((W*L:ℕ):ℝ) / ((W:ℝ)^2 * (1-‖a‖^2))

theorem expandedCrossoverTime_eq {W L : ℕ} (hw : 1≤W) (hl : 1≤L) (a : ℂ) :
    expandedCrossoverTime W L a = crossoverEffectiveTime (L-1) (W-1) a := by
  have hp : (W:ℝ) ≠ 0 := by positivity
  unfold expandedCrossoverTime crossoverEffectiveTime
  rw [Nat.add_sub_of_le hw,Nat.cast_sub hl,Nat.cast_one,sub_add_cancel,Nat.cast_mul,
    ← div_div_eq_mul_div, sq]
  field_simp

theorem expandedSpectralLaw_eq {W L : ℕ} (hw : 1≤W) (hl : 1≤L) (a : ℂ) :
    scaledBandSpectralPointProcessLaw (matrixLaw W L) (Real.sqrt ((W*L:ℕ):ℝ)) a =
      crossoverBulkSpectralLaw (L-1) (W-1) a := by
  unfold crossoverBulkSpectralLaw
  simp only [Nat.add_sub_of_le hw,Nat.cast_sub hl,Nat.cast_one,
    sub_add_cancel,Nat.cast_mul,mul_comm (W:ℝ)]
  exact congrArg₂ (fun w l ↦ scaledBandSpectralPointProcessLaw (matrixLaw w l)
    (Real.sqrt ((L:ℝ)*W)) a) (Nat.add_sub_of_le hw).symm (Nat.sub_add_cancel hl).symm

def crossoverCountWasserstein (B : I→Set ℂ) (hB : ∀ i,MeasurableSet (B i))
    (W L : ℕ) (a : ℂ) : ℝ≥0∞ :=
  countWassersteinOne
    (scaledBandWindowCountVectorLaw (matrixLaw W L) (Real.sqrt ((W*L:ℕ):ℝ)) a B)
    (crossoverCountReadoutLaw (crossoverFiniteTimeLaw (expandedCrossoverTime W L a)) B hB : Measure V)

theorem crossoverCountWasserstein_of_coupling {B : I→Set ℂ} {hB : ∀ i,MeasurableSet (B i)}
    {W L : ℕ} (hw : 1≤W) (hl : 1≤L) {a : ℂ} {ε : ℝ}
    (h : CrossoverCountApprox B hB (L-1) (W-1) a ε) :
    crossoverCountWasserstein B hB W L a < ENNReal.ofReal ε := by
  obtain ⟨Γ,h₁,h₂,hΓ⟩ := h
  unfold crossoverCountWasserstein
  rw [expandedCrossoverTime_eq hw hl,← map_scaledBandSpectralPointProcessLaw_planarVagueWindowCountVector
    _ _ _ B hB,expandedSpectralLaw_eq hw hl]
  exact (countWassersteinOne_le Γ h₁ h₂).trans_lt hΓ

private theorem tendsto_pred {W : ℕ→ℕ} (hw : Tendsto W atTop atTop) :
    Tendsto (fun n ↦ W n - 1) atTop atTop := by
  apply tendsto_atTop.mpr
  intro r
  filter_upwards [hw.eventually_ge_atTop (r+1)] with n hn
  omega

/-- The supremum in Corollary 16.2, even for overlapping continuity sets. -/
theorem expanded_uniform_crossover_counts {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    {W L : ℕ→ℕ} (hw : Tendsto W atTop atTop) (hl : ∀ᶠ n in atTop, 3≤L n)
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (hb : ∀ i,Bornology.IsBounded (B i))
    (hNull : ∀ i,volume (frontier (B i))=0) :
    Tendsto (fun n ↦ ⨆ a ∈ bulk δ,crossoverCountWasserstein B hB (W n) (L n) a)
      atTop (𝓝 0) := by
  have hLen : ∀ᶠ n in atTop, 3≤(L n - 1)+1 := hl.mono fun _ hn ↦ by omega
  refine tendsto_order.2 ⟨fun _ h ↦ False.elim ((not_lt_of_ge bot_le) h), fun b h ↦ ?_⟩
  obtain ⟨a,ha,hab⟩ := exists_between h
  have ha' := (hab.trans_le le_top).ne
  have hε := ENNReal.toReal_pos ha.ne' ha'
  have hu := eventually_uniform_crossoverCountApprox_of_fullRange
    poisson_full_range_laplace poissonNearOnePoint hδ hδ' (fun n ↦ L n-1) (fun n ↦ W n-1)
    hLen (tendsto_pred hw) hB hb hNull hε
  filter_upwards [hu,hw.eventually_ge_atTop 1,hl] with n hn hw' hl'
  refine lt_of_le_of_lt (iSup_le fun z ↦ iSup_le fun hz ↦ ?_) hab
  exact (crossoverCountWasserstein_of_coupling hw' (by omega : 1≤L n) (hn z hz)).le.trans_eq
    (ENNReal.ofReal_toReal ha')

/-- The same matrix comparison in total variation for bounded effective times.
The window can be any bounded Borel set. -/
theorem expanded_uniform_crossover_window {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    {W L : ℕ→ℕ} (hw : Tendsto W atTop atTop) (hl : ∀ᶠ n in atTop, 3≤L n)
    {B : Set ℂ} (hB : MeasurableSet B) (hb : Bornology.IsBounded B)
    (S : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop, ∀ a ∈ bulk δ,expandedCrossoverTime (W n) (L n) a ≤ S →
      crossoverWindowDistance B
        (scaledBandSpectralPointProcessLaw (matrixLaw (W n) (L n))
          (Real.sqrt ((W n*L n:ℕ):ℝ)) a)
        (crossoverFiniteTimeLaw (expandedCrossoverTime (W n) (L n) a)) < ε := by
  have hLen : ∀ᶠ n in atTop, 3≤(L n - 1)+1 := hl.mono fun _ hn ↦ by omega
  have h := eventually_uniform_crossoverFiniteTimeInterpolation hδ hδ'.le
    (fun n ↦ L n-1) (fun n ↦ W n-1) hLen (tendsto_pred hw) hB hb S hε
  filter_upwards [h,hw.eventually_ge_atTop 1,hl] with n hn hw' hl' a ha
  have hl₁ : 1 ≤ L n := by omega
  rw [expandedCrossoverTime_eq hw' hl₁,expandedSpectralLaw_eq hw' hl₁]
  exact hn a ha

/-- Corollary 16.2 of the expanded paper. The time interval includes
both endpoints. The count statement uses a common family of windows,
and the total variation statement can use any bounded Borel window. -/
theorem expanded_corollary16_2 {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    {W L : ℕ→ℕ} (hw : Tendsto W atTop atTop) (hl : ∀ᶠ n in atTop,3≤L n)
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (hb : ∀ i,Bornology.IsBounded (B i))
    (hNull : ∀ i,volume (frontier (B i))=0)
    (hDis : ∀ i j,i≠j → volume (B i ∩ B j)=0) :
    (∀ t : ℝ≥0∞, Tendsto (fun s ↦ countWassersteinOne
      (crossoverCountReadoutLaw (crossoverExtendedTimeLaw s) B hB : Measure V)
      (crossoverCountReadoutLaw (crossoverExtendedTimeLaw t) B hB : Measure V)) (𝓝 t) (𝓝 0)) ∧
    Tendsto (fun n ↦ ⨆ a ∈ bulk δ,crossoverCountWasserstein B hB (W n) (L n) a)
      atTop (𝓝 0) ∧
    ∀ U : Set ℂ, MeasurableSet U → Bornology.IsBounded U → ∀ S ε : ℝ, 0<ε →
      ∀ᶠ n in atTop, ∀ a ∈ bulk δ,expandedCrossoverTime (W n) (L n) a ≤ S →
        crossoverWindowDistance U
          (scaledBandSpectralPointProcessLaw (matrixLaw (W n) (L n))
            (Real.sqrt ((W n*L n:ℕ):ℝ)) a)
          (crossoverFiniteTimeLaw (expandedCrossoverTime (W n) (L n) a)) < ε :=
  ⟨fun t ↦ tendsto_countWassersteinOne_crossoverExtendedTimeLaw t hB hb hNull hDis,
    expanded_uniform_crossover_counts hδ hδ' hw hl hB hb hNull,
    fun _ hU hu S _ hε ↦ expanded_uniform_crossover_window hδ hδ' hw hl hU hu S hε⟩

end NHBandPoisson

