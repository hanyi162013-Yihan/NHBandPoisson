module

public import PoissonFullRange
public import NHBandPoisson.PoissonCountVariation

/-! A single threshold in the aspect ratio for all sizes and bulk
centers. At fixed bandwidth this concerns density unfolding. For large
bandwidth it also includes the square-root normalization. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology NNReal

namespace NHBandPoisson

/-- A uniform choice of aspect ratio for an eventually true assertion
along arbitrary sequences. The auxiliary condition G distinguishes
the conclusions which require the width to grow. -/
private theorem poisson_uniform_sizes {δ : ℝ} (G : Prop) {P : ℕ → ℕ → ℂ → Prop}
    (h : ∀ (W L : ℕ → ℕ), (∀ n, 1≤W n) → (∀ n, 1≤L n) →
      Tendsto (fun n ↦ (W n:ℝ)/Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0) →
      (G → Tendsto W atTop atTop) →
      ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ᶠ n in atTop, P (W n) (L n) (z n)) :
    ∃ M : ℕ, 0<M ∧ ∀ W L : ℕ, 1≤W → 1≤L → (M:ℝ)*W ≤ Real.sqrt ((W*L:ℕ):ℝ) →
      (G → M≤W) → ∀ z ∈ bulk δ, P W L z := by
  by_contra! hbad
  choose W L hw hl hsize hlarge z hz hfail using fun n : ℕ ↦ hbad (n+1) (Nat.succ_pos n)
  have hratio : Tendsto (fun n ↦ (W n:ℝ)/Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ by positivity) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    intro n
    have h₁ := hw n
    have h₂ := hl n
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    simpa using hsize n
  have hg (hG : G) : Tendsto W atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_succ n |>.trans (hlarge n hG)) tendsto_id
  obtain ⟨n,hn⟩ := (h W L hw hl hratio hg z hz).exists
  exact hfail n hn

/-- Neighborhood formulation of moving-bulk convergence in law.
A single M suffices for all sizes and centers in each neighborhood. -/
theorem poisson_uniform_process {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    {U V : Set (ProbabilityMeasure PlanarVagueMeasure)}
    (hU : U ∈ 𝓝 unitPlanarPoissonLaw) (hV : V ∈ 𝓝 piInversePlanarPoissonLaw) :
    ∃ M : ℕ, 0<M ∧ ∀ W L : ℕ, 1≤W → 1≤L → (M:ℝ)*W ≤ Real.sqrt ((W*L:ℕ):ℝ) →
      ∀ z ∈ bulk δ, ringSpectralPointProcessLaw bulkMeanDensityLimit W L z ∈ U ∧
        (M≤W → scaledBandSpectralPointProcessLaw (matrixLaw W L)
          (Real.sqrt ((W*L:ℕ):ℝ)) z ∈ V) := by
  obtain ⟨a,ha,h⟩ := poisson_uniform_sizes (δ:=δ) False
    (P:=fun W L z ↦ ringSpectralPointProcessLaw bulkMeanDensityLimit W L z ∈ U)
    (fun W L hw hl hr _ z hz ↦ (poisson_full_range hδ hδ' hw hl hr z hz).1.eventually hU)
  obtain ⟨b,_,h'⟩ := poisson_uniform_sizes (δ:=δ) True
    (P:=fun W L z ↦ scaledBandSpectralPointProcessLaw (matrixLaw W L)
      (Real.sqrt ((W*L:ℕ):ℝ)) z ∈ V)
    (fun W L hw hl hr hg z hz ↦ ((poisson_full_range hδ hδ' hw hl hr z hz).2
      (hg trivial)).eventually hV)
  refine ⟨max a b,ha.trans_le (le_max_left _ _),fun W L hw hl hs z hz ↦ ⟨?_,fun hg ↦ ?_⟩⟩
  · exact h W L hw hl (le_trans (by gcongr; exact le_max_left a b) hs) False.elim z hz
  · exact h' W L hw hl (le_trans (by gcongr; exact le_max_right a b) hs) (fun _ ↦ by omega) z hz

variable {I : Type} [Fintype I]
local notation "V" => I → ℕ

/-- One M simultaneously controls the Wasserstein distance and the
largest error in the probability of any count event. -/
theorem poisson_uniform_counts {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (hb : ∀ i,Bornology.IsBounded (B i))
    (hNull : ∀ i,volume (frontier (B i))=0) (hDis : ∀ i j,i≠j → volume (B i ∩ B j)=0)
    {ε : ℝ} (hε : 0<ε) :
    ∃ M : ℕ, 0<M ∧ ∀ W L : ℕ, 1≤W → 1≤L → (M:ℝ)*W ≤ Real.sqrt ((W*L:ℕ):ℝ) →
    ∀ z ∈ bulk δ,
    let N : ℝ := (W*L:ℕ)
    let μ := scaledBandWindowCountVectorLaw (matrixLaw W L)
      (Real.sqrt (N*bulkMeanDensityLimit W z)) z B
    let ν : Measure V := Measure.pi (fun i ↦ poissonMeasure (volume (B i)).toNNReal)
    let μ' := scaledBandWindowCountVectorLaw (matrixLaw W L) (Real.sqrt N) z B
    let ν' : Measure V := Measure.pi (fun i ↦ poissonMeasure
      ((Real.pi⁻¹).toNNReal*(volume (B i)).toNNReal))
    (countWassersteinOne μ ν < ENNReal.ofReal ε ∧ countTotalVariation μ ν < ENNReal.ofReal ε) ∧
    (M≤W → countWassersteinOne μ' ν' < ENNReal.ofReal ε ∧ countTotalVariation μ' ν' < ENNReal.ofReal ε) := by
  have he := ENNReal.ofReal_pos.mpr hε
  obtain ⟨a,ha,h⟩ := poisson_uniform_sizes (δ:=δ) False
    (P:=fun W L z ↦ countWassersteinOne (scaledBandWindowCountVectorLaw (matrixLaw W L)
      (Real.sqrt (((W*L:ℕ):ℝ)*bulkMeanDensityLimit W z)) z B)
      (Measure.pi (fun i ↦ poissonMeasure (volume (B i)).toNNReal)) < ENNReal.ofReal ε)
    (fun W L hw hl hr _ z hz ↦
      (poisson_count_wasserstein hδ hδ' hw hl hr hz hB hb hNull hDis).1.eventually_lt_const he)
  obtain ⟨b,_,h'⟩ := poisson_uniform_sizes (δ:=δ) True
    (P:=fun W L z ↦ countWassersteinOne (scaledBandWindowCountVectorLaw (matrixLaw W L)
      (Real.sqrt ((W*L:ℕ):ℝ)) z B) (Measure.pi (fun i ↦ poissonMeasure
        ((Real.pi⁻¹).toNNReal*(volume (B i)).toNNReal))) < ENNReal.ofReal ε)
    (fun W L hw hl hr hg z hz ↦ ((poisson_count_wasserstein hδ hδ' hw hl hr hz hB hb hNull hDis).2
      (hg trivial)).eventually_lt_const he)
  refine ⟨max a b,ha.trans_le (le_max_left _ _),?_⟩
  intro W L hw hl hs z hz N μ ν μ' ν'
  have h₁ := h W L hw hl (le_trans (by gcongr; exact le_max_left a b) hs) False.elim z hz
  refine ⟨⟨h₁,(countTotalVariation_le_wasserstein μ ν).trans_lt h₁⟩,fun hg ↦ ?_⟩
  have h₂ := h' W L hw hl (le_trans (by gcongr; exact le_max_right a b) hs) (fun _ ↦ by omega) z hz
  exact ⟨h₂,(countTotalVariation_le_wasserstein μ' ν').trans_lt h₂⟩

end NHBandPoisson

