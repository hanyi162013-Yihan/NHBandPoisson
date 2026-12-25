module

public import NHBandPoisson.CrossoverFrameWickBrownianPathProduct

/-! The Wick cubic variance depends on the rank and the limiting
bulk center, independently of the approximating sequence. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

namespace NHBandPoisson

def crossoverNormalizedFrameWickLaw (k L : ℕ) (q : ℝ) : ProbabilityMeasure ℝ :=
  (crossoverChannelGaussianProbability (GinibreHermitianComponent (k+1)) L).map
    (crossoverNormalizedFrameWickSum (k := k) (L := L) q (crossoverScalarARWeight q L) L)

theorem exists_tendsto_crossoverNormalizedFrameWickLaw (k : ℕ)
    {δ q₀ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (h₀ : 0 ≤ q₀) (h₀' : q₀ ≤ 1-δ)
    (q : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop, 0 ≤ q n ∧ q n ≤ 1-δ)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) :
    ∃ σ : ℝ≥0, Tendsto (fun n ↦ crossoverNormalizedFrameWickLaw k (L n) (q n))
      atTop (𝓝 (zeroMeanGaussianLaw σ)) := by
  obtain ⟨σ,h⟩ := exists_tendstoInDistribution_crossoverNormalizedFrameWickSum
    k hδ hδ' h₀ h₀' q hq hBulk L hL
  refine ⟨σ,?_⟩
  have h' := h.tendsto
  simp only [Measure.map_id] at h'
  exact h'.congr fun n ↦ ProbabilityMeasure.toMeasure_injective rfl

private def interleave {α : Type*} (f g : ℕ → α) (n : ℕ) : α :=
  if n%2=0 then f (n/2) else g (n/2)

private theorem eventually_interleave {α : Type*} {f g : ℕ → α} {p : α → Prop}
    (hf : ∀ᶠ n in atTop, p (f n)) (hg : ∀ᶠ n in atTop, p (g n)) :
    ∀ᶠ n in atTop, p (interleave f g n) := by
  have hHalf : Tendsto (fun n : ℕ ↦ n/2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro i
    exact eventually_atTop.mpr ⟨2*i,fun n hn ↦ by omega⟩
  filter_upwards [hHalf.eventually hf,hHalf.eventually hg] with n hn hn'
  unfold interleave
  split <;> assumption

private theorem tendsto_interleave {α : Type*} {F : Filter α} {f g : ℕ → α}
    (hf : Tendsto f atTop F) (hg : Tendsto g atTop F) : Tendsto (interleave f g) atTop F := by
  intro U hU
  exact eventually_interleave (hf.eventually hU) (hg.eventually hU)

theorem exists_crossoverNormalizedFrameWickCommonVariance (k : ℕ)
    {δ q₀ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (h₀ : 0 ≤ q₀) (h₀' : q₀ ≤ 1-δ) :
    ∃ σ : ℝ≥0, ∀ (q : ℕ → ℝ), Tendsto q atTop (𝓝 q₀) →
      (∀ᶠ n in atTop, 0 ≤ q n ∧ q n ≤ 1-δ) →
      ∀ (L : ℕ → ℕ), Tendsto L atTop atTop →
        Tendsto (fun n ↦ crossoverNormalizedFrameWickLaw k (L n) (q n))
          atTop (𝓝 (zeroMeanGaussianLaw σ)) := by
  let q' : ℕ → ℝ := fun _ ↦ q₀
  have hb : ∀ᶠ n in atTop, 0 ≤ q' n ∧ q' n ≤ 1-δ := Eventually.of_forall fun _ ↦ ⟨h₀,h₀'⟩
  obtain ⟨σ,hσ⟩ := exists_tendsto_crossoverNormalizedFrameWickLaw k hδ hδ' h₀ h₀'
    q' tendsto_const_nhds hb id tendsto_id
  refine ⟨σ,?_⟩
  intro q hq hBulk L hL
  let Q := interleave q' q
  let N := interleave id L
  have hBounds : ∀ᶠ n in atTop, 0 ≤ Q n ∧ Q n ≤ 1-δ :=
    eventually_interleave (f := q') (g := q) (p := fun a : ℝ ↦ 0 ≤ a ∧ a ≤ 1-δ) hb hBulk
  obtain ⟨v,hv⟩ := exists_tendsto_crossoverNormalizedFrameWickLaw k hδ hδ' h₀ h₀'
    Q (tendsto_interleave tendsto_const_nhds hq) hBounds
    N (tendsto_interleave tendsto_id hL)
  have hE : Tendsto (fun n : ℕ ↦ 2*n) atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    exact eventually_atTop.mpr ⟨j,fun n hn ↦ by omega⟩
  have hO : Tendsto (fun n : ℕ ↦ 2*n+1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    exact eventually_atTop.mpr ⟨j,fun n hn ↦ by omega⟩
  have hEven : Tendsto (fun n ↦ crossoverNormalizedFrameWickLaw k n q₀)
      atTop (𝓝 (zeroMeanGaussianLaw v)) := by
    refine (hv.comp hE).congr fun n ↦ ?_
    have h₁ : (2*n)%2=0 := by omega
    have h₂ : (2*n)/2=n := by omega
    simp only [Function.comp_apply,N,Q,interleave,h₁,h₂,ite_true,id_eq,q']
  have hV : zeroMeanGaussianLaw v = zeroMeanGaussianLaw σ := tendsto_nhds_unique hEven hσ
  rw [hV] at hv
  refine (hv.comp hO).congr fun n ↦ ?_
  have h₁ : (2*n+1)%2≠0 := by omega
  have h₂ : (2*n+1)/2=n := by omega
  simp only [Function.comp_apply,N,Q,interleave,h₁,h₂,ite_false]

theorem zeroMeanGaussianLaw_injective : Function.Injective zeroMeanGaussianLaw := by
  intro u v h
  have h' : gaussianReal 0 u = gaussianReal 0 v := congrArg ProbabilityMeasure.toMeasure h
  exact (gaussianReal_ext_iff.mp h').2

end NHBandPoisson
