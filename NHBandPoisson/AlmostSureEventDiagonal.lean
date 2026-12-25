module

public import NHBandPoisson.FullSequenceLabelCoupling
public import NHBandPoisson.DiscreteObservationMismatch
public import NHBandPoisson.PoissonSwitchFourthPowerConcentration

/-! Eventually exact agreement at each fixed stage gives eventual
agreement on the same coupling at a slowly increasing stage. -/

@[expose] public section

open Function Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem exists_ae_eventually_event_diagonal_of_ae_eventually
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (E : ℕ → ℕ → Set Ω) (hE : ∀ k n, MeasurableSet (E k n))
    (h : ∀ k, ∀ᵐ p ∂μ, ∀ᶠ n in atTop, p ∉ E k n)
    {Q : ℕ → ℕ → Prop} (hQ : ∀ k, ∀ᶠ n in atTop, Q k n) :
    ∃ d : ℕ → ℕ, Tendsto d atTop atTop ∧ (∀ᶠ n in atTop, Q (d n) n) ∧
      ∀ᵐ p ∂μ, ∀ᶠ n in atTop, p ∉ E (d n) n := by
  let T (k m : ℕ) := ⋃ n : ℕ, ⋃ _ : m ≤ n, E k n
  have hT (k m : ℕ) : MeasurableSet (T k m) :=
    MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hE k n
  have hTail (k : ℕ) : Tendsto (fun m ↦ μ.real (T k m)) atTop (𝓝 0) := by
    apply tendsto_measureReal_zero_of_ae_eventually_notMem μ (hT k)
    filter_upwards [h k] with p hp
    obtain ⟨N,hN⟩ := eventually_atTop.mp hp
    refine eventually_atTop.mpr ⟨N,fun m hm he ↦ ?_⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp he
    obtain ⟨hmn,hpn⟩ := mem_iUnion.mp hn
    exact hN n (hm.trans hmn) hpn
  have hSmall (k : ℕ) : ∃ m, μ.real (T k m) < ((1:ℝ)/2)^k :=
    ((hTail k).eventually (gt_mem_nhds (by positivity))).exists
  choose b hb using hSmall
  obtain ⟨d,hD,hB⟩ := exists_tendsto_diagonal
    (Q := fun k n ↦ b k ≤ n ∧ Q k n) (fun k ↦ (eventually_ge_atTop (b k)).and (hQ k))
  have hGood : ∀ᵐ p ∂μ, ∀ᶠ k in atTop, p ∉ T k (b k) :=
    ae_eventually_notMem_of_summable_measureReal_bound μ summable_geometric_two
      (Eventually.of_forall fun k ↦ (hb k).le)
  refine ⟨d,hD,hB.mono (fun _ hn ↦ hn.2),?_⟩
  filter_upwards [hGood] with p hp
  filter_upwards [hD.eventually hp,hB] with n hn hn'
  exact fun he ↦ hn (mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨hn'.1,he⟩⟩)

end NHBandPoisson
