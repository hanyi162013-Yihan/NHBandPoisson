module

public import NHBandPoisson.PoissonSwitchFourthPowerConcentration
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! A sequence of coupled observations with vanishing pairwise
distance tails converges in probability on its original sample space. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem exists_tendstoInMeasure_of_cauchy_distance_tails
    {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [Nonempty E]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : ℕ→Ω→E) (hF : ∀ n,Measurable (F n))
    (hTail : ∀ ε>0,∀ η>0,∃ N,∀ m n : ℕ,N≤m→N≤n→μ.real {x | ε<dist (F m x) (F n x)}≤η) :
    ∃ G : Ω→E,Measurable G ∧ TendstoInMeasure μ F atTop G := by
  let r (j : ℕ) := ((1:ℝ)/2)^j
  have hr (j : ℕ) : 0<r j := by unfold r; positivity
  have hs : Summable r := summable_geometric_two
  choose N hN using fun j ↦ hTail (r j) (hr j) (r j) (hr j)
  let a (j : ℕ) := max j (max (N j) (N (j-1)))
  let B (j : ℕ) : Set Ω := {x | r j<dist (F (a j) x) (F (a (j+1)) x)}
  have hB : ∀ j,μ.real (B j)≤r j := by
    intro j
    apply hN j
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · have h : N j≤a (j+1) :=
        (le_max_right (N (j+1)) (N j)).trans (le_max_right _ _)
      exact h
  have hAlmost : ∀ᵐ x ∂μ,∀ᶠ j in atTop,x∉B j :=
    ae_eventually_notMem_of_summable_measureReal_bound μ hs (Eventually.of_forall hB)
  let L (x : Ω) := limUnder atTop (fun j ↦ F (a j) x)
  have hLimit : ∀ᵐ x ∂μ,Tendsto (fun j ↦ F (a j) x) atTop (𝓝 (L x)) := by
    filter_upwards [hAlmost] with x hx
    obtain ⟨n,hn⟩ := eventually_atTop.mp hx
    have hC : CauchySeq (fun i ↦ F (a (i+n)) x) := by
      apply cauchySeq_of_dist_le_of_summable (fun i ↦ r (i+n))
      · intro i
        have hi : ¬r (i+n)<dist (F (a (i+n)) x) (F (a (i+n+1)) x) :=
          hn (i+n) (Nat.le_add_left n i)
        simpa only [Nat.succ_eq_add_one,Nat.add_right_comm] using le_of_not_gt hi
      · exact (summable_nat_add_iff n).2 hs
    obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hC
    have hFull : Tendsto (fun j ↦ F (a j) x) atTop (𝓝 z) :=
      (tendsto_add_atTop_iff_nat n).mp hz
    exact tendsto_nhds_limUnder ⟨z,hFull⟩
  have hLM : AEMeasurable L μ :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun j ↦ (hF (a j)).aemeasurable) hLimit
  let G := hLM.mk L
  have hG : Measurable G := hLM.measurable_mk
  have hGlim : ∀ᵐ x ∂μ,Tendsto (fun j ↦ F (a j) x) atTop (𝓝 (G x)) := by
    filter_upwards [hLimit,hLM.ae_eq_mk] with x hx he
    change Tendsto (fun j ↦ F (a j) x) atTop (𝓝 (hLM.mk L x))
    rw [← he]
    exact hx
  have hSub : TendstoInMeasure μ (fun j ↦ F (a j)) atTop G :=
    tendstoInMeasure_of_tendsto_ae (fun j ↦ (hF (a j)).aestronglyMeasurable) hGlim
  refine ⟨G,hG,tendstoInMeasure_iff_measureReal_dist.mpr ?_⟩
  intro ε hε
  apply tendsto_order.mpr
  constructor
  · exact fun b hb ↦ Eventually.of_forall fun _ ↦ hb.trans_le measureReal_nonneg
  · intro η hη
    let e := ε/3
    have he : 0<e := by unfold e; positivity
    obtain ⟨n,hn⟩ := hTail e he (η/2) (half_pos hη)
    have hSub' := tendstoInMeasure_iff_measureReal_dist.mp hSub e he
    obtain ⟨j,hj,hj'⟩ := ((eventually_ge_atTop n).and
      (hSub'.eventually_lt_const (half_pos hη))).exists
    have ha : n≤a j := hj.trans (le_max_left _ _)
    filter_upwards [eventually_ge_atTop n] with i hi
    let A := {x | e<dist (F i x) (F (a j) x)}
    let B := {x | e≤dist (F (a j) x) (G x)}
    have hIncl : {x | ε≤dist (F i x) (G x)}⊆A∪B := by
      intro x hx
      by_contra h
      have hA : dist (F i x) (F (a j) x)≤e :=
        le_of_not_gt fun h' ↦ h (Or.inl h')
      have hB : dist (F (a j) x) (G x)<e :=
        lt_of_not_ge fun h' ↦ h (Or.inr h')
      have ht := dist_triangle (F i x) (F (a j) x) (G x)
      change ε≤dist (F i x) (G x) at hx
      unfold e at hA hB
      linarith only [hx,ht,hA,hB,hε]
    have h := (measureReal_mono (μ:=μ) hIncl).trans (measureReal_union_le A B)
    exact h.trans_lt ((add_lt_add_of_le_of_lt (hn i (a j) hi ha) hj').trans_eq (add_halves η))

end NHBandPoisson
