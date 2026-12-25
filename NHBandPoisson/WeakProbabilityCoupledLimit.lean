module

public import NHBandPoisson.CauchyObservationInMeasure
public import NHBandPoisson.WeakProbabilityCouplingApproximation
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Pairwise weak limits of mesh couplings transfer the lattice
approximation bounds to the same continuum sample space. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 5200000 in
theorem exists_probabilityMeasure_map_limit_of_joint_coupled_approximants
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    {Z E : Type*} [MeasurableSpace Z] [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E] [Nonempty E]
    (ν : (n : ℕ)→ProbabilityMeasure (Ω n)) (P : ProbabilityMeasure Z)
    (X : (n : ℕ)→Ω n→E) (Y : ℕ→(n : ℕ)→Ω n→E) (F : ℕ→Z→E)
    (hX : ∀ n,Measurable (X n)) (hY : ∀ m n,Measurable (Y m n)) (hF : ∀ m,Measurable (F m))
    (hSingle : ∀ m,Tendsto (fun n ↦ (ν n).map (Y m n)) atTop (𝓝 (P.map (F m))))
    (hPair : ∀ m j,Tendsto (fun n ↦ (ν n).map (fun x ↦ (Y m n x,Y j n x))) atTop
      (𝓝 (P.map (fun x ↦ (F m x,F j x)))))
    (hApprox : ∀ ε>0,∀ η>0,∀ᶠ m in atTop,∀ᶠ n in atTop,
      (ν n:Measure (Ω n)).real {x | ε<dist (X n x) (Y m n x)}≤η) :
    ∃ G : Z→E,Measurable G ∧ TendstoInMeasure (P:Measure Z) F atTop G ∧
      Tendsto (fun n ↦ (ν n).map (X n)) atTop (𝓝 (P.map G)) := by
  have hCauchy (ε : ℝ) (hε : 0<ε) (η : ℝ) (hη : 0<η) :
      ∃ N,∀ m j : ℕ,N≤m→N≤j→(P:Measure Z).real {x | ε<dist (F m x) (F j x)}≤η := by
    let U : Set (E×E) := {v | ε<dist v.1 v.2}
    have hU : IsOpen U := isOpen_lt continuous_const (continuous_fst.dist continuous_snd)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hApprox (ε/2) (half_pos hε) (η/2) (half_pos hη))
    refine ⟨N,fun m j hm hj ↦ ?_⟩
    let Q (n : ℕ) := (ν n).map (fun x ↦ (Y m n x,Y j n x))
    let Q₀ := P.map (fun x ↦ (F m x,F j x))
    have hWeak : Tendsto Q atTop (𝓝 Q₀) := hPair m j
    have hUpper : ∀ᶠ n in atTop,(Q n:Measure (E×E)) U≤ENNReal.ofReal η := by
      filter_upwards [hN m hm,hN j hj] with n hn hn'
      rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply ((hY m n).prodMk (hY j n)) hU.measurableSet]
      let A := {x | (ε/2)<dist (X n x) (Y m n x)}
      let B := {x | (ε/2)<dist (X n x) (Y j n x)}
      have hIncl : (fun x ↦ (Y m n x,Y j n x)) ⁻¹' U⊆A∪B := by
        intro x hx
        by_contra h
        have hA : dist (X n x) (Y m n x)≤ε/2 := le_of_not_gt fun he ↦ h (Or.inl he)
        have hB : dist (X n x) (Y j n x)≤ε/2 := le_of_not_gt fun he ↦ h (Or.inr he)
        have ht := dist_triangle (Y m n x) (X n x) (Y j n x)
        rw [dist_comm (Y m n x) (X n x)] at ht
        change ε<dist (Y m n x) (Y j n x) at hx
        linarith only [ht,hx,hA,hB]
      rw [← ofReal_measureReal (measure_ne_top (ν n:Measure (Ω n)) _)]
      apply ENNReal.ofReal_le_ofReal
      exact ((measureReal_mono (μ:=(ν n:Measure (Ω n))) hIncl).trans
        (measureReal_union_le A B)).trans ((add_le_add hn hn').trans_eq (add_halves η))
    have hBound : (Q₀:Measure (E×E)) U≤ENNReal.ofReal η := by
      apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hWeak hU).trans
      apply Filter.liminf_le_of_le (by isBoundedDefault)
      intro b hb
      obtain ⟨n,hb',hCap⟩ := (hb.and hUpper).exists
      exact hb'.trans hCap
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply ((hF m).prodMk (hF j)) hU.measurableSet] at hBound
    have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound
    rwa [ENNReal.toReal_ofReal hη.le] at hReal
  obtain ⟨G,hG,hT⟩ := exists_tendstoInMeasure_of_cauchy_distance_tails (P:Measure Z) F hF hCauchy
  have hLaw : Tendsto (fun m ↦ P.map (F m)) atTop (𝓝 (P.map G)) :=
    (hT.tendstoInDistribution fun m ↦ (hF m).aemeasurable).tendsto
  exact ⟨G,hG,hT,tendsto_probabilityMeasure_map_of_coupled_approximants ν hX hY hLaw hSingle hApprox⟩

end NHBandPoisson
