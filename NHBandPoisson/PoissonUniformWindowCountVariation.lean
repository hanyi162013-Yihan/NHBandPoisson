module

public import NHBandPoisson.PoissonWindowCountVariation

/-! Total variation convergence of the count vector is uniform in the
bulk center as well as the event in the count space. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem tendstoUniformlyOn_events_of_all_centers {X : Type*}
    {A : ℕ→ℂ→X→ℝ} {u : X→ℝ} {K : Set ℂ} (hK : K.Nonempty)
    (h : ∀ z : ℕ→ℂ, (∀ n,z n∈K) → TendstoUniformly (fun n x ↦ A n (z n) x) u atTop) :
    TendstoUniformlyOn (fun n (p : ℂ × X) ↦ A n p.1 p.2) (fun p ↦ u p.2) atTop (K×ˢuniv) := by
  classical
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let Q (n : ℕ) (w : ℂ) := ∃ x,ε≤dist (u x) (A n w x)
  let z (n : ℕ) := if hBad : ∃ w∈K,Q n w then hBad.choose else hK.some
  have hz (n : ℕ) : z n∈K := by
    unfold z
    split_ifs with hBad
    · exact hBad.choose_spec.1
    · exact hK.some_mem
  filter_upwards [Metric.tendstoUniformly_iff.mp (h z hz) ε hε] with n hn p hp
  by_contra! hBad
  have hPick : ∃ w∈K,Q n w := ⟨p.1,hp.1,p.2,hBad⟩
  have hQ : Q n (z n) := by
    unfold z
    rw [dite_eq_left hPick]
    exact hPick.choose_spec.2
  obtain ⟨x,hx⟩ := hQ
  exact (not_lt_of_ge hx) (hn x)

/-- Uniform bulk convergence in total variation for the vector of
counts in finitely many compact windows with area-null frontiers
and pairwise area-null intersections. -/
def BulkPoissonWindowCountVariationLimit
    (M : ∀ W L : ℕ,Measure (BandMatrix W L)) (ν : ℕ→ℂ→ℝ) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ (W L : ℕ→ℕ),
    (∀ n,1≤W n) → (∀ n,4≤L n) →
    Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ (W n:ℝ)*Real.log (((W n*L n:ℕ):ℝ))^(3/2:ℝ)/
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0) →
    ∀ (r : ℕ) (B : Fin r→Set ℂ),
      (∀ i,IsCompact (B i)) → (∀ i,volume (frontier (B i))=0) →
      (∀ i j,i≠j → volume (B i∩B j)=0) →
      TendstoUniformlyOn (fun n (p : ℂ × Set (Fin r→ℕ)) ↦
        (scaledBandWindowCountVectorLaw (M (W n) (L n))
          (Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) p.1)) p.1 B).real p.2)
        (fun p ↦ (planarPoissonWindowCountVectorLaw B).real p.2) atTop (bulk δ×ˢuniv)

private theorem bulkPoissonWindowCountVariation_of_all_pointProcesses
    (M : ∀ W L : ℕ,Measure (BandMatrix W L)) [∀ W L,IsProbabilityMeasure (M W L)]
    {ν : ℕ→ℂ→ℝ}
    (h : ∀ δ : ℝ,0<δ → δ<1 → ∀ (W L : ℕ→ℕ) (z : ℕ→ℂ),
      (∀ n,1≤W n) → (∀ n,4≤L n) → (∀ n,z n∈bulk δ) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ (W n:ℝ)*Real.log (((W n*L n:ℕ):ℝ))^(3/2:ℝ)/
        Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0) →
      Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (M (W n) (L n))
        (Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) (z n))) (z n)) atTop (𝓝 unitPlanarPoissonLaw)) :
    BulkPoissonWindowCountVariationLimit M ν := by
  intro δ hδ hδ' W L hW hL hN hScale r B hB hNull hDis
  have hK : (bulk δ).Nonempty := ⟨0,by
    change ‖(0:ℂ)‖^2≤1-δ
    simpa using sub_nonneg.mpr hδ'.le⟩
  refine tendstoUniformlyOn_events_of_all_centers
    (A:=fun n w (S : Set (Fin r→ℕ)) ↦
      (scaledBandWindowCountVectorLaw (M (W n) (L n))
        (Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) w)) w B).real S)
    (u:=fun S ↦ (planarPoissonWindowCountVectorLaw B).real S) hK ?_
  intro z hz
  exact tendstoUniformly_scaledBandWindowCountVectorLaw (fun n ↦ M (W n) (L n)) _ z
    (h δ hδ hδ' W L z hW hL hz hN hScale) hB hNull hDis

theorem bulkPoissonWindowCountVariation_of_pointProcess {ν : ℕ→ℂ→ℝ}
    (h : BulkPoissonPointProcessLimit ν) : BulkPoissonWindowCountVariationLimit matrixLaw ν :=
  bulkPoissonWindowCountVariation_of_all_pointProcesses matrixLaw h

theorem openBulkPoissonWindowCountVariation_of_pointProcess {ν : ℕ→ℂ→ℝ}
    (h : OpenChainPoissonLimit ν) : BulkPoissonWindowCountVariationLimit openMatrixLaw ν :=
  bulkPoissonWindowCountVariation_of_all_pointProcesses openMatrixLaw
    (fun δ hδ hδ' W L z hW hL hz hN hScale ↦ (h δ hδ hδ' W L hW hL hN hScale).2 z hz)

end NHBandPoisson
