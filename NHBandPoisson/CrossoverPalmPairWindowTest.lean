module

public import NHBandPoisson.CrossoverRankOnePalmPairDensity
public import NHBandPoisson.RingSpectralFactorialIntensity

/-! Off-diagonal tests of the second spectral intensity can be evaluated
as double sums and then through the finite reduced Palm formula. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Function
open scoped ENNReal Topology

namespace NHBandPoisson

theorem eventually_forall_closedBall_of_moving_center {X : Type*} [PseudoMetricSpace X]
    (x : X) (r : ℕ→ℝ) (hr : ∀ n,0≤r n) (hR : Tendsto r atTop (𝓝 0))
    (P : ℕ→X→Prop)
    (h : ∀ y : ℕ→X,Tendsto y atTop (𝓝 x) → ∀ᶠ n in atTop,P n (y n)) :
    ∀ᶠ n in atTop,∀ y∈Metric.closedBall x (r n),P n y := by
  classical
  let B n := ∃ y∈Metric.closedBall x (r n),¬ P n y
  let y n := if hb : B n then Classical.choose hb else x
  have hDist (n : ℕ) : dist (y n) x≤r n := by
    by_cases hb : B n
    · exact Metric.mem_closedBall.mp (by simpa only [y,dite_eq_left hb] using (Classical.choose_spec hb).1)
    · simpa only [y,dite_eq_right hb,dist_self] using hr n
  have hT : Tendsto y atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) hDist hR)
  filter_upwards [h y hT] with n hn z hz
  by_contra hp
  have hb : B n := ⟨z,hz,hp⟩
  exact (Classical.choose_spec hb).2 (by simpa only [y,dite_eq_left hb] using hn)

private def finTwoEmbeddingEquivDistinctPair (I : Type*) : (Fin 2 ↪ I)≃{p : I × I // p.1≠p.2} where
  toFun e := ⟨(e 0,e 1),e.injective.ne (by decide)⟩
  invFun p := ⟨![p.val.1,p.val.2],by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [p.property,Ne.symm p.property]⟩
  left_inv e := by ext i; fin_cases i <;> rfl
  right_inv p := by rfl

theorem sum_finTwoEmbedding_of_zero_diagonal {I V : Type*} [Fintype I] [AddCommMonoid V]
    (f : I→I→V) (h : ∀ i,f i i=0) :
    (∑ e : Fin 2 ↪ I,f (e 0) (e 1))=∑ i : I,∑ j : I,f i j := by
  classical
  calc
    _ = ∑ p : {p : I × I // p.1≠p.2},f p.val.1 p.val.2 :=
      (finTwoEmbeddingEquivDistinctPair I).sum_comp _
    _ = ∑ p ∈ (Finset.univ : Finset (I × I)).filter (fun p ↦ p.1≠p.2),f p.1 p.2 :=
      (Finset.sum_subtype (Finset.univ.filter (fun p : I × I ↦ p.1≠p.2))
        (fun p ↦ Finset.mem_filter_univ p) (fun p : I × I ↦ f p.1 p.2)).symm
    _ = ∑ p : I × I,f p.1 p.2 := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p _ hp
      have he : p.1=p.2 := by simpa only [Finset.mem_filter_univ,not_not] using hp
      rw [he,h]
    _ = _ := Fintype.sum_prod_type _

theorem lintegral_bandSpectralFactorialIntensity_pair_of_zero_diagonal {W L : ℕ}
    (μ : Measure (BandMatrix W L)) (s : ℝ) (a : ℂ)
    {f : ℂ × ℂ→ℝ≥0∞} (hf : Measurable f) (hZero : ∀ z,f (z,z)=0) :
    (∫⁻ x : Fin 2→ℂ,f (x 0,x 1) ∂bandSpectralFactorialIntensity μ 2 s a) =
      ∫⁻ A,∑ i : BandEigenvalueIndex W L,∑ j : BandEigenvalueIndex W L,
        f ((s:ℂ)*(orderedEigenvalues A i-a),(s:ℂ)*(orderedEigenvalues A j-a)) ∂μ := by
  let h (x : Fin 2→ℂ) := f (x 0,x 1)
  have hh : Measurable h := hf.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
  change (∫⁻ x,h x ∂bandSpectralFactorialIntensity μ 2 s a)=_
  rw [lintegral_bandSpectralFactorialIntensity μ s a hh]
  apply lintegral_congr
  intro A
  let Y (i : BandEigenvalueIndex W L) := (s:ℂ)*(orderedEigenvalues A i-a)
  exact sum_finTwoEmbedding_of_zero_diagonal (fun i j ↦ f (Y i,Y j)) (fun i ↦ hZero (Y i))

end NHBandPoisson
