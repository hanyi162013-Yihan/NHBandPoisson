module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import NHBandPoisson.CompactRandomTestConvergence

/-! On compact sets of probability measures, finitely many bounded
Lipschitz tests detect every error above a fixed Prokhorov distance. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped BigOperators NNReal Topology BoundedContinuousFunction

namespace NHBandPoisson

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SeparableSpace Y]

omit [SeparableSpace Y] in
theorem exists_boundedLipschitz_integral_ne_of_probabilityMeasure_ne
    {P Q : ProbabilityMeasure Y} (h : P ≠ Q) :
    ∃ H : Y →ᵇ ℝ, (∃ K : ℝ≥0, LipschitzWith K H) ∧
      (∫ x, H x ∂(P : Measure Y)) ≠ ∫ x, H x ∂(Q : Measure Y) := by
  by_contra! hSep
  have ht : Tendsto (fun _ : ℕ ↦ P) atTop (𝓝 Q) := by
    apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
    intro H hB hL
    obtain ⟨K,hK⟩ := hL
    let G : Y →ᵇ ℝ := ⟨⟨H,hK.continuous⟩,hB⟩
    have he := hSep G ⟨K,hK⟩
    change (∫ x, H x ∂(P : Measure Y)) = ∫ x, H x ∂(Q : Measure Y) at he
    rw [← he]
    exact tendsto_const_nhds
  exact h (tendsto_nhds_unique tendsto_const_nhds ht)

set_option maxHeartbeats 2500000 in
theorem continuous_levyProkhorovDist_probabilityMeasure :
    Continuous (fun p : ProbabilityMeasure Y × ProbabilityMeasure Y ↦
      levyProkhorovDist (p.1 : Measure Y) (p.2 : Measure Y)) := by
  let E := LevyProkhorov.probabilityMeasureHomeomorph (Ω := Y)
  change Continuous (fun p : ProbabilityMeasure Y × ProbabilityMeasure Y ↦ dist (E p.1) (E p.2))
  exact (E.continuous.comp continuous_fst).dist (E.continuous.comp continuous_snd)

set_option maxHeartbeats 10200000 in
theorem tendsto_measureReal_levyProkhorovDist_gt_of_tight_test_differences
    {X : Type*} [MeasurableSpace X] (P : ℕ → Measure X) [∀ n, IsProbabilityMeasure (P n)]
    (F G : ℕ → X → ProbabilityMeasure Y)
    (hF : ∀ η > (0:ℝ), ∃ K : Set (ProbabilityMeasure Y), IsCompact K ∧
      ∀ᶠ n in atTop, (P n).real {x | F n x ∉ K} ≤ η)
    (hG : ∀ η > (0:ℝ), ∃ K : Set (ProbabilityMeasure Y), IsCompact K ∧
      ∀ᶠ n in atTop, (P n).real {x | G n x ∉ K} ≤ η)
    (hTest : ∀ (H : Y →ᵇ ℝ) {K : ℝ≥0}, LipschitzWith K H → ∀ a > (0:ℝ),
      Tendsto (fun n ↦ (P n).real {x | a < |(∫ y, H y ∂(F n x : Measure Y))-
        (∫ y, H y ∂(G n x : Measure Y))|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {x | ε < levyProkhorovDist (F n x : Measure Y) (G n x : Measure Y)})
      atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun _ ↦ hb.trans_le measureReal_nonneg
  · intro η hη
    obtain ⟨A,hA,hAOut⟩ := hF (η/4) (by positivity)
    obtain ⟨B,hB,hBOut⟩ := hG (η/4) (by positivity)
    let D (p : ProbabilityMeasure Y × ProbabilityMeasure Y) :=
      levyProkhorovDist (p.1 : Measure Y) (p.2 : Measure Y)
    let S := (A ×ˢ B) ∩ {p | ε ≤ D p}
    have hS : IsCompact S := (hA.prod hB).inter_right
      (isClosed_le continuous_const continuous_levyProkhorovDist_probabilityMeasure)
    have hSep (p : S) : ∃ H : Y →ᵇ ℝ, ∃ K : ℝ≥0, LipschitzWith K H ∧
        (∫ x, H x ∂(p.val.1 : Measure Y)) ≠ ∫ x, H x ∂(p.val.2 : Measure Y) := by
      have hDiff : p.val.1 ≠ p.val.2 := by
        intro he
        have hp : ε ≤ D p.val := p.property.2
        change ε ≤ levyProkhorovDist _ _ at hp
        rw [he,levyProkhorovDist_self] at hp
        exact hε.not_ge hp
      obtain ⟨H,⟨K,hK⟩,ht⟩ := exists_boundedLipschitz_integral_ne_of_probabilityMeasure_ne hDiff
      exact ⟨H,K,hK,ht⟩
    choose H K hLip hGap using hSep
    let T (p : S) (q : ProbabilityMeasure Y × ProbabilityMeasure Y) :=
      (∫ y, H p y ∂(q.1 : Measure Y))-(∫ y, H p y ∂(q.2 : Measure Y))
    let c (p : S) := |T p p.val|/2
    have hc (p : S) : 0 < c p := half_pos (abs_pos.mpr (sub_ne_zero.mpr (hGap p)))
    let U (p : S) := {q | c p < |T p q|}
    have hU (p : S) : IsOpen (U p) := by
      have h : Continuous (fun Q : ProbabilityMeasure Y ↦ ∫ y, H p y ∂(Q : Measure Y)) :=
        ProbabilityMeasure.continuous_integral_boundedContinuousFunction (H p)
      exact isOpen_lt continuous_const ((h.comp continuous_fst).sub (h.comp continuous_snd)).abs
    have hCover : S ⊆ ⋃ p : S, U p := by
      intro p hp
      have h : 0 < |T ⟨p,hp⟩ p| := abs_pos.mpr (sub_ne_zero.mpr (hGap ⟨p,hp⟩))
      exact mem_iUnion.mpr ⟨⟨p,hp⟩,half_lt_self h⟩
    obtain ⟨J,hJ⟩ := hS.elim_finite_subcover U hU hCover
    let ζ := η/(4*(J.card+1))
    have hζ : 0 < ζ := by dsimp [ζ]; positivity
    let W (n : ℕ) (j : J) : Set X := {x | c j.val < |T j.val (F n x,G n x)|}
    have hSmall : ∀ᶠ n in atTop, ∀ j : J, (P n).real (W n j) ≤ ζ := by
      rw [eventually_all]
      intro j
      exact (hTest (H j.val) (hLip j.val) (c j.val) (hc j.val)).eventually_le_const hζ
    filter_upwards [hAOut,hBOut,hSmall] with n hn₁ hn₂ hn₃
    have hSub : {x | ε < D (F n x,G n x)} ⊆
        ({x | F n x ∉ A} ∪ {x | G n x ∉ B}) ∪ ⋃ j : J, W n j := by
      intro x hx
      by_contra h
      have hAx : F n x ∈ A := by by_contra hA'; exact h (Or.inl (Or.inl hA'))
      have hBx : G n x ∈ B := by by_contra hB'; exact h (Or.inl (Or.inr hB'))
      have hP : (F n x,G n x) ∈ S := ⟨⟨hAx,hBx⟩,(show ε < D (F n x,G n x) from hx).le⟩
      obtain ⟨j,h'⟩ := mem_iUnion.mp (hJ hP)
      obtain ⟨hj,hMem⟩ := mem_iUnion.mp h'
      exact h (Or.inr (mem_iUnion.mpr ⟨⟨j,hj⟩,hMem⟩))
    have hTestSum : (P n).real (⋃ j : J, W n j) ≤ η/4 := by
      refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun j _ ↦ hn₃ j).trans ?_)
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
      unfold ζ
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity : 0 < 4*((J.card:ℝ)+1))).mpr
      linarith only [hη]
    refine ((measureReal_mono hSub).trans (measureReal_union_le _ _)).trans_lt ?_
    have hBound := (measureReal_union_le (μ := P n) {x | F n x ∉ A} {x | G n x ∉ B}).trans
      (add_le_add hn₁ hn₂)
    linarith only [hBound,hTestSum,hη]

end NHBandPoisson
