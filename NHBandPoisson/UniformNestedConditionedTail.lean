module

public import NHBandPoisson.ConditionedObservationNestedEvent
public import NHBandPoisson.UniformRealDistributionConvergence

/-! Pointwise conditional tail convergence becomes uniform over all
conditioning thresholds bounded above, provided the upper event has positive limit. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 2200000 in
theorem eventually_uniform_conditionedObservation_tail_of_upper_level
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {X F : ∀ n, Ω n → ℝ} (hX : ∀ n, Measurable (X n)) (hF : ∀ n, Measurable (F n))
    {P : ProbabilityMeasure ℝ}
    (hWeak : Tendsto (fun n ↦ observationLaw (μ n) (hX n)) l (𝓝 P))
    (hNull : ∀ a, (P:Measure ℝ) {a} = 0) {G : ℝ → ℝ}
    (hPoint : ∀ a : ℝ, TendstoUniformly (fun n t ↦
      (conditionedObservationLaw (μ n) (hF n) {p | a < X n p}:Measure ℝ).real (Ioi t)) G l)
    {A : ℝ} (hA : 0 < (P:Measure ℝ).real (Ioi A)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ a ≤ A, ∀ t : ℝ,
      |(conditionedObservationLaw (μ n) (hF n) {p | a < X n p}:Measure ℝ).real (Ioi t)-G t| < ε := by
  let p (a : ℝ) := (P:Measure ℝ).real (Ioi a)
  let E (n : ι) (a : ℝ) := {x : Ω n | a < X n x}
  let R (n : ι) (a : ℝ) := (μ n).real (E n a)
  let Q (n : ι) (a t : ℝ) := (conditionedObservationLaw (μ n) (hF n) (E n a):Measure ℝ).real (Ioi t)
  let d := p A/2
  let η := min d (ε*d/8)
  have hd : 0 < d := half_pos hA
  have hη : 0 < η := lt_min hd (by positivity)
  have hηd : η ≤ d := min_le_left _ _
  have hηε : η ≤ ε*d/8 := min_le_right _ _
  have hE (n : ι) (a : ℝ) : MeasurableSet (E n a) := hX n measurableSet_Ioi
  have hNest (n : ι) {a b : ℝ} (hab : a ≤ b) : E n b ⊆ E n a :=
    fun _ hx ↦ hab.trans_lt hx
  have hU : TendstoUniformly R p l := by
    have h := tendstoUniformly_measureReal_Ioi_of_tendsto_of_singletons_null hWeak hNull
    have he (n : ι) (a : ℝ) : (observationLaw (μ n) (hX n):Measure ℝ).real (Ioi a) = R n a := by
      change ((μ n).map (X n)).real (Ioi a) = _
      rw [map_measureReal_apply (hX n) measurableSet_Ioi]
      rfl
    simpa only [he,p] using h
  let S := p '' Iic A
  have hSub : S ⊆ Icc (0:ℝ) 1 := by
    rintro _ ⟨a,_,rfl⟩
    exact ⟨ENNReal.toReal_nonneg,(measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
  obtain ⟨U,hUS,hUf,hCover⟩ :=
    Metric.finite_approx_of_totallyBounded (isCompact_Icc.totallyBounded.subset hSub) η hη
  have hRep (u : U) : ∃ b : ℝ, b ≤ A ∧ p b = u := hUS u.property
  choose b hb hb' using hRep
  have hGrid : ∀ᶠ n in l, ∀ u : U, ∀ t, |Q n (b u) t-G t| < ε/2 := by
    letI : Finite U := hUf.to_subtype
    apply Filter.eventually_all.mpr
    intro u
    filter_upwards [Metric.tendstoUniformly_iff.mp (hPoint (b u)) _ (half_pos hε)] with n hn t
    simpa only [Real.dist_eq,abs_sub_comm] using hn t
  have hMass : ∀ᶠ n in l, ∀ a, |R n a-p a| < η := by
    filter_upwards [Metric.tendstoUniformly_iff.mp hU η hη] with n hn a
    simpa only [Real.dist_eq,abs_sub_comm] using hn a
  filter_upwards [hGrid,hMass] with n hn hMass a ha t
  have hPos (x : ℝ) (hx : x ≤ A) : d < R n x := by
    have h := (abs_lt.mp (hMass A)).1
    have hAt : d < R n A := by unfold d at *; linarith
    exact hAt.trans_le (measureReal_mono (hNest n hx))
  obtain ⟨u,hu,hau⟩ := mem_iUnion₂.mp (hCover (mem_image_of_mem p ha))
  let u' : U := ⟨u,hu⟩
  have hab : |p a-p (b u')| < η := by
    have hh := Metric.mem_ball.mp hau
    rw [hb' u']
    simpa only [Real.dist_eq] using hh
  have hRel : |R n a-R n (b u')| < (ε/2)*d := by
    have h₁ := hMass a
    have h₂ := hMass (b u')
    rw [abs_sub_comm] at h₂
    have h := add_lt_add h₁ (add_lt_add hab h₂)
    have ht := (abs_sub_le (R n a) (p a) (R n (b u'))).trans
      (add_le_add le_rfl (abs_sub_le (p a) (p (b u')) (R n (b u'))))
    exact ht.trans_lt (h.trans_le (by linarith))
  have hB {x y : ℝ} (hxy : x ≤ y) (hx : x ≤ A) (hy : y ≤ A)
      (h : |R n x-R n y| < (ε/2)*d) : |Q n x t-Q n y t| < ε/2 := by
    refine (abs_conditionedObservationLaw_real_sub_le_sdiff
      (μ n) (hF n) (hE n y) (hE n x) (hNest n hxy) (hd.trans (hPos y hy)) measurableSet_Ioi).trans_lt ?_
    apply (div_lt_iff₀ (hd.trans (hPos x hx))).mpr
    rw [measureReal_sdiff (hNest n hxy) (hE n y)]
    change R n x-R n y < (ε/2)*R n x
    exact ((le_abs_self _).trans_lt h).trans_le
      (mul_le_mul_of_nonneg_left (hPos x hx).le (half_pos hε).le)
  have he : |Q n a t-Q n (b u') t| < ε/2 := by
    rcases le_total a (b u') with h | h
    · exact hB h ha (hb u') hRel
    · rw [abs_sub_comm]
      exact hB h (hb u') ha (by rwa [abs_sub_comm])
  exact (abs_sub_le (Q n a t) (Q n (b u') t) (G t)).trans_lt
    ((add_lt_add he (hn u' t)).trans_eq (by ring))

end NHBandPoisson
