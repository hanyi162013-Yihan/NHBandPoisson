module

public import NHBandPoisson.PhysicalMaximizerRectangleCount
public import NHBandPoisson.PhysicalBarycenterZeroAreaCounts

/-! Counts from the two physical location readouts are exactly equal
with probability tending to one on finite families of rectangles. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric Set
open scoped Topology ENNReal Matrix

namespace NHBandPoisson

universe u

def BulkPeriodicMaximizerBarycenterRectangleAgreement : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
      ∀ B : Set ℂ,MeasurableSet B → Bornology.IsBounded B →
        ∀ (I : Type u) [Fintype I],∀ (b : I→Bool) (S : I→Set ℂ) (T : I→Set ℝ),
          (∀ i,uniformBlockLocationLaw (frontier (T i))=0) →
          let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
          let D i := barycenterRectangle (b i) (S i) (T i)
          Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real {A |
            (fun i ↦ periodicMaximizerCount (s n) (z n) B (D i) A)≠
              (fun i ↦ periodicBarycenterCount (s n) (z n) B (D i) A)}) atTop (𝓝 0)

set_option maxHeartbeats 2700000 in
theorem bulkPeriodicMaximizerBarycenterRectangleAgreement_of_counts
    (hMax : BulkPeriodicEigenvectorMaximizersAgree)
    (hCounts : BulkPeriodicBarycenterCountVariationLimit.{u})
    (hMean : UnfoldedWindowMeanLimit matrixLaw bulkMeanDensityLimit) :
    BulkPeriodicMaximizerBarycenterRectangleAgreement.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale z hz B hB hBb I _ b S T hT s D
  apply Metric.tendsto_nhds.mpr
  intro η hη
  let μ n := matrixLaw (W n) (L n)
  let Q := (boundedWindowBarycenterPoissonSampleLaw B hBb:Measure (PoissonIIDSample (ℂ×ℝ)))
  let V := (volume : Measure ℂ).real B
  have hV : 0≤V := measureReal_nonneg
  let τ := η/(8*(V+1)*((Fintype.card I:ℝ)+1))
  have hτ : 0<τ := by unfold τ; positivity
  choose r hr hSmall hNull using fun i ↦ exists_blockLocationBoundaryStrip (hT i) hτ
  let U i := thickening (r i) (frontier (T i))
  let J i := barycenterRectangle (b i) univ (U i)
  have hJ (i : I) : MeasurableSet (J i) :=
    measurableSet_barycenterRectangle (b i) MeasurableSet.univ isOpen_thickening.measurableSet
  let CC (k : I→ℕ) := ∃ i,k i≠0
  let X n (A : BandMatrix (W n) (L n)) (i : I) := periodicBarycenterCount (s n) (z n) B (J i) A
  let Y (p : PoissonIIDSample (ℂ×ℝ)) (i : I) := barycenterPoissonCount (J i) p
  have hX n : Measurable (X n) := Measurable.of_eval (fun i ↦ measurable_periodicBarycenterCount (s n) (z n) hB (hJ i))
  have hY : Measurable Y := Measurable.of_eval (fun i ↦ measurable_barycenterPoissonCount (hJ i))
  have hStripLimit : TendstoUniformly (fun n K ↦ ((μ n).map (X n)).real K)
      (fun K ↦ (Q.map Y).real K) atTop := by
    by_cases hZero : V=0
    · exact tendstoUniformly_periodicBarycenterCount_of_zero_area hMean hδ hδ' W L hW hL hN hScale z hz
        hB hBb hZero J hJ
    · have hArea : 0<V := lt_of_le_of_ne hV (Ne.symm hZero)
      exact hCounts δ hδ hδ' W L hW hL hN hScale z hz B hB hBb I J hJ
        (fun i b' ↦ boundedWindowBarycenterPositionLaw_rectangle_frontier_null hBb hArea
          (by simp) (hNull i) (b i) b')
  have hQBad : Q.real {p | CC (Y p)}≤η/8 := by
    rw [show {p | CC (Y p)}=⋃ i,{p | Y p i≠0} by ext p; simp [CC]]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    calc
      _ ≤ ∑ _ : I,V*τ := Finset.sum_le_sum fun i _ ↦
        (boundedWindowBarycenterPoissonLaw_real_rectangleCount_nonzero_le hBb (b i) univ
          (T:=U i) isOpen_thickening.measurableSet).trans (mul_le_mul_of_nonneg_left (hSmall i).le hV)
      _ = (Fintype.card I:ℝ)*(V*τ) := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      _ ≤ ((Fintype.card I:ℝ)+1)*(V+1)*τ := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ hτ.le
        exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_right zero_le_one)
          hV (by positivity)
      _ = η/8 := by
        have hV' : V+1≠0 := by positivity
        have hI' : (Fintype.card I:ℝ)+1≠0 := by positivity
        unfold τ
        field_simp
  have hBadLimit : Tendsto (fun n ↦ (μ n).real {A | CC (X n A)}) atTop (𝓝 (Q.real {p | CC (Y p)})) := by
    have hL := hStripLimit.tendsto_at {k | CC k}
    have hE : MeasurableSet {k | CC k} := MeasurableSet.of_discrete
    have he n : ((μ n).map (X n)).real {k | CC k}=(μ n).real {A | CC (X n A)} := by
      rw [measureReal_def,Measure.map_apply (hX n) hE]
      rfl
    have hq : (Q.map Y).real {k | CC k}=Q.real {p | CC (Y p)} := by
      rw [measureReal_def,Measure.map_apply hY hE]
      rfl
    rw [hq] at hL
    exact hL.congr he
  have hP : ∀ᶠ d : ℝ in 𝓝[>] 0,0<d := self_mem_nhdsWithin
  have hD : ∀ᶠ d : ℝ in 𝓝[>] 0,∀ i,d<r i :=
    eventually_all.mpr (fun i ↦ (eventually_lt_nhds (hr i)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨d,hd,hdr⟩ := (hP.and hD).exists
  have hFail := hMax δ hδ hδ' W L hW hL hN hScale z hz B hB hBb d hd
  have hNear := (tendsto_order.mp hBadLimit).2 (η/4) (hQBad.trans_lt (by linarith))
  have hGood := (tendsto_order.mp hFail).2 (η/4) (by positivity)
  filter_upwards [hNear,hGood] with n hn hgn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  let P := {A : BandMatrix (W n) (L n) | ¬periodicEigenvectorMaximizersAgree
    ((fun w : ℂ ↦ (s n:ℂ)*(w-z n)) ⁻¹' B) d A}
  let R := {A : BandMatrix (W n) (L n) | CC (X n A)}
  let F := {A : BandMatrix (W n) (L n) |
    (fun i ↦ periodicMaximizerCount (s n) (z n) B (D i) A)≠
      (fun i ↦ periodicBarycenterCount (s n) (z n) B (D i) A)}
  have hAe : ∀ᵐ A ∂μ n,A∈F→A∈P∪R := by
    filter_upwards [ae_charpoly_separable (ℓ:=L n) (hW n),ae_charpoly_adjoint_separable (W n) (L n) (hW n)]
      with A hSep hSep'
    intro hA
    by_contra hBad
    have he : periodicEigenvectorMaximizersAgree ((fun w : ℂ ↦ (s n:ℂ)*(w-z n)) ⁻¹' B) d A :=
      not_not.mp (not_or.mp hBad).1
    have hS i : X n A i=0 := by
      by_contra h
      exact (not_or.mp hBad).2 ⟨i,h⟩
    apply hA
    funext i
    exact periodicMaximizerRectangleCount_eq_of_no_boundary_marks ((by decide : 0<4).trans_le (hL n))
      (s n) (z n) B (S i) (T i) (b i) A hSep hSep' (hdr i) he (hS i)
  have hCmp := (ENNReal.toReal_mono (measure_ne_top (μ n) (P∪R)) (measure_mono_ae hAe)).trans
    (measureReal_union_le (μ:=μ n) P R)
  exact hCmp.trans_lt (by change (μ n).real P<η/4 at hgn; linarith only [hgn,hn,hη])

end NHBandPoisson
