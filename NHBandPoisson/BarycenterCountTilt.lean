module

public import NHBandPoisson.PhysicalBarycenterPoissonSample
public import NHBandPoisson.WeightedCountGeneratingLimit

/-! Adding a constant to a barycenter test produces the joint count
and location transform. Its coefficients give fixed-count expectations. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology NNReal Matrix ComplexConjugate Classical

namespace NHBandPoisson

variable {W L : ℕ}

theorem periodicBarycenterEnergy_add_const_right (s : ℝ) (z : ℂ) (B : Set ℂ)
    (fR fL : ℂ×ℝ→ℝ) (t : ℝ) (A : BandMatrix W L) :
    periodicBarycenterEnergy s z B (fun p ↦ fR p+t) fL A=
      periodicBarycenterEnergy s z B fR fL A+t*(scaledBandWindowCount s z B A:ℝ) := by
  let x j := (s:ℂ)*(orderedEigenvalues A j-z)
  let R j := fR (x j,orderedRightLineBlockBarycenter A j)
  have h (j : Fin (Fintype.card (Site W L))) :
      (if x j∈B then R j+t else 0)=(if x j∈B then R j else 0)+t*B.indicator (1:ℂ→ℝ) (x j) := by
    by_cases hj : x j∈B <;> simp [hj,indicator]
  let y j := (s:ℂ)*(conj (orderedEigenvalues Aᴴ j)-z)
  let E : ℝ := ∑ j,if y j∈B then fL (y j,orderedRightLineBlockBarycenter Aᴴ j) else 0
  change ((∑ j,if x j∈B then R j+t else 0)+E)=
    ((∑ j,if x j∈B then R j else 0)+E)+t*(scaledBandWindowCount s z B A:ℝ)
  have hc := scaledBandWindowCount_cast_eq_sum s z B A
  change (scaledBandWindowCount s z B A:ℝ)=∑ j,B.indicator (1:ℂ→ℝ) (x j) at hc
  simp_rw [h]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,hc]
  ring

theorem periodicBarycenterLaplace_add_log_right (s : ℝ) (z : ℂ) (B : Set ℂ)
    (fR fL : ℂ×ℝ→ℝ) {q : ℝ} (hq : 0<q) (A : BandMatrix W L) :
    periodicBarycenterLaplace s z B (fun p ↦ fR p-Real.log q) fL A=
      q^(scaledBandWindowCount s z B A)*periodicBarycenterLaplace s z B fR fL A := by
  unfold periodicBarycenterLaplace
  simp only [sub_eq_add_neg,periodicBarycenterEnergy_add_const_right,neg_add,neg_mul,neg_neg]
  rw [Real.exp_add,mul_comm (Real.log q),Real.exp_nat_mul,Real.exp_log hq,mul_comm]

theorem poissonIIDLaplace_add_log {X : Type*} (f : X→ℝ) {q : ℝ} (hq : 0<q) (p : PoissonIIDSample X) :
    poissonIIDLaplace (fun x ↦ f x-Real.log q) p=q^p.1*poissonIIDLaplace f p := by
  unfold poissonIIDLaplace
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,neg_sub,
    Real.exp_sub,Real.exp_nat_mul,Real.exp_log hq,Real.exp_neg]
  ring

theorem periodicBarycenterLaplace_mem_unitInterval (s : ℝ) (z : ℂ) (B : Set ℂ)
    {fR fL : ℂ×ℝ→ℝ} (hR : ∀ p,0≤fR p) (hL : ∀ p,0≤fL p) (A : BandMatrix W L) :
    periodicBarycenterLaplace s z B fR fL A∈Icc (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (periodicBarycenterEnergy_nonneg s z B hR hL A))⟩

theorem poissonIIDLaplace_mem_unitInterval {X : Type*} {f : X→ℝ} (hf : ∀ x,0≤f x) (p : PoissonIIDSample X) :
    poissonIIDLaplace f p∈Icc (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦ hf (p.2 i)))⟩

def BulkPeriodicBarycenterPoissonWeightedCountLimit : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
      ∀ B : Set ℂ,MeasurableSet B → ∀ hB : Bornology.IsBounded B,
        ∀ fR fL : C(ℂ×ℝ,ℝ),0≤fR → 0≤fL → ∀ m : ℕ,
          let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
          Tendsto (fun n ↦ weightedCountAtom (matrixLaw (W n) (L n))
            (scaledBandWindowCount (s n) (z n) B) (periodicBarycenterLaplace (s n) (z n) B fR fL) m)
            atTop (𝓝 (weightedCountAtom (boundedWindowBarycenterPoissonSampleLaw B hB)
              Prod.fst (poissonIIDLaplace (fun q ↦ fR q+fL q)) m))

theorem bulkPeriodicBarycenterPoissonWeightedCountLimit_of_sample
    (h : BulkPeriodicBarycenterPoissonSampleLaplaceLimit) : BulkPeriodicBarycenterPoissonWeightedCountLimit := by
  intro δ hδ hδ' W L hW hL hN hScale z hz B hB hBb fR fL hfR hfL m s
  let μ n := matrixLaw (W n) (L n)
  let Q := boundedWindowBarycenterPoissonSampleLaw B hBb
  let C n := scaledBandWindowCount (W:=W n) (L:=L n) (s n) (z n) B
  let F n := periodicBarycenterLaplace (W:=W n) (L:=L n) (s n) (z n) B fR fL
  let f (p : ℂ×ℝ) := fR p+fL p
  let G := poissonIIDLaplace f
  have hC n : Measurable (C n) := measurable_scaledBandWindowCount _ _ hB
  have hF n : Measurable (F n) := (measurable_periodicBarycenterEnergy (s n) (z n) hB
    fR.continuous.measurable fL.continuous.measurable).neg.exp
  have hFb n (A : BandMatrix (W n) (L n)) : F n A∈Icc (0:ℝ) 1 :=
    periodicBarycenterLaplace_mem_unitInterval _ _ _ (fR:=fR) (fL:=fL) hfR hfL A
  have hG : Measurable G := measurable_poissonIIDLaplace (fR.continuous.add fL.continuous).measurable
  have hGb p : G p∈Icc (0:ℝ) 1 := poissonIIDLaplace_mem_unitInterval (fun p ↦ add_nonneg (hfR p) (hfL p)) p
  refine tendsto_weightedCountAtom_of_generating μ (Q : Measure (PoissonIIDSample (ℂ×ℝ)))
    hC hF hFb measurable_fst hG hGb ?_ m
  intro q hq
  let gR := fR+ContinuousMap.const (ℂ×ℝ) (-Real.log q)
  have hgR : 0≤gR := fun p ↦ add_nonneg (hfR p) (neg_nonneg.mpr (Real.log_nonpos hq.1.le hq.2.le))
  have ht := h δ hδ hδ' W L hW hL hN hScale z hz B hB hBb gR fL hgR hfL
  have hSrc n (A : BandMatrix (W n) (L n)) :
      periodicBarycenterLaplace (s n) (z n) B gR fL A=q^(C n A)*F n A :=
    periodicBarycenterLaplace_add_log_right _ _ _ fR fL hq.1 A
  have hTgt (p : PoissonIIDSample (ℂ×ℝ)) : poissonIIDLaplace (fun x ↦ gR x+fL x) p=q^p.1*G p := by
    have he : (fun x ↦ gR x+fL x)=(fun x ↦ f x-Real.log q) := by
      funext x
      change (fR x + -Real.log q)+fL x=(fR x+fL x)-Real.log q
      ring
    rw [he,poissonIIDLaplace_add_log f hq.1]
  change Tendsto (fun n ↦ ∫ A,periodicBarycenterLaplace (s n) (z n) B gR fL A ∂μ n)
    atTop (𝓝 (∫ p,poissonIIDLaplace (fun x ↦ gR x+fL x) p ∂Q)) at ht
  simp_rw [hSrc,hTgt] at ht
  exact ht

end NHBandPoisson
