module

public import NHBandPoisson.PhysicalBarycenterWeakLaw
public import NHBandPoisson.FiniteObservationCountVariation

/-! Joint counts in finitely many continuity sets of the spectral and
location space converge in total variation. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Classical

namespace NHBandPoisson

open FiniteBorelObservation

variable {W L : ℕ}

def periodicBarycenterCount (s : ℝ) (z : ℂ) (B : Set ℂ) (D : Set OrientedBarycenterPoint)
    (A : BandMatrix W L) : ℕ :=
  let x := periodicBarycenterAtoms s z A
  atomCount (Finset.univ.filter (fun i ↦ (x i).2.1∈B)) x D

theorem measurable_periodicBarycenterCount (s : ℝ) (z : ℂ)
    {B : Set ℂ} (hB : MeasurableSet B) {D : Set OrientedBarycenterPoint} (hD : MeasurableSet D) :
    Measurable (periodicBarycenterCount (W:=W) (L:=L) s z B D) := by
  unfold periodicBarycenterCount atomCount
  simp only [Finset.filter_filter,Finset.card_filter]
  apply Finset.measurable_fun_sum
  intro i _
  have hX := (measurable_pi_apply i).comp (measurable_periodicBarycenterAtoms (W:=W) (L:=L) s z)
  exact measurable_const.ite ((((measurable_fst.comp measurable_snd).comp hX) hB).inter (hX hD)) measurable_const

theorem measureReal_periodicBarycenterObservation_eq_count (s : ℝ) (z : ℂ) (B : Set ℂ)
    {D : Set OrientedBarycenterPoint} (hD : MeasurableSet D) (A : BandMatrix W L) :
    ((periodicBarycenterObservation s z B A).finiteMeasure:Measure OrientedBarycenterPoint).real D=
      (periodicBarycenterCount s z B D A:ℝ) :=
  ofAtoms_measureReal_eq_atomCount _ _ hD

def barycenterPoissonCount (D : Set OrientedBarycenterPoint) (p : PoissonIIDSample (ℂ×ℝ)) : ℕ :=
  atomCount (Finset.univ : Finset (Bool×Fin p.1)) (fun i ↦ (i.1,p.2 i.2.val)) D

theorem measurable_barycenterPoissonCount {D : Set OrientedBarycenterPoint} (hD : MeasurableSet D) :
    Measurable (barycenterPoissonCount D) := by
  apply measurable_from_prod_countable_right
  intro m
  exact measurable_atomCount (Finset.univ : Finset (Bool×Fin m))
    (Measurable.of_eval fun i : Bool×Fin m ↦ measurable_const.prodMk (measurable_pi_apply i.2.val)) hD

theorem measureReal_barycenterPoissonObservation_eq_count {D : Set OrientedBarycenterPoint}
    (hD : MeasurableSet D) (p : PoissonIIDSample (ℂ×ℝ)) :
    ((barycenterPoissonObservation p).finiteMeasure:Measure OrientedBarycenterPoint).real D=
      (barycenterPoissonCount D p:ℝ) :=
  ofAtoms_measureReal_eq_atomCount _ _ hD

private theorem ae_barycenterPositionSequence_avoids {B : Set ℂ} (hBb : Bornology.IsBounded B)
    {D : Set OrientedBarycenterPoint}
    (hNull : ∀ b : Bool,(boundedWindowBarycenterPositionLaw B hBb:Measure (ℂ×ℝ)) {x | (b,x)∈D}=0) :
    ∀ᵐ x : ℕ→ℂ×ℝ ∂Measure.infinitePi
      (fun _ : ℕ ↦ (boundedWindowBarycenterPositionLaw B hBb:Measure (ℂ×ℝ))),
      ∀ b : Bool,∀ i : ℕ,(b,x i)∉D := by
  let ν := (boundedWindowBarycenterPositionLaw B hBb:Measure (ℂ×ℝ))
  have hAvoid (b : Bool) : ∀ᵐ x ∂ν,(b,x)∉D := by
    apply ae_iff.mpr
    simpa only [not_not] using hNull b
  apply ae_all_iff.mpr
  intro b
  apply ae_all_iff.mpr
  intro i
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i).quasiMeasurePreserving.ae (hAvoid b)

private theorem barycenterPoissonObservation_null_of_avoids {D : Set OrientedBarycenterPoint}
    (hD : MeasurableSet D) (p : PoissonIIDSample (ℂ×ℝ)) (hp : ∀ b : Bool,∀ i : ℕ,(b,p.2 i)∉D) :
    ((barycenterPoissonObservation p).finiteMeasure:Measure OrientedBarycenterPoint) D=0 := by
  unfold barycenterPoissonObservation
  rw [ofAtoms_measure_eq_atomCount _ _ hD]
  simp [atomCount,hp]

theorem ae_barycenterPoissonObservation_null {B : Set ℂ} (hBb : Bornology.IsBounded B)
    {D : Set OrientedBarycenterPoint} (hD : MeasurableSet D)
    (hNull : ∀ b : Bool,(boundedWindowBarycenterPositionLaw B hBb:Measure (ℂ×ℝ)) {x | (b,x)∈D}=0) :
    ∀ᵐ p ∂(boundedWindowBarycenterPoissonSampleLaw B hBb:Measure (PoissonIIDSample (ℂ×ℝ))),
      ((barycenterPoissonObservation p).finiteMeasure:Measure OrientedBarycenterPoint) D=0 := by
  let ν := (boundedWindowBarycenterPositionLaw B hBb:Measure (ℂ×ℝ))
  let ρ := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let r := FinitePlanarPoisson.rate ((volume : Measure ℂ).restrict B)
  have hSample : ∀ᵐ p : PoissonIIDSample (ℂ×ℝ)
      ∂(poissonMeasure r).prod ρ,∀ b : Bool,∀ i : ℕ,(b,p.2 i)∉D :=
    measurePreserving_snd.quasiMeasurePreserving.ae (ae_barycenterPositionSequence_avoids hBb hNull)
  change ∀ᵐ p : PoissonIIDSample (ℂ×ℝ) ∂(poissonMeasure r).prod ρ,_
  exact hSample.mono (fun p hp ↦ barycenterPoissonObservation_null_of_avoids hD p hp)

theorem ae_fixedBarycenterObservation_null {B : Set ℂ} (hBb : Bornology.IsBounded B) (m : ℕ)
    {D : Set OrientedBarycenterPoint} (hD : MeasurableSet D)
    (hNull : ∀ b : Bool,(boundedWindowBarycenterPositionLaw B hBb:Measure (ℂ×ℝ)) {x | (b,x)∈D}=0) :
    ∀ᵐ x : ℕ→ℂ×ℝ ∂Measure.infinitePi (fun _ : ℕ ↦ (boundedWindowBarycenterPositionLaw B hBb:Measure (ℂ×ℝ))),
      ((barycenterPoissonObservation (m,x)).finiteMeasure:Measure OrientedBarycenterPoint) D=0 :=
  (ae_barycenterPositionSequence_avoids hBb hNull).mono
    (fun x hx ↦ barycenterPoissonObservation_null_of_avoids hD (m,x) hx)

universe u

def BulkPeriodicBarycenterCountVariationLimit : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
      ∀ B : Set ℂ,MeasurableSet B → ∀ hBb : Bornology.IsBounded B,
        ∀ (I : Type u) [Fintype I],∀ D : I→Set OrientedBarycenterPoint,(∀ i,MeasurableSet (D i)) →
          (∀ i (b : Bool),(boundedWindowBarycenterPositionLaw B hBb:Measure (ℂ×ℝ))
            {x | (b,x)∈frontier (D i)}=0) →
          let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
          TendstoUniformly (fun n S ↦ ((matrixLaw (W n) (L n)).map
            (fun A i ↦ periodicBarycenterCount (s n) (z n) B (D i) A)).real S)
            (fun S ↦ ((boundedWindowBarycenterPoissonSampleLaw B hBb:Measure _).map
              (fun p i ↦ barycenterPoissonCount (D i) p)).real S) atTop

theorem bulkPeriodicBarycenterCountVariationLimit_of_weak
    (h : BulkPeriodicBarycenterWeakLawLimit) : BulkPeriodicBarycenterCountVariationLimit.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale z hz B hB hBb I _ D hD hNull s
  let μ := (boundedWindowBarycenterPoissonSampleLaw B hBb:Measure (PoissonIIDSample (ℂ×ℝ)))
  have hG := continuous_barycenterPoissonObservation.measurable
  have hQ : (observationLaw μ hG:Measure BarycenterObservation).InnerRegularWRT IsCompact IsOpen :=
    boundedWindowBarycenterPoissonObservationLaw_innerRegular B hBb
  have hLaws := h δ hδ hδ' W L hW hL hN hScale z hz B hB hBb
  have hNull' := ae_all_iff.mpr (fun i ↦ ae_barycenterPoissonObservation_null hBb isClosed_frontier.measurableSet (hNull i))
  exact tendstoUniformly_countLaw_of_weak μ
    (fun n ↦ matrixLaw (W n) (L n)) hG
    (fun n ↦ measurable_periodicBarycenterObservation (s n) (z n) hB)
    hQ hLaws D
    (.of_eval fun i ↦ measurable_barycenterPoissonCount (hD i))
    (fun n ↦ .of_eval fun i ↦ measurable_periodicBarycenterCount (s n) (z n) hB (hD i))
    (fun p i ↦ measureReal_barycenterPoissonObservation_eq_count (hD i) p)
    (fun n A i ↦ measureReal_periodicBarycenterObservation_eq_count (s n) (z n) B (hD i) A)
    hNull'

end NHBandPoisson
