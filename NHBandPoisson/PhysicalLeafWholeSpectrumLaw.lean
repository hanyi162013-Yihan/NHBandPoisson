module

public import NHBandPoisson.MarkedPlanarConfiguration
public import NHBandPoisson.PhysicalLeafWindowLawLimit
public import NHBandPoisson.JointPlanarLaplaceConvergence
public import NHBandPoisson.JointSpectralPointProcessLaw

/-! The full-plane vague limit follows from the bounded-window laws,
since the joint Laplace tests only see compact sets. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology Matrix ComplexConjugate

namespace NHBandPoisson

open FinitePlanarPoisson

variable {W L : ℕ} {I : Type*} [Fintype I]

def physicalLeafWholeSpectrumObservation (P : OpenPathPartition L) (e : I≃P.Leaf)
    (s : ℝ) (z : ℂ) (ε : ℝ) (A : BandMatrix W L) : PhysicalLeafView I→PlanarVagueMeasure
  | .inl c => ringOpenPartitionConfiguration P e s z A c
  | .inr (false,i) =>
      markedPlanarConfiguration (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z))
        (fun j ↦ 1-ε≤orderedRightLineLeafMass P (e i) j A)
  | .inr (true,i) =>
      markedPlanarConfiguration (fun j ↦ (s:ℂ)*(conj (orderedEigenvalues Aᴴ j)-z))
        (fun j ↦ 1-ε≤orderedRightLineLeafMass P (e i) j Aᴴ)

private theorem measurable_markedEigenlineConfiguration (P : OpenPathPartition L) (i : P.Leaf)
    {f : ℂ→ℂ} (hf : Measurable f) (ε : ℝ) :
    Measurable (fun A : BandMatrix W L ↦
      markedPlanarConfiguration (fun j ↦ f (orderedEigenvalues A j))
        (fun j ↦ 1-ε≤orderedRightLineLeafMass P i j A)) :=
  measurable_markedPlanarConfiguration (Measurable.of_eval fun j ↦ hf.comp (measurable_orderedEigenvalues.eval (a:=j)))
    (fun j ↦ measurableSet_le measurable_const (measurable_orderedRightLineLeafMass P i j))

theorem measurable_physicalLeafWholeSpectrumObservation (P : OpenPathPartition L) (e : I≃P.Leaf)
    (s : ℝ) (z : ℂ) (ε : ℝ) :
    Measurable (physicalLeafWholeSpectrumObservation (W:=W) P e s z ε) := by
  apply Measurable.of_eval
  intro c
  have hF : Measurable (fun w : ℂ ↦ (s:ℂ)*(w-z)) := (measurable_id.sub_const z).const_mul (s:ℂ)
  rcases c with c | ⟨_ | _,i⟩
  · exact (measurable_pi_apply c).comp (measurable_ringOpenPartitionConfiguration P e s z)
  · exact measurable_markedEigenlineConfiguration P (e i) hF ε
  · exact (measurable_markedEigenlineConfiguration P (e i)
      (hF.comp Complex.conjCLE.continuous.measurable) ε).comp (continuous_adjoint W L).measurable

set_option maxHeartbeats 1200000 in
theorem restrict_physicalLeafWholeSpectrumObservation_eq_windowObservation
    (P : OpenPathPartition L) (e : I≃P.Leaf) (s : ℝ) (z : ℂ) {a : ℂ} {B : Set ℂ}
    (hB : MeasurableSet B) (ha : a∉B) (ε : ℝ) (A : BandMatrix W L) :
    restrictSpectralViews B (physicalLeafWholeSpectrumObservation P e s z ε A)=
      physicalLeafWindowObservation P e s z a B ε A := by
  funext c
  rcases c with c | ⟨_ | _,i⟩
  · exact (congrFun (configuration_ringOpenLeafWindowStates P e s z hB A) c).symm
  · let x j := (s:ℂ)*(orderedEigenvalues A j-z)
    let keep j := 1-ε≤orderedRightLineLeafMass P (e i) j A
    change (markedPlanarConfiguration x keep).restrict B=configuration (windowState B (maskedPositions x a keep))
    exact restrict_markedPlanarConfiguration_eq_windowState hB ha x keep
  · let x j := (s:ℂ)*(conj (orderedEigenvalues Aᴴ j)-z)
    let keep j := 1-ε≤orderedRightLineLeafMass P (e i) j Aᴴ
    change (markedPlanarConfiguration x keep).restrict B=configuration (windowState B (maskedPositions x a keep))
    exact restrict_markedPlanarConfiguration_eq_windowState hB ha x keep

omit [Fintype I] in
theorem appendLeafCopies_restrictSpectralViews (B : Set ℂ)
    (q : Option (Option I)→PlanarVagueMeasure) :
    appendLeafCopies (restrictSpectralViews B q)=restrictSpectralViews B (appendLeafCopies q) := by
  funext c
  rcases c with c | ⟨_,i⟩ <;> rfl

universe u

def BulkPeriodicPhysicalLeafWholeSpectrumLaw : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (I : Type u) [Fintype I],∀ (P : ∀ n,OpenPathPartition (L n)) (e : ∀ n,I≃(P n).Leaf),
      (∀ n,(P n).minimumLength 4) →
      ∀ p : I→Ioi (0:ℝ),
        (∀ i,Tendsto (fun n ↦ ((P n).leafLength (e n i):ℝ)/(L n:ℝ)) atTop (𝓝 (p i:ℝ))) →
        ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
          let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
          let ε n := poissonLocalizationTolerance (W n) (W n*L n)
          Tendsto (fun n ↦ observationLaw (matrixLaw (W n) (L n))
            (measurable_physicalLeafWholeSpectrumObservation (P n) (e n) (s n) (z n) (ε n))) atTop
            (𝓝 ((proportionalRingOpenPartitionPoissonLaw p).map appendLeafCopies))

set_option maxHeartbeats 1850000 in
theorem bulkPeriodicPhysicalLeafWholeSpectrumLaw_of_windowLaw
    (hLaws : BulkPeriodicPhysicalLeafWindowLawLimit.{u}) : BulkPeriodicPhysicalLeafWholeSpectrumLaw.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale I _ P e hLeaf p hp z hz s ε
  let μ n := matrixLaw (W n) (L n)
  let F n := physicalLeafWholeSpectrumObservation (W:=W n) (P n) (e n) (s n) (z n) (ε n)
  have hF n : Measurable (F n) := measurable_physicalLeafWholeSpectrumObservation (P n) (e n) (s n) (z n) (ε n)
  let Q₀ := proportionalRingOpenPartitionPoissonLaw p
  let aCopy := appendLeafCopies (I:=I) (X:=PlanarVagueMeasure)
  have hCopy : Continuous aCopy := continuous_appendLeafCopies
  have hReg : ((Q₀.map aCopy):Measure (PhysicalLeafView I→PlanarVagueMeasure)).InnerRegularWRT IsCompact IsOpen :=
    innerRegular_probabilityMeasure_map_continuous Q₀ hCopy
      (innerRegular_probabilityMeasure_map_continuous (independentProportionalPlanarPoissonLaw p)
        (continuous_duplicateParentSpectrum.comp continuous_withSuperposedSpectrum)
        (independentProportionalPlanarPoissonLaw_innerRegular p))
  apply PlanarVagueMeasure.tendsto_of_jointLaplace hReg
  intro f
  let B := ⋃ c : PhysicalLeafView I,tsupport ((f c).val:ℂ→ℝ)
  have hK : IsCompact B := isCompact_iUnion fun c ↦ (f c).val.hasCompactSupport
  have hB := hK.measurableSet
  have hBb := hK.isBounded
  obtain ⟨R,hR,hBR⟩ := hBb.subset_ball_lt 0 (0:ℂ)
  let a : ℂ := ((R+1:ℝ):ℂ)
  have ha : a∉B := by
    intro h
    have hR' := hBR h
    rw [mem_ball,dist_zero_right] at hR'
    change ‖((R+1:ℝ):ℂ)‖<R at hR'
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hR'
    linarith
  let G := jointLaplaceTestFunction f
  have hG (q : PhysicalLeafView I→PlanarVagueMeasure) : G (restrictSpectralViews B q)=G q := by
    change (∏ c,(PlanarVagueMeasure.laplace ((q c).restrict B) (f c):ℝ))=
      ∏ c,(PlanarVagueMeasure.laplace (q c) (f c):ℝ)
    apply Finset.prod_congr rfl
    intro c _
    apply congrArg Subtype.val
    exact laplace_eq_of_measure_restrict hB rfl (f c)
      ((subset_tsupport _).trans (subset_iUnion (fun i : PhysicalLeafView I ↦ tsupport ((f i).val:ℂ→ℝ)) c))
  have hWk := hLaws δ hδ hδ' W L hW hL hN hScale I P e hLeaf p hp z hz B hB hBb a ha
  have hInt := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWk G
  let H n := physicalLeafWindowObservation (W:=W n) (P n) (e n) (s n) (z n) a B (ε n)
  have hh n : Measurable (H n) := measurable_physicalLeafWindowObservation (P n) (e n) (s n) (z n) a hB (ε n)
  have hSrc n : (∫ q,G q ∂observationLaw (μ n) (hh n))=∫ q,G q ∂observationLaw (μ n) (hF n) := by
    change (∫ q,G q ∂(μ n).map (H n))=∫ q,G q ∂(μ n).map (F n)
    rw [integral_map (hh n).aemeasurable G.continuous.measurable.aestronglyMeasurable,
      integral_map (hF n).aemeasurable G.continuous.measurable.aestronglyMeasurable]
    apply integral_congr_ae
    apply ae_of_all
    intro A
    have he : restrictSpectralViews B (F n A)=H n A :=
      restrict_physicalLeafWholeSpectrumObservation_eq_windowObservation (P n) (e n) (s n) (z n) hB ha (ε n) A
    change G (H n A)=G (F n A)
    rw [← he,hG]
  have hTrg : (∫ q,G q ∂((Q₀.map (restrictSpectralViews B)).map aCopy))=∫ q,G q ∂(Q₀.map aCopy) := by
    change (∫ q,G q ∂(((Q₀:Measure _).map (restrictSpectralViews B)).map aCopy))=
      ∫ q,G q ∂((Q₀:Measure _).map aCopy)
    have hGm := G.continuous.measurable
    have hMap : Measurable (restrictSpectralViews (C:=Option (Option I)) B) := measurable_restrictSpectralViews hB
    rw [Measure.map_map hCopy.measurable hMap,integral_map (hCopy.measurable.comp hMap).aemeasurable
      hGm.aestronglyMeasurable,integral_map hCopy.measurable.aemeasurable hGm.aestronglyMeasurable]
    apply integral_congr_ae
    apply ae_of_all
    intro q
    change G (appendLeafCopies (restrictSpectralViews B q))=G (appendLeafCopies q)
    rw [appendLeafCopies_restrictSpectralViews,hG]
  rw [hTrg] at hInt
  change Tendsto (fun n ↦ ∫ q,G q ∂observationLaw (μ n) (hF n)) atTop (𝓝 (∫ q,G q ∂(Q₀.map aCopy)))
  exact hInt.congr' (Eventually.of_forall hSrc)

end NHBandPoisson
