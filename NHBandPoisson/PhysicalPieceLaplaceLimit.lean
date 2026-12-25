module

public import NHBandPoisson.BarycenterPoissonExponent
public import NHBandPoisson.ProportionalPoissonBorelWindowLaw

/-! Laplace tests on balanced physical pieces converge to the discrete
uniform approximation of the shared-location Poisson law. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal CompactlySupported

namespace NHBandPoisson

open PlanarVagueMeasure

variable {I : Type*} [Fintype I]

theorem integral_physicalPieceLaplace_poisson
    (p : I→Ioi (0:ℝ)) {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B)
    {gR gL : I→ C_c(ℂ,ℝ)} (hR : ∀ i,0≤gR i) (hL : ∀ i,0≤gL i) :
    (∫ q,physicalPieceLaplace gR gL q ∂
      (((proportionalRingOpenPartitionPoissonLaw p).map (restrictSpectralViews B)).map appendLeafCopies))=
      Real.exp (-(∑ i,(p i:ℝ)*(∫ w in B,1-Real.exp (-(gR i w+gL i w))))) := by
  let : IsFiniteMeasure ((volume : Measure ℂ).restrict B) :=
    isFiniteMeasure_restrict.mpr (FinitePlanarPoisson.boundedWindow_volume_lt_top hBb).ne
  let Q (i : I) := FinitePlanarPoisson.law ((p i:ℝ).toNNReal • (volume : Measure ℂ).restrict B)
  let M := independentPlanarLaws Q
  let D := duplicateParentSpectrum (I:=I) ∘ withSuperposedSpectrum (I:=I)
  let T := appendLeafCopies (I:=I) (X:=PlanarVagueMeasure)
  let F := physicalPieceLaplace gR gL
  let f (i : I) : PlanarLaplaceTest := ⟨gR i, hR i⟩+⟨gL i, hL i⟩
  have hD : Measurable D := (continuous_duplicateParentSpectrum.comp continuous_withSuperposedSpectrum).measurable
  have hT : Measurable T := continuous_appendLeafCopies.measurable
  have hF : Measurable F := (continuous_physicalPieceLaplace gR gL).measurable
  rw [map_proportionalRingOpenPartitionPoissonLaw_restrict_eq_finite p hB hBb]
  change (∫ q,F q ∂(((M : Measure (I→PlanarVagueMeasure)).map D).map T))=_
  rw [Measure.map_map hT hD,integral_map (hT.comp hD).aemeasurable hF.aestronglyMeasurable]
  have hTF (q : I→PlanarVagueMeasure) : F ((T ∘ D) q)=∏ i,(laplace (q i) (f i):ℝ) := by
    change Real.exp (-(∑ i,(testIntegral (gR i) (q i)+testIntegral (gL i) (q i))))=_
    rw [← Finset.sum_neg_distrib,Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    change Real.exp (-(testIntegral (gR i) (q i)+testIntegral (gL i) (q i)))=
      Real.exp (-(∫ w,gR i w+gL i w ∂(q i).measure))
    rw [integral_add (gR i).integrable (gL i).integrable]
    rfl
  simp_rw [hTF]
  rw [integral_independentPlanarLaws_jointLaplace Q f,← Finset.sum_neg_distrib,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  unfold Q
  rw [FinitePlanarPoisson.integral_law_laplace,integral_smul_nnreal_measure]
  change Real.exp (-(((p i:ℝ).toNNReal:ℝ)*(∫ w in B,1-Real.exp (-(gR i w+gL i w)))))=_
  rw [Real.coe_toNNReal _ (p i).property.le]

theorem integral_physicalPieceLaplace_balancedPoisson
    (k : ℕ) {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B)
    (fR fL : C(ℂ×ℝ,ℝ)) (hfR : 0≤fR) (hfL : 0≤fL)
    {gR gL : Fin (k+1)→ C_c(ℂ,ℝ)} (hR : ∀ i,0≤gR i) (hL : ∀ i,0≤gL i)
    (hGR : ∀ i,∀ w∈B,gR i w=fR (w,uniformLocationGrid k i))
    (hGL : ∀ i,∀ w∈B,gL i w=fL (w,uniformLocationGrid k i)) :
    let p (_ : Fin (k+1)) : Ioi (0:ℝ) := ⟨1/(k+1:ℝ),by change 0<1/(k+1:ℝ); positivity⟩
    (∫ q,physicalPieceLaplace gR gL q ∂
      (((proportionalRingOpenPartitionPoissonLaw p).map (restrictSpectralViews B)).map appendLeafCopies))=
      Real.exp (-physicalBarycenterGridExponent k B fR fL) := by
  intro p
  rw [integral_physicalPieceLaplace_poisson p hB hBb hR hL]
  congr 2
  unfold physicalBarycenterGridExponent
  rw [integral_finsetSum _ (fun i _ ↦ (integrable_physicalBarycenterPoissonKernel_section hBb hfR hfL
    (uniformLocationGrid k i)).const_mul (1/(k+1:ℝ)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul]
  change (1/(k+1:ℝ))*(∫ w in B,1-Real.exp (-(gR i w+gL i w)))=
    (1/(k+1:ℝ))*(∫ w in B,physicalBarycenterPoissonKernel fR fL (w,uniformLocationGrid k i))
  congr 1
  apply setIntegral_congr_fun hB
  intro w hw
  change 1-Real.exp (-(gR i w+gL i w))=physicalBarycenterPoissonKernel fR fL (w,uniformLocationGrid k i)
  rw [hGR i w hw,hGL i w hw]
  rfl

set_option maxHeartbeats 1800000 in
theorem tendsto_balancedPhysicalPieceLaplace
    (hLaw : BulkPeriodicPhysicalLeafWindowLawLimit.{0})
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (W L : ℕ→ℕ)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n) (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ→ℂ) (hz : ∀ n,z n∈bulk δ) {B : Set ℂ} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) {a : ℂ} (ha : a∉B) (k : ℕ)
    (fR fL : C(ℂ×ℝ,ℝ)) (hfR : 0≤fR) (hfL : 0≤fL)
    {gR gL : Fin (k+1)→ C_c(ℂ,ℝ)} (hR : ∀ i,0≤gR i) (hL' : ∀ i,0≤gL i)
    (hGR : ∀ i,∀ w∈B,gR i w=fR (w,uniformLocationGrid k i))
    (hGL : ∀ i,∀ w∈B,gL i w=fL (w,uniformLocationGrid k i)) :
    let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
    let ε n := poissonLocalizationTolerance (W n) (W n*L n)
    let P n := OpenPathPartition.balancedPath (L n) k
    let e n := OpenPathPartition.balancedPathLeafEquiv (L n) k
    Tendsto (fun n ↦ ∫ A,physicalPieceLaplace gR gL (physicalLeafWindowObservation
      (P n) (e n) (s n) (z n) a B (ε n) A) ∂matrixLaw (W n) (L n))
      atTop (𝓝 (Real.exp (-physicalBarycenterGridExponent k B fR fL))) := by
  intro s ε P e
  let J := Fin (k+1)
  let p (_ : J) : Ioi (0:ℝ) := ⟨1/(k+1:ℝ),by change 0<1/(k+1:ℝ); positivity⟩
  have hLtop := tendsto_ringBlockCount_atTop_of_poissonScale W L hW hL hN hScale
  obtain ⟨N,hmin⟩ := eventually_atTop.mp (OpenPathPartition.eventually_balancedPath_minimumLength L hLtop k 4)
  let b (n : ℕ) := n+N
  have hb : Tendsto b atTop atTop := tendsto_add_atTop_nat N
  let W' : ℕ→ℕ := W ∘ b
  let L' : ℕ→ℕ := L ∘ b
  let P' (n : ℕ) : OpenPathPartition (L' n) := P (b n)
  let e' (n : ℕ) : J≃(P' n).Leaf := e (b n)
  have hP (n : ℕ) : (P' n).minimumLength 4 := hmin _ (by dsimp [b]; omega)
  have hp (i : J) : Tendsto (fun n ↦ ((P' n).leafLength (e' n i):ℝ)/(L' n:ℝ)) atTop (𝓝 (p i:ℝ)) :=
    (OpenPathPartition.tendsto_balancedPath_leafProportion L hLtop k i).comp hb
  have hLaws := hLaw δ hδ hδ' W' L' (fun n ↦ hW (b n)) (fun n ↦ hL (b n))
    (hN.comp hb) (hScale.comp hb) J P' e' hP p hp (z ∘ b) (fun n ↦ hz (b n)) B hB hBb a ha
  let F := physicalPieceLaplaceTest hR hL'
  have hT := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hLaws F
  have hI n :
      (∫ q,F q ∂observationLaw (matrixLaw (W n) (L n))
        (measurable_physicalLeafWindowObservation (P n) (e n) (s n) (z n) a hB (ε n)))=
      ∫ A,physicalPieceLaplace gR gL (physicalLeafWindowObservation (P n) (e n) (s n) (z n) a B (ε n) A)
        ∂matrixLaw (W n) (L n) :=
    integral_map (measurable_physicalLeafWindowObservation (P n) (e n) (s n) (z n) a hB (ε n)).aemeasurable
      F.continuous.measurable.aestronglyMeasurable
  change Tendsto (fun n ↦ ∫ q,F q ∂observationLaw (matrixLaw (W (b n)) (L (b n)))
    (measurable_physicalLeafWindowObservation (P (b n)) (e (b n)) (s (b n)) (z (b n)) a hB (ε (b n))))
    atTop (𝓝 (∫ q,F q ∂(((proportionalRingOpenPartitionPoissonLaw p).map (restrictSpectralViews B)).map
      appendLeafCopies))) at hT
  simp_rw [hI] at hT
  change Tendsto _ _ (𝓝 (∫ q,physicalPieceLaplace gR gL q ∂
    (((proportionalRingOpenPartitionPoissonLaw p).map (restrictSpectralViews B)).map appendLeafCopies))) at hT
  rw [integral_physicalPieceLaplace_balancedPoisson k hB hBb fR fL hfR hfL hR hL' hGR hGL] at hT
  exact (tendsto_add_atTop_iff_nat N).mp hT

end NHBandPoisson
