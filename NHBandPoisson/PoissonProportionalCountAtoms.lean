module

public import NHBandPoisson.PlanarWindowCountEvents
public import NHBandPoisson.PlanarLaplaceLawIdentity
public import NHBandPoisson.ProportionalPoissonAllocation

/-! Joint atom convergence for integer-valued processes tending vaguely
to a Poisson process of arbitrary positive intensity. This version accepts
all bounded Borel sets with null frontier, including half-open rectangles. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology NNReal

namespace NHBandPoisson

variable {I : Type} [Fintype I]

private theorem one_le_count_gap {m n : ℕ} (h : m≠n) :
    (1:ℝ)≤|(m:ℝ)-(n:ℝ)| := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have he : (m:ℝ)+1≤(n:ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hlt)
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have he : (n:ℝ)+1≤(m:ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hgt)
    rw [abs_of_nonneg (by linarith)]
    linarith

private theorem notMem_frontier_boundedCountEvent {B : I→Set ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hb : ∀ i,Bornology.IsBounded (B i)) (k : I→ℕ) (p : PlanarVagueMeasure)
    (hFront : ∀ i,p.measure (frontier (B i))=0) {n : I→ℕ}
    (hNat : ∀ i,p.measure.real (B i)=(n i:ℝ)) :
    p∉frontier (planarWindowCountEvent B k) := by
  classical
  let E := planarWindowCountEvent B k
  let f (i : I) (q : PlanarVagueMeasure) := |q.measure.real (B i)-(k i:ℝ)|
  have hf (i : I) : ContinuousAt (f i) p :=
    ((PlanarVagueMeasure.continuousAt_windowMass (hB i) (hb i).isCompact_closure
      (hFront i)).sub continuousAt_const).abs
  by_cases he : ∀ i,n i=k i
  · have hEach (i : I) : f i p<1/2 := (mem_planarWindowCountEvent_iff hNat).mpr he i
    have hNear : ∀ᶠ q in 𝓝 p,∀ i,f i q<1/2 :=
      eventually_all.mpr fun i ↦ (hf i).eventually (isOpen_Iio.mem_nhds (hEach i))
    have hInterior : p∈interior E := mem_interior_iff_mem_nhds.mpr hNear
    exact fun h ↦ h.2 hInterior
  · push Not at he
    obtain ⟨i,hi⟩ := he
    have hDist : (1:ℝ)≤f i p := by
      dsimp only [f]
      rw [hNat]
      exact one_le_count_gap hi
    have hNear : ∀ᶠ q in 𝓝 p,1/2<f i q :=
      (hf i).eventually (isOpen_Ioi.mem_nhds ((by norm_num : (1:ℝ)/2<1).trans_le hDist))
    have hComp : Eᶜ∈𝓝 p := hNear.mono fun q hq hEq ↦ (not_lt_of_ge hq.le) (hEq i)
    have hInterior : p∈interior Eᶜ := mem_interior_iff_mem_nhds.mpr hComp
    rw [interior_compl] at hInterior
    exact fun h ↦ hInterior h.1

theorem proportionalPlanarPoissonLaw_innerRegular (p : Ioi (0:ℝ)) :
    (proportionalPlanarPoissonLaw p : Measure PlanarVagueMeasure).InnerRegularWRT IsCompact IsOpen := by
  let r := inverseSqrtScale p
  let X := PlanarVagueMeasure.dilate r
  have hX : Continuous X := PlanarVagueMeasure.continuous_dilate_fixed r
  have hT₂ : T2Space PlanarVagueMeasure :=
    (show Topology.IsEmbedding PlanarVagueMeasure.laplace from
      ⟨PlanarVagueMeasure.isInducing_laplace,PlanarVagueMeasure.injective_laplace⟩).t2Space
  intro U hU b hb
  change b<((unitPlanarPoissonLaw:Measure PlanarVagueMeasure).map X) U at hb
  rw [Measure.map_apply hX.measurable hU.measurableSet] at hb
  obtain ⟨K,hKU,hK,hbK⟩ := unitPlanarPoissonLaw_innerRegular (hU.preimage hX) b hb
  have hc := hK.image hX
  refine ⟨X '' K,image_subset_iff.mpr hKU,hc,?_⟩
  change b<((unitPlanarPoissonLaw:Measure PlanarVagueMeasure).map X) (X '' K)
  rw [Measure.map_apply hX.measurable hc.isClosed.measurableSet]
  exact hbK.trans_le (measure_mono (subset_preimage_image _ _))

theorem proportionalPlanarPoissonLaw_ae_window_data (p : Ioi (0:ℝ))
    {B : Set ℂ} (hB : MeasurableSet B) (hb : Bornology.IsBounded B)
    (hNull : volume (frontier B)=0) :
    ∀ᵐ x ∂(proportionalPlanarPoissonLaw p:Measure PlanarVagueMeasure),
      x.measure (frontier B)=0 ∧ x.measure.real B=(planarVagueWindowCount B x:ℝ) := by
  let r := inverseSqrtScale p
  let T (z : ℂ) := (r:ℝ) • z
  have hT : Measurable T := measurable_const_smul _
  have hN : volume (T ⁻¹' frontier B)=0 := by
    rw [← Measure.map_apply hT isClosed_frontier.measurableSet,volume_map_positiveSmul r,
      Measure.smul_apply,hNull,smul_zero]
  let F := PlanarVagueMeasure.dilate r ∘ PlanarPoissonSample.configuration
  have hF : Measurable F := (PlanarVagueMeasure.continuous_dilate_fixed r).measurable.comp
    PlanarPoissonSample.continuous_configuration.measurable
  have he : (proportionalPlanarPoissonLaw p:Measure PlanarVagueMeasure)=PlanarPoissonSample.law.map F :=
    Measure.map_map (PlanarVagueMeasure.continuous_dilate_fixed r).measurable
      PlanarPoissonSample.continuous_configuration.measurable
  rw [he]
  apply (ae_map_iff hF.aemeasurable (MeasurableSet.inter
    (measurableSet_eq_fun (PlanarVagueMeasure.measurable_borelMass isClosed_frontier.measurableSet) measurable_const)
    (measurableSet_eq_fun (PlanarVagueMeasure.measurable_borelMass hB).ennreal_toReal
      ((measurable_of_countable _).comp (measurable_planarVagueWindowCount hB))))).mpr
  filter_upwards [PlanarPoissonSample.ae_atoms_null_of_volume_null
    (hT isClosed_frontier.measurableSet) hN] with x hx
  obtain ⟨n,hn⟩ := PlanarPoissonSample.exists_nat_atoms_apply_of_bounded x (hT hB)
    (isBounded_smul_preimage_of_pos r.property hb)
  change ((PlanarPoissonSample.atoms x).map T) (frontier B)=0 ∧
    (((PlanarPoissonSample.atoms x).map T) B).toReal=
      (⌊(((PlanarPoissonSample.atoms x).map T) B).toReal⌋₊:ℝ)
  rw [Measure.map_apply hT isClosed_frontier.measurableSet,Measure.map_apply hT hB,hx,hn,
      ENNReal.toReal_natCast,Nat.floor_natCast]
  exact ⟨rfl,rfl⟩

theorem planarCountAtom_eq_event {P : ProbabilityMeasure PlanarVagueMeasure}
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i))
    (hNat : ∀ i,∀ᵐ x ∂(P:Measure PlanarVagueMeasure),
      x.measure.real (B i)=(planarVagueWindowCount (B i) x:ℝ)) (k : I→ℕ) :
    ((P:Measure PlanarVagueMeasure).map (planarVagueWindowCountVector B)) {k}=
      (P:Measure PlanarVagueMeasure) (planarWindowCountEvent B k) := by
  rw [Measure.map_apply (measurable_planarVagueWindowCountVector B hB) (measurableSet_singleton _)]
  apply measure_congr
  filter_upwards [ae_all_iff.mpr hNat] with x hx
  apply propext
  change planarVagueWindowCountVector B x=k ↔ _
  exact funext_iff.trans (mem_planarWindowCountEvent_iff (n:=planarVagueWindowCountVector B x) hx).symm

theorem tendsto_countAtom_of_proportionalPoisson {P : ℕ→ProbabilityMeasure PlanarVagueMeasure}
    (p : Ioi (0:ℝ)) (hLim : Tendsto P atTop (𝓝 (proportionalPlanarPoissonLaw p)))
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (hb : ∀ i,Bornology.IsBounded (B i))
    (hNull : ∀ i,volume (frontier (B i))=0)
    (hNat : ∀ n i,∀ᵐ x ∂(P n:Measure PlanarVagueMeasure),
      x.measure.real (B i)=(planarVagueWindowCount (B i) x:ℝ)) (k : I→ℕ) :
    Tendsto (fun n ↦ ((P n:Measure PlanarVagueMeasure).map (planarVagueWindowCountVector B)) {k})
      atTop (𝓝 (((proportionalPlanarPoissonLaw p:Measure PlanarVagueMeasure).map
        (planarVagueWindowCountVector B)) {k})) := by
  have ha i := proportionalPlanarPoissonLaw_ae_window_data p (hB i) (hb i) (hNull i)
  have hf : (proportionalPlanarPoissonLaw p:Measure PlanarVagueMeasure)
      (frontier (planarWindowCountEvent B k))=0 := by
    have hh : ∀ᵐ x ∂(proportionalPlanarPoissonLaw p:Measure PlanarVagueMeasure),
        x∉frontier (planarWindowCountEvent B k) := by
      filter_upwards [ae_all_iff.mpr ha] with x hx
      exact notMem_frontier_boundedCountEvent hB hb k x (fun i ↦ (hx i).1)
        (n:=planarVagueWindowCountVector B x) (fun i ↦ (hx i).2)
    simpa only [not_not,ofPred_mem_eq] using ae_iff.mp hh
  simp_rw [fun n ↦ planarCountAtom_eq_event hB (hNat n) k,
    planarCountAtom_eq_event hB (fun i ↦ (ha i).mono fun x hx ↦ hx.2) k]
  exact PlanarVagueMeasure.tendsto_measure_of_null_frontier_of_weak_tendsto
    (proportionalPlanarPoissonLaw_innerRegular p) hLim hf

theorem proportionalPoisson_countLaw_product (p : Ioi (0:ℝ))
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (hb : ∀ i,Bornology.IsBounded (B i))
    (hDis : ∀ i j,i≠j → volume (B i∩B j)=0) :
    (proportionalPlanarPoissonLaw p:Measure PlanarVagueMeasure).map (planarVagueWindowCountVector B)=
      Measure.pi (fun i ↦ poissonMeasure ((p:ℝ).toNNReal*(volume (B i)).toNNReal)) := by
  let r := inverseSqrtScale p
  let T (z : ℂ) := (r:ℝ) • z
  let U (i : I) := T ⁻¹' B i
  have hT : Measurable T := measurable_const_smul _
  have hU i : MeasurableSet (U i) := hT (hB i)
  have hUb i : Bornology.IsBounded (U i) := isBounded_smul_preimage_of_pos r.property (hb i)
  have hS : (((r:ℝ)^2)⁻¹)=(p:ℝ) := by
    change (((Real.sqrt (p:ℝ))⁻¹)^2)⁻¹=_
    rw [inv_pow,inv_inv,Real.sq_sqrt p.property.le]
  have hVol {A : Set ℂ} (hA : MeasurableSet A) :
      volume (T ⁻¹' A)=ENNReal.ofReal (p:ℝ)*volume A := by
    rw [← Measure.map_apply hT hA,volume_map_positiveSmul r,hS,Measure.smul_apply,smul_eq_mul]
  have hUd i j (h : i≠j) : volume (U i∩U j)=0 := by
    change volume (T ⁻¹' (B i∩B j))=0
    rw [hVol ((hB i).inter (hB j)),hDis i j h,mul_zero]
  rw [proportionalPlanarPoissonLaw,map_dilatedUnitPlanarPoissonLaw_planarVagueWindowCountVector _ B hB,
    PlanarPoissonSample.borelWindowCountVectorLaw_eq_product hU hUb hUd]
  unfold planarPoissonWindowCountVectorLaw
  congr 1
  funext i
  unfold U
  rw [hVol (hB i),ENNReal.toNNReal_mul]
  rfl

end NHBandPoisson
