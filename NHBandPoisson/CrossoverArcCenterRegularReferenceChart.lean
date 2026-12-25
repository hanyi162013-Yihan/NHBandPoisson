module

public import NHBandPoisson.CrossoverArcCenterGibbsCompanionMoments
public import NHBandPoisson.CrossoverArcCenterCompanionReferenceLimit

/-! The fixed regular increment chart has asymptotically full probability
in each winding sector of the centered Gibbs reference. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace NHBandPoisson

local notation "Ω[" l "]" => (RingIncrements (l+1)×(Fin (l+1)→ℝ))

def crossoverArcCenterRegularReferenceChart {l : ℕ} (W : ℝ) (m : ℤ) (ρ : ℝ) : Set Ω[l] :=
  {z | ∀ i, |z.1.val i|+|crossoverRankOneScalarReference 0 W z.2 i+crossoverRankOneWindingMean (l+1) m|≤ρ}

theorem measurableSet_crossoverArcCenterRegularReferenceChart {l : ℕ} (W : ℝ) (m : ℤ) (ρ : ℝ) :
    MeasurableSet (crossoverArcCenterRegularReferenceChart (l:=l) W m ρ) := by
  let b (z : Ω[l]) := z.1.val
  let y (z : Ω[l]) (i : Fin (l+1)) := crossoverRankOneScalarReference 0 W z.2 i+crossoverRankOneWindingMean (l+1) m
  have hb : Continuous b := continuous_subtype_val.comp continuous_fst
  have hy : Continuous y := continuous_pi fun i ↦
    (((continuous_apply i).comp (continuous_crossoverRankOneScalarReference 0 W)).comp continuous_snd).add_const _
  rw [show crossoverArcCenterRegularReferenceChart W m ρ=⋂ i,{z : Ω[l] | |b z i|+|y z i|≤ρ} by ext; simp [crossoverArcCenterRegularReferenceChart,b,y]]
  exact MeasurableSet.iInter fun i ↦ (isClosed_le ((((continuous_apply i).comp hb).abs).add
    (((continuous_apply i).comp hy).abs)) continuous_const).measurableSet

theorem eventually_measureReal_crossoverArcCenterRegularReferenceChart_compl_le
    (l : ℕ→ℕ) (hl : ∀ n,2≤l n+1) (hL : Tendsto l atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (m : ℤ) {ρ η : ℝ} (hρ : 0<ρ) (hη : 0<η) :
    ∀ᶠ n in atTop,(crossoverArcCenterReferenceLaw (l n) (hW n) : Measure Ω[l n]).real
      (crossoverArcCenterRegularReferenceChart (W n) m ρ)ᶜ≤η := by
  let ν n := crossoverArcCenterReferenceLaw (l n) (hW n)
  let X n := crossoverArcCenterReferencePaths (l:=l n) (W n) m
  have hPath := tendsto_crossoverArcCenterReferencePathLaw l hl hL W hW hWidth hτ hRatio m
  obtain ⟨B,_,H⟩ := exists_crossoverArcReferencePathChart_measure_compl_le hPath l hL hη
  filter_upwards [H ρ hρ] with n hn
  let A := crossoverArcReferencePathChart (l n) B ρ
  have hA : MeasurableSet A := (isClosed_crossoverArcReferencePathChart _ _ _).measurableSet
  have hX := (continuous_crossoverArcCenterReferencePaths (l:=l n) (W n) m).measurable
  have hsub : (X n) ⁻¹' A ⊆ crossoverArcCenterRegularReferenceChart (W n) m ρ := by
    intro z hz i
    have hi := hz.2 i
    simpa only [X,crossoverArcCenterReferencePaths,crossoverArcPathMeshIncrement_logReadout,
      crossoverArcPathMeshIncrement_angularReference] using hi
  refine (measureReal_mono (compl_subset_compl.mpr hsub)).trans ?_
  rw [← Set.preimage_compl,Measure.real,← Measure.map_apply hX hA.compl]
  exact hn

end NHBandPoisson
