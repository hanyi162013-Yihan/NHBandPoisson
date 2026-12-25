module

public import NHBandPoisson.PoissonDirectionRingProbability
public import NHBandPoisson.PoissonDirectionReadout
public import NHBandPoisson.RevisedCoreTailPropagation

/-! In the interior of an embedded interval the three-block window is
exactly the periodic neighborhood. This identifies the strict mass
event used in the counting argument with the column in Step 1. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson.DirectionRing

open MeasureTheory.Measure

variable {ℓ : ℕ}


variable {W n s : ℕ}

theorem neighboring_window (h : s+n≤ℓ) (a : Fin n) (ha : 0<a.val) (hb : a.val+1<n)
    (v : BandVector W ℓ) :
    openKernelNeighborMass (v ∘ boxIntervalSiteEmbedding W s h) a =
      neighborhoodMass v (boxIntervalBlockEmbedding s h a) := by
  let e := boxIntervalBlockEmbedding s h
  let p : Fin n := ⟨a.val-1,by omega⟩
  let t : Fin n := ⟨a.val+1,hb⟩
  have hp : p.val+1=a.val := by unfold p; dsimp; omega
  have ht : t.val=a.val+1 := rfl
  have hpa : p≠a := by intro h; have := congrArg Fin.val h; omega
  have hpt : p≠t := by intro h; have := congrArg Fin.val h; omega
  have hta : t≠a := by intro h; have := congrArg Fin.val h; omega
  have hadj (b : Fin n) : OpenAdjacent a b ↔ b=p ∨ b=a ∨ b=t := by
    simp only [OpenAdjacent,Fin.ext_iff]
    omega
  have hs := Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
    (p := OpenAdjacent a) (fun b ↦ blockMass v (e b))
  change (∑ b : OpenNeighborBlock a, blockMass v (e b.val)) = neighborhoodMass v (e a)
  rw [← Finset.subtype_univ,hs]
  have he : Finset.univ.filter (OpenAdjacent a) = {p,a,t} := by
    ext b
    simp [hadj]
  have hrot (b d : Fin n) (hd : b.val+1=d.val) : finRotate ℓ (e b) = e d := by
    let : NeZero ℓ := ⟨by omega⟩
    apply Fin.ext
    rw [finRotate_apply,Fin.add_def]
    change (s+b.val+1%ℓ)%ℓ=s+d.val
    rw [Nat.add_mod_mod,Nat.mod_eq_of_lt (by omega : s+b.val+1<ℓ)]
    omega
  have hpred : (finRotate ℓ).symm (e a)=e p := (Equiv.symm_apply_eq _).mpr (hrot p a hp).symm
  rw [he,neighborhoodMass,hpred,hrot a t ht.symm]
  rw [Finset.sum_insert (by simp [hpa,hpt]),Finset.sum_insert (by simp [hta.symm]),
    Finset.sum_singleton,add_assoc]

theorem event_column (hW : 0<W) (h : s+n≤ℓ) (a : Fin n) (ha : 0<a.val)
    (hb : a.val+1<n) (i : Site W n) (z : ℂ) {c : ℝ} (hc : c ≤ 1) :
    matrixLaw W ℓ {A | 1-c < directionEnergy z
      (directionColumn (boxIntervalSiteEmbedding W s h) i a z A)} ≤
      risk (boxIntervalSiteEmbedding W s h i) c z := by
  let e := boxIntervalSiteEmbedding W s h
  let j := e i
  apply measure_mono_ae
  filter_upwards [ae_ringShiftedPrincipalMinor_ne_zero hW z j,
    ae_ring_shiftedBandMatrix_det_ne_zero hW z] with A hB hA
  intro hbad
  let u := pinnedRowCandidate A z j
  let r := pinnedRowResidual A z j
  have he : u = r • revisedCoreColumn A z j :=
    pinnedRowCandidate_eq_residual_smul_resolventColumn A z j hB hA
  have hr : r ≠ 0 := by
    intro h0
    have h1 : u j = 1 := pinnedRowCandidate_at_pin A z j
    simp [he,h0] at h1
  have hq : revisedCoreWindow a (u ∘ e) = r • directionColumn e i a z A := by
    rw [he]
    rfl
  change 1-c < directionEnergy z (directionColumn e i a z A) at hbad
  rw [← directionEnergy_smul z r hr,← hq,directionWindow_energy,neighboring_window h a ha hb] at hbad
  let b := boxIntervalBlockEmbedding s h a
  have hn : 0 ≤ neighborhoodMass u b := by
    unfold neighborhoodMass blockMass
    positivity
  have hp : 0 < neighborhoodMass u b := by
    by_contra! h0
    have h1 : neighborhoodMass u (boxIntervalBlockEmbedding s h a) = 0 := le_antisymm h0 hn
    rw [h1,div_zero] at hbad
    linarith
  exact ⟨b,(lt_div_iff₀ hp).mp hbad⟩

end NHBandPoisson.DirectionRing

namespace NHBandPoisson

open DirectionRing

theorem direction_ring_regularity : DirectionRingRegularity := by
  intro δ hδ hδ'
  obtain ⟨c,hc,he⟩ := periodic_risk hδ hδ'
  obtain ⟨M,hM⟩ := eventually_atTop.1 he
  refine ⟨c,hc,12,by norm_num,max M 4,?_⟩
  intro W n hw hw' hn _ z hz L s h hL i a ha hb
  exact (event_column hw' h a ha hb i z hc.2).trans
    (hM W (by omega) L (by omega) hL _ z hz)

theorem direction_regularity : DirectionRegularity :=
  direction_regularity_of_parts direction_open_regularity direction_ring_regularity

theorem poisson_near_column_decay : PoissonNearColumnDecay :=
  poissonNearColumnDecay_of_ring_regularity direction_ring_regularity

end NHBandPoisson

