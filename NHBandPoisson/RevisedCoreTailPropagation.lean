module

public import NHBandPoisson.RevisedCoreTailArc

/-! Step 3 with the unconditional interval probability estimate.
The two exterior arcs and the shared path use the same scale ε. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

set_option maxHeartbeats 1300000 in
theorem revisedCorePropagationEstimate_of_direction (hDir : RevisedCoreDirectionEstimate)
    : RevisedCorePropagationEstimate := by
  intro δ hδ hδ'
  obtain ⟨C,hC,N,hN⟩ := hDir δ hδ hδ'
  obtain ⟨d,hd,D,hD,M,hM⟩ := revisedCore_interval_tail δ hδ hδ'
  let B := max C D
  have hB : 0 ≤ B := hC.trans (le_max_left _ _)
  let T := max 2 (max M N)
  refine ⟨d,hd,16*B,by positivity,T,?_⟩
  intro W L r hw hW _ hL hT P j hn i hi hi' w hw'
  have h₂ : 2 ≤ T := le_max_left _ _
  have hM' : M ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hN' : N ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hr : 2 ≤ r := h₂.trans ((Nat.le_mul_of_pos_right T hW).trans hT)
  have hm : M*W ≤ r := (Nat.mul_le_mul_right _ hM').trans hT
  have hl := P.leafStart_add_leafLength_le j
  have hn' : P.leafLength j ≤ W^2 := by omega
  let a : Fin (P.leafLength j) := ⟨i.1.val-r,by omega⟩
  let b : Fin (P.leafLength j) := ⟨i.1.val+r,by omega⟩
  have hai : i.1.val = a.val+r := by unfold a; simp only; omega
  have hbi : b.val = i.1.val+r := rfl
  have ha : 0 < a.val := by omega
  have ha' : a.val+1 < P.leafLength j := by omega
  have hb : 0 < b.val := by omega
  have hb' : b.val+1 < P.leafLength j := by omega
  have hk : 0 < i.1.val := by omega
  have hk' : i.1.val+1 < P.leafLength j := by omega
  have hai' : a.val < i.1.val := by omega
  have hbi' : i.1.val < b.val := by omega
  let ε := revisedCoreTolerance W r d
  have hε : 0 < ε := revisedCoreTolerance_pos _ _ _
  obtain ⟨hScale,hε'⟩ := revisedCoreTolerance_bounds W r hW hd
  obtain ⟨hQ,hX⟩ := hN _ _ (hN'.trans hw) hW hn hn' w hw'
  have hQ' := hQ.mono (le_max_left C D)
  have hX' := (hX L _ hl hL).mono (le_max_left C D)
  have h := hM _ _ r (hM'.trans hw) hW hn hn' hm hr w hw'
  have hleft := ((h i.1 b a hk hbi' hb').2 (by omega) (by omega)
    (Or.inl hai.ge) L _ hl hL).mono hε (le_max_right C D)
  have hright := ((h a i.1 b ha hai' hk').2 (by omega) (by omega)
    (Or.inr hbi.ge) L _ hl hL).mono hε (le_max_right C D)
  have hmid := ((h a b i.1 ha (hai'.trans hbi') hb').1 hai.ge hbi.ge).mono hε (le_max_right C D)
  refine ⟨a,b,hai,hbi,?_,?_,?_⟩
  · exact revisedCore_ring_of_tail hW P j i i.1 b a w hB hε hε' hScale hk hk' hb hb' _
      (revisedCoreOuter_ne P j i.1 b i le_rfl hbi'.le)
      (revisedCoreOuter_ne P j i.1 b (i.1,i.2) le_rfl hbi'.le)
      (revisedCoreOuter_ne P j i.1 b (b,i.2) hbi'.le le_rfl) hX' hleft
  · have hR := revisedCore_ring_of_tail hW P j i a i.1 b w hB hε hε' hScale ha ha' hk hk' _
      (revisedCoreOuter_ne P j a i.1 i hai'.le le_rfl)
      (revisedCoreOuter_ne P j a i.1 (a,i.2) le_rfl hai'.le)
      (revisedCoreOuter_ne P j a i.1 (i.1,i.2) hai'.le le_rfl) hX' hright
    simpa only [add_comm (revisedCoreNorm (P.leafSiteEmbedding W j) i a w _)] using hR
  · exact revisedCore_shared_of_tail hW P j i a b w hB hε hε' hScale ha ha' hb hb'
      hX' hQ' hmid

/-- The near-column decay (6.4) follows from the single remaining
regularity estimate for a periodic source. -/
theorem poissonNearColumnDecay_of_ring_regularity (h : DirectionRingRegularity) :
    PoissonNearColumnDecay :=
  poissonNearColumnDecay_of_revisedCore poisson_path_ratios.1
    (revisedCorePropagationEstimate_of_direction (revisedCoreDirection_of_ring_regularity h))

end NHBandPoisson
