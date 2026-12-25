module

public import NHBandPoisson.RevisedCorePowerOn
public import NHBandPoisson.RevisedCorePowerEndDecay

/-! Place the intermediate blocks one distance r on each side of the
source. The quantitative action bounds and the interval estimate are
used at exactly the same tolerance. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W L r : ℕ} {ε B : ℝ}

set_option maxHeartbeats 1100000 in
theorem revisedCore_power_propagation (hW : 1 ≤ W) (hL : L ≤ W^2)
    (hrW : W ≤ r) (hr : 2 ≤ r) (P : OpenPathPartition L) (j : P.Leaf)
    (i : Site W (P.leafLength j)) (hi : 3*r ≤ i.1.val) (hi' : i.1.val+3*r < P.leafLength j)
    (w : ℂ) (hB : 0 ≤ B) (hε : 0 < ε)
    (hQ : RevisedCorePowerActions (openMatrixLaw W (P.leafLength j))
      (Function.Embedding.refl _) w ε B)
    (hX : RevisedCorePowerActions (matrixLaw W L) (P.leafSiteEmbedding W j) w ε B)
    (hEnd : ∀ m : ℕ, W ≤ m → m ≤ W^2 → ∀ hm : 2 ≤ m, ∀ j : Fin m,
      r ≤ j.val → j.val+r < m → ∀ t,
      RevisedCoreTail (openMatrixLaw W m) W (revisedCoreEndMap hm j w t) ε B) :
    ∃ a b : Fin (P.leafLength j), RevisedCorePropagation P j i a b w ε (16*B) := by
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
  have hleft := revisedCore_outer_tail hW hrW hr i.1 b a hk hbi' hb'
    (by omega) (by omega) (Or.inl hai.ge) w ε B hEnd L _ hl hL
  have hright := revisedCore_outer_tail hW hrW hr a i.1 b ha hai' hk'
    (by omega) (by omega) (Or.inr hbi.ge) w ε B hEnd L _ hl hL
  have hmid := revisedCore_inner_tail hW hn' hrW hr a b i.1 ha hb' hai.ge hbi.ge w ε B hEnd
  refine ⟨a,b,?_,?_,?_⟩
  · exact revisedCore_power_ring_arc hW P j i i.1 b a w hB hε hk hk' hb hb' _
      (revisedCoreOuter_ne P j i.1 b i le_rfl hbi'.le)
      (revisedCoreOuter_ne P j i.1 b (i.1,i.2) le_rfl hbi'.le)
      (revisedCoreOuter_ne P j i.1 b (b,i.2) hbi'.le le_rfl) hX hleft
  · have hR := revisedCore_power_ring_arc hW P j i a i.1 b w hB hε ha ha' hk hk' _
      (revisedCoreOuter_ne P j a i.1 i hai'.le le_rfl)
      (revisedCoreOuter_ne P j a i.1 (a,i.2) le_rfl hai'.le)
      (revisedCoreOuter_ne P j a i.1 (i.1,i.2) hai'.le le_rfl) hX hright
    simpa only [add_comm (revisedCoreNorm (P.leafSiteEmbedding W j) i a w _)] using hR
  · exact revisedCore_power_shared hW P j i a b w hB hε ha ha' hb hb'
      hX hQ hmid

end NHBandPoisson
