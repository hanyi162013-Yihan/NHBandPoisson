module

public import NHBandPoisson.RevisedCoreShared
public import NHBandPoisson.RevisedCoreDecay

/-! Section 6.2, Step 3. The two long arcs on the periodic graph use the
complements of the segments from the source to the opposite intermediate
block. The short shared interval is evaluated under the ordinary law. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W L n : ℕ}

def revisedCoreOuterRows (L s : ℕ) (a b : Fin n) :=
  {c : Fin L | c.val < s+a.val ∨ s+b.val < c.val}

/-- The single-block direction estimate of Step 1, for tests depending on
the exterior rows. The ordinary and periodic laws need no coupling here. -/
def RevisedCoreDirectionEstimate : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ B ≥ 0, ∃ M : ℕ,
    ∀ W n : ℕ, M ≤ W → 1 ≤ W → W ≤ n → n ≤ W^2 → ∀ w ∈ bulk δ,
      RevisedCoreDirectionOn (openMatrixLaw W n) (Function.Embedding.refl _) w B ∧
      ∀ L s : ℕ, ∀ h : s+n ≤ L, L ≤ W^2 →
        RevisedCoreDirectionOn (matrixLaw W L) (boxIntervalSiteEmbedding W s h) w B

/-- The interval estimate of Step 2 in the boundary coordinates used in
Step 3. Here r bounds the distance to the center block of the target
window. The factor of six in the exponent is absorbed by the choice of d. -/
def RevisedCoreIntervalEstimate : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ d > 0, ∃ B ≥ 0, ∃ M : ℕ,
    ∀ W n r : ℕ, M ≤ W → 1 ≤ W → W ≤ n → n ≤ W^2 → M*W ≤ r → 2 ≤ r →
    ∀ w ∈ bulk δ, ∀ a b k : Fin n, 0 < a.val → a.val < b.val → b.val+1 < n →
    let ε := revisedCoreTolerance W r d
    (a.val+r ≤ k.val → k.val+r ≤ b.val →
      RevisedCoreEvaluationOn (openMatrixLaw W n) (Function.Embedding.refl _)
        (revisedCoreInnerRows a b) a b k w ε B) ∧
    (r ≤ k.val → k.val+r < n → (k.val+r ≤ a.val ∨ b.val+r ≤ k.val) →
      ∀ L s : ℕ, ∀ h : s+n ≤ L, L ≤ W^2 →
        RevisedCoreEvaluationOn (matrixLaw W L) (boxIntervalSiteEmbedding W s h)
          (revisedCoreOuterRows L s a b) a b k w ε B)

theorem revisedCoreOuter_ne (P : OpenPathPartition L) (j : P.Leaf)
    (a b : Fin (P.leafLength j)) (i : Site W (P.leafLength j))
    (ha : a.val ≤ i.1.val) (hb : i.1.val ≤ b.val) :
    (P.leafSiteEmbedding W j i).1 ∉ revisedCoreOuterRows L (P.leafStart j) a b := by
  change ¬ (P.leafStart j + i.1.val < P.leafStart j + a.val ∨
    P.leafStart j + b.val < P.leafStart j + i.1.val)
  omega

set_option maxHeartbeats 1300000 in
theorem revisedCorePropagationEstimate_of_local (hDir : RevisedCoreDirectionEstimate)
    (hInt : RevisedCoreIntervalEstimate) : RevisedCorePropagationEstimate := by
  intro δ hδ hδ'
  obtain ⟨C,hC,N,hN⟩ := hDir δ hδ hδ'
  obtain ⟨d,hd,D,hD,M,hM⟩ := hInt δ hδ hδ'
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
    (Or.inl hai.ge) L _ hl hL).mono (le_max_right C D)
  have hright := ((h a i.1 b ha hai' hk').2 (by omega) (by omega)
    (Or.inr hbi.ge) L _ hl hL).mono (le_max_right C D)
  have hmid := ((h a b i.1 ha (hai'.trans hbi') hb').1 hai.ge hbi.ge).mono (le_max_right C D)
  refine ⟨a,b,hai,hbi,?_,?_,?_⟩
  · exact revisedCore_ring_tail hW P j i i.1 b a w hB hε hε' hScale hk hk' hb hb' _
      (revisedCoreOuter_ne P j i.1 b i le_rfl hbi'.le)
      (revisedCoreOuter_ne P j i.1 b (i.1,i.2) le_rfl hbi'.le)
      (revisedCoreOuter_ne P j i.1 b (b,i.2) hbi'.le le_rfl) hX' hleft
  · have hR := revisedCore_ring_tail hW P j i a i.1 b w hB hε hε' hScale ha ha' hk hk' _
      (revisedCoreOuter_ne P j a i.1 i hai'.le le_rfl)
      (revisedCoreOuter_ne P j a i.1 (a,i.2) le_rfl hai'.le)
      (revisedCoreOuter_ne P j a i.1 (i.1,i.2) hai'.le le_rfl) hX' hright
    simpa only [add_comm (revisedCoreNorm (P.leafSiteEmbedding W j) i a w _)] using hR
  · exact revisedCore_shared_tail hW P j i a b w hB hε hε' hScale ha ha' hb hb'
      hX' hQ' hmid

/-- The last step of (6.4), for every near-regime triangular array and
every moving bulk center, with no additional spectral or spacing assumptions. -/
theorem poissonNearColumnDecay_of_revisedCore_local (hRatio : PoissonOpenRatioDecay)
    (hDir : RevisedCoreDirectionEstimate) (hInt : RevisedCoreIntervalEstimate) :
    PoissonNearColumnDecay :=
  poissonNearColumnDecay_of_revisedCore hRatio (revisedCorePropagationEstimate_of_local hDir hInt)

end NHBandPoisson
