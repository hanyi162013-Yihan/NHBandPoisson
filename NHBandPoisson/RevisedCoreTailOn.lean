module

public import NHBandPoisson.RevisedCoreTailActions

/-! Evaluation with a probability bound. On a ring arc and on the
shared path the actual solution identities are unchanged. In each
case the clipped direction bound acts on the same exterior operators. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W L n : ℕ}

def RevisedCoreTailOn (μ : Measure (BandMatrix W L)) (e : Site W n ↪ Site W L)
    (S : Set (Fin L)) (a b k : Fin n) (w : ℂ) (ε B : ℝ) : Prop :=
  ∃ (A : BandMatrix W L → RevisedCoreMap W a k) (D : BandMatrix W L → RevisedCoreMap W b k),
    RevisedCoreUsesRows S A ∧ RevisedCoreUsesRows S D ∧
    RevisedCoreTail μ W A ε B ∧ RevisedCoreTail μ W D ε B ∧
    ∀ᵐ X ∂μ, ∀ v : BandVector W L,
      (∀ i : Site W L, i.1∈S → (shiftedBandMatrix X w *ᵥ v) i = 0) →
      revisedCoreWindow k (v ∘ e) =
        (A X).toEuclideanLin (revisedCoreWindow a (v ∘ e)) +
        (D X).toEuclideanLin (revisedCoreWindow b (v ∘ e))

theorem RevisedCoreTailOn.mono {μ : Measure (BandMatrix W L)}
    {e : Site W n ↪ Site W L} {S : Set (Fin L)} {a b k : Fin n} {w : ℂ} {ε B C : ℝ}
    (h : RevisedCoreTailOn μ e S a b k w ε B) (hε : 0 < ε) (hBC : B ≤ C) :
    RevisedCoreTailOn μ e S a b k w ε C := by
  obtain ⟨A,D,ha,hd,hA,hD,hsol⟩ := h
  exact ⟨A,D,ha,hd,hA.mono hε hBC,hD.mono hε hBC,hsol⟩

set_option maxHeartbeats 850000 in
theorem revisedCore_ring_of_tail (hW : 0 < W) (P : OpenPathPartition L) (j : P.Leaf)
    (i : Site W (P.leafLength j)) (a b k : Fin (P.leafLength j)) (w : ℂ)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hε' : ε ≤ 2) (hScale : 1/(W:ℝ) ≤ ε)
    (ha : 0 < a.val) (ha' : a.val+1 < P.leafLength j)
    (hb : 0 < b.val) (hb' : b.val+1 < P.leafLength j)
    (S : Set (Fin L)) (hs : (P.leafSiteEmbedding W j i).1 ∉ S)
    (hs₁ : (P.leafSiteEmbedding W j (a,i.2)).1 ∉ S)
    (hs₂ : (P.leafSiteEmbedding W j (b,i.2)).1 ∉ S)
    (hDir : RevisedCoreDirectionOn (matrixLaw W L) (P.leafSiteEmbedding W j) w B)
    (hEval : RevisedCoreTailOn (matrixLaw W L) (P.leafSiteEmbedding W j) S a b k w ε B) :
    let X c := revisedCoreNorm (P.leafSiteEmbedding W j) i c w
    matrixLaw W L {t | ε * (X a t + X b t) < X k t} ≤ ENNReal.ofReal (16*B*ε^3) := by
  intro X
  obtain ⟨A,D,hA,hD,meA,meD,hsol⟩ := hEval
  let V c := revisedCoreRingWindow P j i c w
  have hdirA := hDir i a k ha ha' A meA.1 (hA.mono (fun _ hx h ↦ hs₁ (h ▸ hx)))
  have hdirD := hDir i b k hb hb' D meD.1 (hD.mono (fun _ hx h ↦ hs₂ (h ▸ hx)))
  have h₁ := revisedCore_tail_action hW A (V a) hB hε hε' hScale meA hdirA
  have h₂ := revisedCore_tail_action hW D (V b) hB hε hε' hScale meD hdirD
  have h : ∀ᵐ t ∂matrixLaw W L, ‖V k t‖ ≤
      ‖(A t).toEuclideanLin (V a t)‖ + ‖(D t).toEuclideanLin (V b t)‖ := by
    filter_upwards [hsol,ae_ring_shiftedBandMatrix_det_ne_zero hW w] with t ht hd
    let u := P.leafSiteEmbedding W j i
    have he : V k t = (A t).toEuclideanLin (V a t) + (D t).toEuclideanLin (V b t) := by
      apply ht (revisedCoreColumn t w u)
      intro x hx
      have hn : x ≠ u := fun he ↦ hs (show u.1 ∈ S from he ▸ hx)
      rw [revisedCoreColumn_equations t w hd,ite_eq_right hn]
    rw [he]
    exact norm_add_le _ _
  have hsum := RevisedCoreSmall.pair (z := V k) hε (by positivity) (by positivity) h₁ h₂ h
  exact hsum.normalized (Real.sqrt_nonneg W) (Eventually.of_forall (fun _ ↦ rfl))
    (fun _ ↦ (add_div _ _ _).symm) hε (by linarith)

theorem revisedCore_shared_tail_action (hW : 0 < W) (P : OpenPathPartition L) (j : P.Leaf)
    (i : Site W (P.leafLength j)) (a k : Fin (P.leafLength j)) (w : ℂ)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hε' : ε ≤ 2) (hScale : 1/(W:ℝ) ≤ ε)
    (ha : 0 < a.val) (ha' : a.val+1 < P.leafLength j)
    (hRing : RevisedCoreDirectionOn (matrixLaw W L) (P.leafSiteEmbedding W j) w B)
    (hOpen : RevisedCoreDirectionOn (openMatrixLaw W (P.leafLength j))
      (Function.Embedding.refl _) w B)
    (A : BandMatrix W (P.leafLength j) → RevisedCoreMap W a k)
    (hA : RevisedCoreUsesRows {a}ᶜ A)
    (he : RevisedCoreTail (openMatrixLaw W (P.leafLength j)) W A ε B) :
    let Q := revisedCoreLeaf (W := W) P j
    let u := revisedCoreRingWindow P j i a w
    let v := revisedCoreOpenWindow i a w ∘ Q
    RevisedCoreSmall (matrixLaw W L) ε (4*B)
      (fun t ↦ (A (Q t)).toEuclideanLin (u t)) (fun t ↦ ‖u t‖) ∧
    RevisedCoreSmall (matrixLaw W L) ε (4*B)
      (fun t ↦ (A (Q t)).toEuclideanLin (v t)) (fun t ↦ ‖v t‖) := by
  intro Q u v
  have hm := measurePreserving_revisedCoreLeaf W P j
  have hq := he.comp hm
  have hX := hRing i a k ha ha' (A ∘ Q) hq.1 (hA.leaf P j i.2)
  have hY := hOpen i a k ha ha' A he.1 hA
  exact ⟨revisedCore_tail_action hW (A ∘ Q) u hB hε hε' hScale hq hX,
    (revisedCore_tail_action hW A (revisedCoreOpenWindow i a w) hB hε hε'
      hScale he hY).comp hm⟩

set_option maxHeartbeats 1050000 in
theorem revisedCore_shared_of_tail (hW : 0 < W) (P : OpenPathPartition L) (j : P.Leaf)
    (i : Site W (P.leafLength j)) (a b : Fin (P.leafLength j)) (w : ℂ)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hε' : ε ≤ 2) (hScale : 1/(W:ℝ) ≤ ε)
    (ha : 0 < a.val) (ha' : a.val+1 < P.leafLength j)
    (hb : 0 < b.val) (hb' : b.val+1 < P.leafLength j)
    (hRing : RevisedCoreDirectionOn (matrixLaw W L) (P.leafSiteEmbedding W j) w B)
    (hOpen : RevisedCoreDirectionOn (openMatrixLaw W (P.leafLength j))
      (Function.Embedding.refl _) w B)
    (hEval : RevisedCoreTailOn (openMatrixLaw W (P.leafLength j))
      (Function.Embedding.refl _) (revisedCoreInnerRows a b) a b i.1 w ε B) :
    let X c := revisedCoreNorm (P.leafSiteEmbedding W j) i c w
    let Q c t := revisedCoreNorm (Function.Embedding.refl _) i c w (revisedCoreLeaf P j t)
    matrixLaw W L {t | ε * (X a t + X b t + Q a t + Q b t) <
      revisedCoreDifference P j i w t} ≤ ENNReal.ofReal (16*B*ε^3) := by
  intro X Q
  obtain ⟨A,D,hA,hD,meA,meD,hsol⟩ := hEval
  have hleft : RevisedCoreUsesRows {a}ᶜ A := by
    apply hA.mono
    intro c h hc
    change c = a at hc
    exact (ne_of_lt h.1) (congrArg Fin.val hc.symm)
  have hright : RevisedCoreUsesRows {b}ᶜ D := by
    apply hD.mono
    intro c h hc
    change c = b at hc
    exact (ne_of_lt h.2) (congrArg Fin.val hc)
  obtain ⟨hXa,hQa⟩ := revisedCore_shared_tail_action hW P j i a i.1 w hB hε hε' hScale
    ha ha' hRing hOpen A hleft meA
  obtain ⟨hXb,hQb⟩ := revisedCore_shared_tail_action hW P j i b i.1 w hB hε hε' hScale
    hb hb' hRing hOpen D hright meD
  let T := revisedCoreLeaf (W := W) P j
  let U c := revisedCoreRingWindow P j i c w
  let V c := revisedCoreOpenWindow i c w ∘ T
  let Y t := revisedCoreWindow i.1 (revisedCoreResidual P j i w t)
  have h : ∀ᵐ t ∂matrixLaw W L, Y t =
      (A (T t)).toEuclideanLin (U a t - V a t) +
      (D (T t)).toEuclideanLin (U b t - V b t) := by
    filter_upwards [(measurePreserving_revisedCoreLeaf W P j).quasiMeasurePreserving.ae hsol,
      ae_revisedCoreResidual_equations hW P j i w] with t ht heq
    apply ht (revisedCoreResidual P j i w t)
    intro x hx
    change a.val < x.1.val ∧ x.1.val < b.val at hx
    exact heq x (by omega) (by omega)
  have hs := revisedCore_difference_small hε hB (A ∘ T) (D ∘ T)
    (U a) (V a) (U b) (V b) Y hXa hQa hXb hQb h
  refine hs.normalized (Real.sqrt_nonneg W)
    (Eventually.of_forall (revisedCoreDifference_eq_window P j i w)) ?_ hε (by linarith)
  intro t
  change ‖U a t‖ / Real.sqrt W + ‖U b t‖ / Real.sqrt W +
    ‖V a t‖ / Real.sqrt W + ‖V b t‖ / Real.sqrt W = _
  ring

end NHBandPoisson
