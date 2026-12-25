module

public import NHBandPoisson.RevisedCoreInterior

/-! Apply one pair of interval evaluation matrices to both columns.
The ring direction and the path direction are tested under their own
Gaussian laws. Pulling the latter estimate back to the ring gives
the required four-term comparison for the coupled sample. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W L n : ℕ}

theorem revisedCore_shared_action (hW : 0 < W) (P : OpenPathPartition L) (j : P.Leaf)
    (i : Site W (P.leafLength j)) (a k : Fin (P.leafLength j)) (w : ℂ)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hε' : ε ≤ 2) (hScale : 1/(W:ℝ) ≤ ε)
    (ha : 0 < a.val) (ha' : a.val+1 < P.leafLength j)
    (hRing : RevisedCoreDirectionOn (matrixLaw W L) (P.leafSiteEmbedding W j) w B)
    (hOpen : RevisedCoreDirectionOn (openMatrixLaw W (P.leafLength j))
      (Function.Embedding.refl _) w B)
    (A : BandMatrix W (P.leafLength j) → RevisedCoreMap W a k)
    (hA : RevisedCoreUsesRows {a}ᶜ A)
    (he : RevisedCoreEvaluation (openMatrixLaw W (P.leafLength j)) W A ε B) :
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
  exact ⟨revisedCore_action_small hW (A ∘ Q) u hB hε hε' hScale hq hX,
    (revisedCore_action_small hW A (revisedCoreOpenWindow i a w) hB hε hε'
      hScale he hY).comp hm⟩

def revisedCoreInnerRows (a b : Fin n) := {c : Fin n | a.val < c.val ∧ c.val < b.val}

set_option maxHeartbeats 1050000 in
theorem revisedCore_shared_tail (hW : 0 < W) (P : OpenPathPartition L) (j : P.Leaf)
    (i : Site W (P.leafLength j)) (a b : Fin (P.leafLength j)) (w : ℂ)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hε' : ε ≤ 2) (hScale : 1/(W:ℝ) ≤ ε)
    (ha : 0 < a.val) (ha' : a.val+1 < P.leafLength j)
    (hb : 0 < b.val) (hb' : b.val+1 < P.leafLength j)
    (hRing : RevisedCoreDirectionOn (matrixLaw W L) (P.leafSiteEmbedding W j) w B)
    (hOpen : RevisedCoreDirectionOn (openMatrixLaw W (P.leafLength j))
      (Function.Embedding.refl _) w B)
    (hEval : RevisedCoreEvaluationOn (openMatrixLaw W (P.leafLength j))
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
  obtain ⟨hXa,hQa⟩ := revisedCore_shared_action hW P j i a i.1 w hB hε hε' hScale
    ha ha' hRing hOpen A hleft meA
  obtain ⟨hXb,hQb⟩ := revisedCore_shared_action hW P j i b i.1 w hB hε hε' hScale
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
