module

public import NHBandPoisson.RevisedCoreActions

/-! Interior evaluation and the conditional direction bound are separate
finite-dimensional statements. The operator at a boundary depends only on
the interior equations. This remains true on pulling the open operator
back to the periodic sample. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W L n : ℕ}

def RevisedCoreUsesRows {E : Type*} (S : Set (Fin L)) (A : BandMatrix W L → E) : Prop :=
  ∀ X Y, (∀ i : Site W L, i.1∈S → ∀ j, X i j = Y i j) → A X = A Y

theorem RevisedCoreUsesRows.mono {E : Type*} {S T : Set (Fin L)} {A : BandMatrix W L → E}
    (h : RevisedCoreUsesRows S A) (hs : S ⊆ T) : RevisedCoreUsesRows T A :=
  fun X Y hxy ↦ h X Y (fun i hi ↦ hxy i (hs hi))

theorem RevisedCoreUsesRows.leaf {E : Type*} (P : OpenPathPartition L) (j : P.Leaf)
    {A : BandMatrix W (P.leafLength j) → E} {b : Fin (P.leafLength j)}
    (h : RevisedCoreUsesRows {b}ᶜ A) (y : Fin W) :
    RevisedCoreUsesRows {(P.leafSiteEmbedding W j (b,y)).1}ᶜ
      (A ∘ revisedCoreLeaf P j) := by
  intro X Y hxy
  apply h
  intro i hi k
  have hn : (P.leafSiteEmbedding W j i).1 ≠ (P.leafSiteEmbedding W j (b,y)).1 := by
    exact fun he ↦ hi ((boxIntervalBlockEmbedding (P.leafStart j)
      (P.leafStart_add_leafLength_le j)).injective he)
  simp only [revisedCoreLeaf,OpenPathPartition.leafMatrix,Matrix.submatrix_apply,cutPeriodicWrap,
    hxy (P.leafSiteEmbedding W j i) hn (P.leafSiteEmbedding W j k)]

abbrev RevisedCoreMap (W : ℕ) (a k : Fin n) :=
  Matrix (RevisedCoreIndex W k) (RevisedCoreIndex W a) ℂ

/-- All tests at a given boundary are uniform over matrices determined by
the other rows. Only interior blocks need this bound. -/
def RevisedCoreDirectionOn (μ : Measure (BandMatrix W L)) (e : Site W n ↪ Site W L)
    (w : ℂ) (B : ℝ) : Prop :=
  ∀ (i : Site W n) (a k : Fin n), 0 < a.val → a.val+1 < n →
    ∀ A : BandMatrix W L → RevisedCoreMap W a k, Measurable A →
      RevisedCoreUsesRows {(e (a,i.2)).1}ᶜ A → RevisedCoreClippedDirection μ W A
        (fun X ↦ revisedCoreWindow a (revisedCoreColumn X w (e i) ∘ e)) B

/-- The evaluation statement involves neither a source nor a resolvent.
It quantifies over the whole solution space of the interior rows. -/
def RevisedCoreEvaluationOn (μ : Measure (BandMatrix W L)) (e : Site W n ↪ Site W L)
    (S : Set (Fin L)) (a b k : Fin n) (w : ℂ) (ε B : ℝ) : Prop :=
  ∃ (A : BandMatrix W L → RevisedCoreMap W a k) (D : BandMatrix W L → RevisedCoreMap W b k),
    RevisedCoreUsesRows S A ∧ RevisedCoreUsesRows S D ∧
    RevisedCoreEvaluation μ W A ε B ∧ RevisedCoreEvaluation μ W D ε B ∧
    ∀ᵐ X ∂μ, ∀ v : BandVector W L,
      (∀ i : Site W L, i.1∈S → (shiftedBandMatrix X w *ᵥ v) i = 0) →
      revisedCoreWindow k (v ∘ e) =
        (A X).toEuclideanLin (revisedCoreWindow a (v ∘ e)) +
        (D X).toEuclideanLin (revisedCoreWindow b (v ∘ e))

theorem RevisedCoreEvaluationOn.mono {μ : Measure (BandMatrix W L)}
    {e : Site W n ↪ Site W L} {S : Set (Fin L)} {a b k : Fin n} {w : ℂ} {ε B C : ℝ}
    (h : RevisedCoreEvaluationOn μ e S a b k w ε B) (hBC : B ≤ C) :
    RevisedCoreEvaluationOn μ e S a b k w ε C := by
  obtain ⟨A,D,ha,hd,hA,hD,hsol⟩ := h
  exact ⟨A,D,ha,hd,⟨hA.1,hA.2.trans (ENNReal.ofReal_le_ofReal (by gcongr))⟩,
    ⟨hD.1,hD.2.trans (ENNReal.ofReal_le_ofReal (by gcongr))⟩,hsol⟩

theorem RevisedCoreDirectionOn.mono {μ : Measure (BandMatrix W L)}
    {e : Site W n ↪ Site W L} {w : ℂ} {B C : ℝ}
    (h : RevisedCoreDirectionOn μ e w B) (hBC : B ≤ C) : RevisedCoreDirectionOn μ e w C := by
  intro i a k ha ha' A mA hA
  obtain ⟨S,hS,hm,hg⟩ := h i a k ha ha' A mA hA
  exact ⟨S,hS.trans (ENNReal.ofReal_le_ofReal (by gcongr)),hm,
    hg.trans (ENNReal.ofReal_le_ofReal hBC)⟩

set_option maxHeartbeats 850000 in
theorem revisedCore_ring_tail (hW : 0 < W) (P : OpenPathPartition L) (j : P.Leaf)
    (i : Site W (P.leafLength j)) (a b k : Fin (P.leafLength j)) (w : ℂ)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hε' : ε ≤ 2) (hScale : 1/(W:ℝ) ≤ ε)
    (ha : 0 < a.val) (ha' : a.val+1 < P.leafLength j)
    (hb : 0 < b.val) (hb' : b.val+1 < P.leafLength j)
    (S : Set (Fin L)) (hs : (P.leafSiteEmbedding W j i).1 ∉ S)
    (hs₁ : (P.leafSiteEmbedding W j (a,i.2)).1 ∉ S)
    (hs₂ : (P.leafSiteEmbedding W j (b,i.2)).1 ∉ S)
    (hDir : RevisedCoreDirectionOn (matrixLaw W L) (P.leafSiteEmbedding W j) w B)
    (hEval : RevisedCoreEvaluationOn (matrixLaw W L) (P.leafSiteEmbedding W j) S a b k w ε B) :
    let X c := revisedCoreNorm (P.leafSiteEmbedding W j) i c w
    matrixLaw W L {t | ε * (X a t + X b t) < X k t} ≤ ENNReal.ofReal (16*B*ε^3) := by
  intro X
  obtain ⟨A,D,hA,hD,meA,meD,hsol⟩ := hEval
  let V c := revisedCoreRingWindow P j i c w
  have hdirA := hDir i a k ha ha' A meA.1 (hA.mono (fun _ hx h ↦ hs₁ (h ▸ hx)))
  have hdirD := hDir i b k hb hb' D meD.1 (hD.mono (fun _ hx h ↦ hs₂ (h ▸ hx)))
  have h₁ := revisedCore_action_small hW A (V a) hB hε hε' hScale meA hdirA
  have h₂ := revisedCore_action_small hW D (V b) hB hε hε' hScale meD hdirD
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

end NHBandPoisson
