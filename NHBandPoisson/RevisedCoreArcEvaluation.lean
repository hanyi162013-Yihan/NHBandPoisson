module

public import NHBandPoisson.RevisedCoreArc

/-! Transfer evaluation on a fresh open sample to an embedded arc.
The output window may be indexed by a second arc of the same graph. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set

namespace NHBandPoisson

variable {W L n m : ℕ} {Q : Fin L → Fin L → Prop}

namespace RevisedCoreArc

/-- Match any subfamily of an arc's neighboring sites to the coordinates
of an interior window in another arc. -/
theorem window (A : RevisedCoreArc Q m) (F : RevisedCoreArc Q n) (k : Fin m) (j : Fin n)
    (hk : ¬ revisedCoreEnd k) (he : A.block k = F.block j) {J : Type*}
    (e : J ↪ Site W n) (h : ∀ i, OpenAdjacent j (e i).1) :
    ∃ r : J ↪ RevisedCoreIndex W k, ∀ i, A.site W (r i).val = F.site W (e i) := by
  have hx (i : J) : ∃ u : RevisedCoreIndex W k, A.site W u.val = F.site W (e i) := by
    obtain ⟨p,hp,hp'⟩ := A.interior k hk _ (he.symm ▸ F.bond _ _ (h i) :
      Q (A.block k) (F.block (e i).1))
    exact ⟨⟨(p,(e i).2),hp⟩,Prod.ext hp' rfl⟩
  choose g hg using hx
  have hi : Function.Injective g := by
    intro i l hil
    exact e.injective ((F.site W).injective
      ((hg i).symm.trans ((congrArg (fun u ↦ A.site W (Subtype.val u)) hil).trans (hg l))))
  exact ⟨⟨g,hi⟩,hg⟩

theorem pair (A : RevisedCoreArc Q m) (F : RevisedCoreArc Q n) (W : ℕ) (hm : 2 ≤ m)
    (b : Fin 2) (a : Fin n) (ha : ¬ revisedCoreEnd a)
    (he : A.block (revisedCoreEndBlock hm b) = F.block a) :
    ∃ c : Site W 2 ↪ RevisedCoreIndex W a,
      ∀ i, F.site W (c i).val = A.site W (revisedCorePair W hm b i) :=
  F.window A a (revisedCoreEndBlock hm b) ha he.symm (revisedCorePair W hm b)
    (fun i ↦ (revisedCorePair_range hm b _).mp ⟨i,rfl⟩)

set_option maxHeartbeats 760000 in
theorem evaluate [DecidableRel Q] (A : RevisedCoreArc Q m) (F : RevisedCoreArc Q n)
    (hW : 0 < W) (hm : 2 ≤ m) (S : Set (Fin L))
    (hS : ∀ i, ¬ revisedCoreEnd i → A.block i ∈ S)
    (a b k : Fin n) (j : Fin m) (ha : ¬ revisedCoreEnd a) (hb : ¬ revisedCoreEnd b)
    (hj : ¬ revisedCoreEnd j)
    (he₀ : A.block (revisedCoreEndBlock hm 0) = F.block a)
    (he₁ : A.block (revisedCoreEndBlock hm 1) = F.block b)
    (hek : A.block j = F.block k)
    (w : ℂ) (ε B : ℝ)
    (h : ∀ t, RevisedCoreEvaluation (openMatrixLaw W m) W (revisedCoreEndMap hm j w t) ε B) :
    RevisedCoreEvaluationOn (revisedCoreAmbientLaw W Q) (F.site W) S a b k w ε B := by
  obtain ⟨r,hr⟩ := A.window F j k hj hek
    (Function.Embedding.subtype (fun i : Site W n ↦ OpenAdjacent k i.1)) (fun i ↦ i.property)
  obtain ⟨c,hc⟩ := A.pair F W hm 0 a ha he₀
  obtain ⟨d,hd⟩ := A.pair F W hm 1 b hb he₁
  let T (t : Fin 2) := revisedCoreEndMap (W:=W) hm j w t ∘ A.pull
  have ht (t : Fin 2) : RevisedCoreUsesRows S (T t) :=
    A.uses hS (revisedCoreEndMap_uses hm j w t)
  have hp := A.preserving W
  refine ⟨fun X ↦ revisedCorePad r c (T 0 X),fun X ↦ revisedCorePad r d (T 1 X),
    fun X Y hXY ↦ congrArg _ (ht 0 X Y hXY),fun X Y hXY ↦ congrArg _ (ht 1 X Y hXY),
    ((h 0).comp hp).pad r c,((h 1).comp hp).pad r d,?_⟩
  filter_upwards [hp.quasiMeasurePreserving.ae (ae_revisedCoreEndMap_eq hW hm j w),
    A.ae_pull_eq W w] with X hX he
  intro v hv
  have hsol := hX (v ∘ A.site W) (fun i hi ↦
    (he i hi v).trans (hv (A.site W i) (hS i.1 hi)))
  have h₀ : (fun p : RevisedCoreIndex W a ↦ (v ∘ F.site W) p.val) ∘ c =
      (v ∘ A.site W) ∘ revisedCorePair W hm 0 :=
    funext fun i ↦ congrArg v (hc i)
  have h₁ : (fun p : RevisedCoreIndex W b ↦ (v ∘ F.site W) p.val) ∘ d =
      (v ∘ A.site W) ∘ revisedCorePair W hm 1 :=
    funext fun i ↦ congrArg v (hd i)
  apply PiLp.ext
  intro i
  rw [PiLp.add_apply,revisedCoreWindow,revisedCoreWindow,revisedCoreWindow,
    revisedCorePad_apply,revisedCorePad_apply,h₀,h₁]
  change v (F.site W i.val) = _
  rw [← show A.site W (r i).val = F.site W i.val from hr i]
  exact congrArg (fun y ↦ y (r i)) hsol

end RevisedCoreArc

theorem RevisedCoreEvaluationOn.swap {μ : Measure (BandMatrix W L)} {e : Site W n ↪ Site W L}
    {S : Set (Fin L)} {a b k : Fin n} {w : ℂ} {ε B : ℝ}
    (h : RevisedCoreEvaluationOn μ e S a b k w ε B) :
    RevisedCoreEvaluationOn μ e S b a k w ε B := by
  obtain ⟨A,D,ha,hd,hA,hD,hsol⟩ := h
  refine ⟨D,A,hd,ha,hD,hA,?_⟩
  filter_upwards [hsol] with X hX
  exact fun v hv ↦ (hX v hv).trans (add_comm _ _)

end NHBandPoisson
