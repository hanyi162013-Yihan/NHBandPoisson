module

public import NHBandPoisson.PoissonDirectionRingLongEnergy
public import NHBandPoisson.PoissonDirectionConditionalRing
public import NHBandPoisson.RevisedCoreMeanSharp

/-! Section 6.2. The exponential bound on the full ring controls all
interior observations of an arc simultaneously, including arcs passing
through residue zero. The allowed ambient length includes the range
needed for (6.4). -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W L n : ℕ}

theorem RevisedCoreArc.directionEnergy_eq (B : RevisedCoreArc (Adjacent (ℓ:=L)) n)
    (hW : 0 < W) (hL : 3 ≤ L) (i : Site W n) (a : Fin n) (ha : ¬ revisedCoreEnd a)
    (w : ℂ) (X : BandMatrix W L) :
    directionEnergy w (directionColumn (B.site W) i a w X) =
      periodicColumnEnergy w (revisedCoreColumn X w (B.site W i)) (B.block a) := by
  let v := revisedCoreColumn X w (B.site W i)
  let U := directionRingWindow (B.block a) v
  have he : ‖directionColumn (B.site W) i a w X‖^2 = ‖U‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    exact (B.directionEquiv W ha).sum_comp (fun j ↦ ‖U j‖^2)
  rw [directionEnergy,he,show ‖U‖^2 = _ from directionRingWindow_sq hW hL _ v]
  rfl

theorem revisedCore_exponential_arc {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∃ b > 0, ∀ᶠ W : ℕ in atTop,
      ∀ L : ℕ, 4 ≤ L → (L:ℝ) ≤ Real.exp (b*W) → ∀ w ∈ bulk δ,
      ∀ n : ℕ, ∀ B : RevisedCoreArc (Adjacent (ℓ:=L)) n, ∀ i : Site W n,
      matrixLaw W L {X | ∃ a : Fin n, ¬ revisedCoreEnd a ∧
        1-c < directionEnergy w (directionColumn (B.site W) i a w X)} ≤
        ENNReal.ofReal (Real.exp (-b*W)) := by
  obtain ⟨c,hc,b,hb,h⟩ := direction_ring_max_exponential hδ hδ'
  refine ⟨c,hc,b,hb,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with W hW hw L hL hL' w hz n B i
  refine (measure_mono ?_).trans (hW L hL hL' w hz (B.site W i)).2
  rintro X ⟨a,ha,hX⟩
  rw [B.directionEnergy_eq hw (by omega) i a ha] at hX
  exact ⟨B.block a,hX⟩

theorem revisedCore_exponential_ring {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∃ b > 0, ∀ᶠ W : ℕ in atTop,
      ∀ n : ℕ, W ≤ n → n ≤ W^2 → ∀ w ∈ bulk δ,
      ∀ L s : ℕ, ∀ h : s+n ≤ L, L ≤ W^2 → ∀ i : Site W n, ∀ a : Fin n,
      0 < a.val → a.val+1 < n →
      matrixLaw W L {X | 1-c < directionEnergy w
        (directionColumn (boxIntervalSiteEmbedding W s h) i a w X)} ≤
        ENNReal.ofReal (Real.exp (-b*W)) := by
  obtain ⟨c,hc,b,hb,h⟩ := revisedCore_exponential_arc hδ hδ'.le
  refine ⟨c,hc,b,hb,?_⟩
  filter_upwards [h,eventually_ge_atTop 4,revisedCore_absorb_polynomial 2 1 hb]
    with W hW hw hs n hn _ w hz L s h hL i a ha ha'
  have hsize : (L:ℝ) ≤ Real.exp (b*W) := by
    rw [one_mul] at hs
    exact le_trans (by exact_mod_cast hL) hs
  refine (measure_mono ?_).trans
    (hW L (by omega) hsize w hz n (RevisedCoreArc.periodic s h) i)
  exact fun _ hX ↦ ⟨a,by unfold revisedCoreEnd; omega,hX⟩

end NHBandPoisson
