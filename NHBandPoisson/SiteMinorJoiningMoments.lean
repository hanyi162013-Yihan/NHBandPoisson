module

public import NHBandPoisson.RingDeletedBlockDecay
public import NHBandPoisson.ShortenedBlockMoment

/-! Average the directed joining block in the terms entering the
shortened block of a single-site minor. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem shortenedJoiningCol_eq_submatrix (T : BandMatrix W ℓ) (a : Site W ℓ)
    (u : DeletedBlock a.1) :
    shortenedJoiningCol T a u =
      (extractBlock T u.val a.1).submatrix id (Function.Embedding.subtype _) := rfl

theorem shortenedJoiningRow_eq_submatrix (T : BandMatrix W ℓ) (a : Site W ℓ)
    (u : DeletedBlock a.1) :
    shortenedJoiningRow T a u =
      (extractBlock T a.1 u.val).submatrix (Function.Embedding.subtype _) id := rfl

theorem shortenedJoiningCol_shifted (A : BandMatrix W ℓ) (z : ℂ)
    (a : Site W ℓ) (u : DeletedBlock a.1) :
    shortenedJoiningCol (shiftedBandMatrix A z) a u=shortenedJoiningCol A a u := by
  simp only [shortenedJoiningCol_eq_submatrix,extractBlock_shiftedBandMatrix_of_ne A z u.property]

theorem shortenedJoiningRow_shifted (A : BandMatrix W ℓ) (z : ℂ)
    (a : Site W ℓ) (u : DeletedBlock a.1) :
    shortenedJoiningRow (shiftedBandMatrix A z) a u=shortenedJoiningRow A a u := by
  simp only [shortenedJoiningRow_eq_submatrix,extractBlock_shiftedBandMatrix_of_ne A z u.property.symm]

theorem deletedBlockGreen_eq_of_bondExterior {A B : BandMatrix W ℓ} {a u v : Fin ℓ}
    (h : bondExteriorEq u v A B) (ha : u=a ∨ v=a) (z : ℂ) (b c : DeletedBlock a) :
    deletedBlockGreen (shiftedBandMatrix A z) a b c = deletedBlockGreen (shiftedBandMatrix B z) a b c := by
  apply congrArg (fun T : Matrix (DeletedBlockSite W a) (DeletedBlockSite W a) ℂ ↦
    deletedBlockExtract T⁻¹ b c)
  ext i j
  change shiftedBandMatrix A z (deletedBlockSiteEmbedding W a i) (deletedBlockSiteEmbedding W a j) =
    shiftedBandMatrix B z (deletedBlockSiteEmbedding W a i) (deletedBlockSiteEmbedding W a j)
  simp only [shiftedBandMatrix,Matrix.sub_apply]
  rcases ha with rfl | rfl
  · rw [h _ _ (Or.inl i.1.property)]
  · rw [h _ _ (Or.inr j.1.property)]

theorem measurable_shortenedJoiningCol (a : Site W ℓ) (u : DeletedBlock a.1) :
    Measurable (fun A : BandMatrix W ℓ ↦ shortenedJoiningCol A a u) :=
  (continuous_id.matrix_submatrix (blockSiteEmbedding W u.val) (shortenedBlockSite a)).measurable

theorem measurable_shortenedJoiningRow (a : Site W ℓ) (u : DeletedBlock a.1) :
    Measurable (fun A : BandMatrix W ℓ ↦ shortenedJoiningRow A a u) :=
  (continuous_id.matrix_submatrix (shortenedBlockSite a) (blockSiteEmbedding W u.val)).measurable

theorem lintegral_shortenedJoiningCol_mul_le (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (hW : 0 < W) (z : ℂ) (a : Site W ℓ) (b u : DeletedBlock a.1)
    (hP : ∀ i j : Fin W, P ((u.val,i),(a.1,j))) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (∫⁻ A, squareMassPower p (deletedBlockGreen (shiftedBandMatrix A z) a.1 b u * shortenedJoiningCol A a u)
      ∂supportedBoxLaw P) ≤ ENNReal.ofReal (2*(W : ℝ)) *
      ∫⁻ A, squareMassPower p (deletedBlockGreen (shiftedBandMatrix A z) a.1 b u) ∂supportedBoxLaw P := by
  let G (A : BandMatrix W ℓ) := squareMassPower p (deletedBlockGreen (shiftedBandMatrix A z) a.1 b u)
  have hG : Measurable G := (measurable_squareMassPower p).comp (measurable_deletedBlockGreen z a.1 b u)
  refine le_trans (lintegral_mono fun A ↦ ?_) (lintegral_supportedBoxBond_weighted_le P hW u.val a.1 hP hp hp'
    G hG (fun A B h ↦ congrArg (squareMassPower p) (deletedBlockGreen_eq_of_bondExterior h (Or.inr rfl) z b u)))
  refine (squareMassPower_mul_le hp _ _).trans ?_
  rw [mul_comm]
  apply mul_le_mul_left
  rw [shortenedJoiningCol_eq_submatrix]
  exact squareMassPower_submatrix_le hp _ (Function.Embedding.refl _) (Function.Embedding.subtype _)

theorem lintegral_shortenedJoiningRow_mul_le (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (hW : 0 < W) (z : ℂ) (a : Site W ℓ) (b u : DeletedBlock a.1)
    (hP : ∀ i j : Fin W, P ((a.1,i),(u.val,j))) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (∫⁻ A, squareMassPower p (shortenedJoiningRow A a u * deletedBlockGreen (shiftedBandMatrix A z) a.1 u b)
      ∂supportedBoxLaw P) ≤ ENNReal.ofReal (2*(W : ℝ)) *
      ∫⁻ A, squareMassPower p (deletedBlockGreen (shiftedBandMatrix A z) a.1 u b) ∂supportedBoxLaw P := by
  let G (A : BandMatrix W ℓ) := squareMassPower p (deletedBlockGreen (shiftedBandMatrix A z) a.1 u b)
  have hG : Measurable G := (measurable_squareMassPower p).comp (measurable_deletedBlockGreen z a.1 u b)
  refine le_trans (lintegral_mono fun A ↦ ?_) (lintegral_supportedBoxBond_weighted_le P hW a.1 u.val hP hp hp'
    G hG (fun A B h ↦ congrArg (squareMassPower p) (deletedBlockGreen_eq_of_bondExterior h (Or.inl rfl) z u b)))
  refine (squareMassPower_mul_le hp _ _).trans ?_
  apply mul_le_mul_left
  rw [shortenedJoiningRow_eq_submatrix]
  exact squareMassPower_submatrix_le hp _ (Function.Embedding.subtype _) (Function.Embedding.refl _)

end NHBandPoisson
