module

public import NHBandPoisson.RevisedCoreProjectiveCompare
public import NHBandPoisson.RevisedCoreIntervalEstimate

/-! A single frame lifts all solutions from the refreshed block to the
whole path. It is fixed before either the centered or shifted rows are
sampled. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {W n m : ℕ} {p : Fin (m+1)} {a : Fin n} {i : Site W n}
local notation "E" => (Function.Embedding.refl (Site W n))
local notation "C" => Fin (m+1)

theorem revisedCore_frame_change {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (D V : Matrix I J ℂ) (hd : Function.Injective D.mulVec) (hv : Vᴴ * V = 1)
    (h : ∀ x, ∃ y, D *ᵥ x = V *ᵥ y) :
    ∃ G : Matrix J J ℂ, IsUnit G.det ∧ D = V * G := by
  let G := Vᴴ * D
  have he : D = V * G := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    change D *ᵥ x = (V * G) *ᵥ x
    obtain ⟨y,hy⟩ := h x
    unfold G
    rw [← Matrix.mulVec_mulVec x V,← Matrix.mulVec_mulVec x Vᴴ,hy,
      Matrix.mulVec_mulVec y Vᴴ,hv,Matrix.one_mulVec]
  refine ⟨G,?_,he⟩
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  apply hd
  rw [he,← Matrix.mulVec_mulVec x V G,← Matrix.mulVec_mulVec y V G,hxy]

namespace DirectionRows

variable (R : DirectionRows i a p)

theorem revisedCore_card (R : DirectionRows i a p) : m ≤ W := by
  have h := Fintype.card_le_of_injective _ R.row_injective
  have he := direction_split_sum p (fun _ ↦ (1:ℕ))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at he h
  omega

def revisedCoreFull (R : DirectionRows i a p) (T : BandMatrix W n) :
    Matrix (Site W n) C ℂ := T⁻¹.submatrix id R.sites

theorem revisedCore_full_span (T : BandMatrix W n) (ht : T.det ≠ 0) (Y : BandMatrix W n)
    (hy : (directionRefresh a (T,Y)).det ≠ 0) :
    ∃ v, (directionRefresh a (T,Y))⁻¹.col i = R.revisedCoreFull T *ᵥ v := by
  let D := directionRefresh a (T,Y)
  let u := D⁻¹.col i
  have hh (j : Site W n) (hj : j ∉ range R.sites) : (T *ᵥ u) j = 0 := by
    have hn : j.1 ≠ a := by
      intro he
      obtain ⟨k,hk⟩ := R.cover j.2
      exact hj ⟨k,hk.trans (Prod.ext he.symm rfl)⟩
    have hi : j ≠ i := fun he ↦ hj ⟨p,R.pin.trans he.symm⟩
    have he : T j = D j := by funext k; simp [D,directionRefresh,hn]
    change T j ⬝ᵥ u = 0
    rw [he]
    change (D * D⁻¹) j i = 0
    rw [Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr hy),Matrix.one_apply_ne hi]
  refine ⟨(T *ᵥ u) ∘ R.sites,?_⟩
  have he : T⁻¹ *ᵥ (T *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht),Matrix.one_mulVec]
  funext j
  refine (congrFun he j).symm.trans ?_
  symm
  apply Fintype.sum_of_injective R.sites R.sites.injective
  · intro k hk
    simp [hh k hk]
  · exact fun _ ↦ rfl

theorem revisedCore_frame (T : BandMatrix W n) (ht : T.det ≠ 0)
    (w : ℂ) (hi : Function.Injective (R.generator E T).mulVec) :
    ∃ (H : Matrix (Site W n) C ℂ) (b : C → ℝ),
    let V := H.submatrix (directionRestrict E a) id
    Vᴴ*V = 1 ∧ (∀ j, 0 ≤ b j) ∧ DirectionSpectrum W (R.shift w V) b ∧
    (∀ v, directionAverage b v ≤ directionEnergy w (WithLp.toLp 2 (V *ᵥ v))) ∧
    ∀ Y, (directionRefresh a (T,Y)).det ≠ 0 →
      ∃ v, (directionRefresh a (T,Y))⁻¹.col i = H *ᵥ v := by
  obtain ⟨V,b,hV,hb,hM,hE,hspan⟩ := R.frame w _ hi
  obtain ⟨G,hG,he⟩ := revisedCore_frame_change _ V hi hV hspan
  let H := R.revisedCoreFull T * G⁻¹
  have h : H.submatrix (directionRestrict E a) id = V := by
    change R.generator E T * G⁻¹ = V
    rw [he,Matrix.mul_nonsing_inv_cancel_right _ _ hG]
  refine ⟨H,b,?_⟩
  dsimp only
  rw [h]
  refine ⟨hV,hb,hM,hE,fun Y hy ↦ ?_⟩
  obtain ⟨v,hv⟩ := R.revisedCore_full_span T ht Y hy
  refine ⟨G *ᵥ v,?_⟩
  unfold H
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul_cancel_right _ _ hG,hv]

theorem revisedCore_kernel (T Y : BandMatrix W n) (w : ℂ)
    (hs : DirectionSupported E a (shiftedBandMatrix Y w))
    (H : Matrix (Site W n) C ℂ)
    (v : C → ℂ)
    (ht : (directionRefresh a (T,shiftedBandMatrix Y w)).det ≠ 0)
    (hv : (directionRefresh a (T,shiftedBandMatrix Y w))⁻¹.col i = H *ᵥ v) :
    let V := H.submatrix (directionRestrict E a) id
    v ≠ 0 ∧ (R.noise E V Y + R.shift w V) *ᵥ v = 0 := by
  intro V
  let D := directionRefresh a (T,shiftedBandMatrix Y w)
  have h (j : Site W n) : (D *ᵥ D⁻¹.col i) j = if j=i then 1 else 0 := by
    change (D*D⁻¹) j i = _
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht),Matrix.one_apply]
  change D⁻¹.col i = H *ᵥ v at hv
  constructor
  · intro hz
    have hh := h i
    rw [hv,hz,Matrix.mulVec_zero,Matrix.mulVec_zero] at hh
    simp at hh
  have he : V *ᵥ v = D⁻¹.col i ∘ directionRestrict E a := by rw [hv]; rfl
  rw [R.noise_add_shift,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,he,R.equations_apply _ _ hs]
  have h₀ : (fun j : RowOffPin p ↦
      (shiftedBandMatrix Y w *ᵥ D⁻¹.col i) (R.global E j.val)) = 0 := by
    funext j
    have hn : R.sites j.val ≠ i := fun he ↦ j.property (R.sites.injective (he.trans R.pin.symm))
    have he' : shiftedBandMatrix Y w (R.sites j.val) = D (R.sites j.val) := by
      funext k
      simp [D,directionRefresh,R.block j]
    change shiftedBandMatrix Y w (R.sites j.val) ⬝ᵥ D⁻¹.col i = 0
    rw [he']
    exact (h (R.sites j.val)).trans (ite_eq_right hn)
  rw [h₀,smul_zero]

end DirectionRows

end NHBandPoisson
