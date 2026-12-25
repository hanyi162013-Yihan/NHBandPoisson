module

public import NHBandPoisson.PoissonDirectionRows
public import NHBandPoisson.PoissonDirectionWitness

/-! The restrictions of the columns of one reference inverse span the local
solution space for every refresh of that block. Reading back the homogeneous
rows proves independence except possibly at the pin. Nonvanishing of the
source column settles the last coordinate. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n L : ℕ}

variable {m : ℕ} {p : Fin (m+1)} {a : Fin n} {i : Site W n}


def DirectionSupported (e : Site W n ↪ Site W L) (a : Fin n) (T : BandMatrix W L) : Prop :=
  ∀ (y : Fin W) (j : Site W L), j ∉ range (directionRestrict e a) → T (e (a,y)) j = 0

namespace DirectionRows

variable (R : DirectionRows i a p) (e : Site W n ↪ Site W L) (T : BandMatrix W L)

def generator (R : DirectionRows i a p) (e : Site W n ↪ Site W L) (T : BandMatrix W L) : Matrix (RevisedCoreIndex W a) (Fin (m+1)) ℂ :=
  T⁻¹.submatrix (directionRestrict e a) (R.global e)

def equations (R : DirectionRows i a p) (e : Site W n ↪ Site W L) (T : BandMatrix W L) : Matrix (RowOffPin p) (RevisedCoreIndex W a) ℂ :=
  T.submatrix (fun j : RowOffPin p ↦ R.global e j.val) (directionRestrict e a)

theorem equations_apply (hT : DirectionSupported e a T) (v : BandVector W L) :
    R.equations e T *ᵥ (v ∘ directionRestrict e a) =
    fun j ↦ (T *ᵥ v) (R.global e j.val) := by
  funext j
  apply Fintype.sum_of_injective (directionRestrict e a) (directionRestrict e a).injective
  · intro z hz
    change T (e (R.sites j.val)) z * v z = 0
    rw [R.site j,hT _ z hz,zero_mul]
  · exact fun _ ↦ rfl

theorem equations_generator (hT : DirectionSupported e a T) (ht : T.det ≠ 0)
    (j : RowOffPin p) (k : Fin (m+1)) :
    (R.equations e T * R.generator e T) j k = if j.val = k then 1 else 0 := by
  have he := congrFun (R.equations_apply e T hT (T⁻¹.col (R.global e k))) j
  change (R.equations e T * R.generator e T) j k =
    (T * T⁻¹) (R.global e j.val) (R.global e k) at he
  rw [he,Matrix.mul_nonsing_inv T (isUnit_iff_ne_zero.mpr ht),Matrix.one_apply]
  simp only [(R.global e).injective.eq_iff]

theorem generator_injective (hT : DirectionSupported e a T) (ht : T.det ≠ 0)
    (hpin : T⁻¹ (e (a,i.2)) (e i) ≠ 0) :
    Function.Injective (R.generator e T).mulVec := by
  have h0 (v : Fin (m+1) → ℂ) (hv : R.generator e T *ᵥ v = 0) : v = 0 := by
    have hj (j : RowOffPin p) : v j.val = 0 := by
      have h := congrFun (congrArg (R.equations e T).mulVec hv) j
      rw [Matrix.mulVec_mulVec,Matrix.mulVec_zero] at h
      simpa [Matrix.mulVec,dotProduct,R.equations_generator e T hT ht] using h
    have hp : v p = 0 := by
      have h := congrFun hv (directionCenter a i.2)
      simp only [Matrix.mulVec,dotProduct] at h
      rw [direction_split_sum p] at h
      simp only [hj,mul_zero,Finset.sum_const_zero,add_zero,Pi.zero_apply] at h
      have hne : R.generator e T (directionCenter a i.2) p ≠ 0 := by
        rw [generator,Matrix.submatrix_apply,R.pin_global]
        exact hpin
      exact (mul_eq_zero.mp h).resolve_left hne
    funext j
    by_cases h : j = p
    · subst j
      exact hp
    · exact hj ⟨j,h⟩
  intro u v h
  apply sub_eq_zero.mp
  exact h0 _ (by rw [Matrix.mulVec_sub,h,sub_self])

theorem generator_span (ht : T.det ≠ 0) (u : BandVector W L)
    (hu : ∀ j, j ∉ range (R.global e) → (T *ᵥ u) j = 0) :
    ∃ v, u ∘ directionRestrict e a = R.generator e T *ᵥ v := by
  refine ⟨(T *ᵥ u) ∘ R.global e,?_⟩
  have he : T⁻¹ *ᵥ (T *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht),Matrix.one_mulVec]
  funext j
  symm
  refine Eq.trans ?_ (congrFun he (directionRestrict e a j))
  apply Fintype.sum_of_injective (R.global e) (R.global e).injective
  · intro k hk
    simp [hu k hk]
  · exact fun _ ↦ rfl

end DirectionRows

end NHBandPoisson

