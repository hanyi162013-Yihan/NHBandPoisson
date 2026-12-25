module

public import NHBandPoisson.AlignedJacobian
public import NHBandPoisson.OpenBox

/-! The only linear dependency between the two constraints on an
open-path matrix with aligned positive left and right mass profiles. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

variable {W n : ℕ}

theorem exists_scalar_jointOpenConstraintRelation
    (a : Fin W) (u t : Fin (n+1) → ℝ) (hu : ∀ i, 0<u i) (ht : ∀ i, 0<t i)
    (α β : BandVector W (n+1))
    (h : ∀ p q : Site W (n+1), OpenAdjacent p.1 q.1 →
      α p*alignedVector a t q+alignedVector a u p*β q=0) :
    ∃ c : ℂ, α=c • alignedVector a u ∧ β=(-c) • alignedVector a t := by
  let U (b : Fin (n+1)) := (Real.sqrt (u b):ℂ)
  let T (b : Fin (n+1)) := (Real.sqrt (t b):ℂ)
  have hU (b : Fin (n+1)) : U b≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (hu b)).ne'
  have hT (b : Fin (n+1)) : T b≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (ht b)).ne'
  have hAlignedU (b : Fin (n+1)) : alignedVector a u (b,a)=U b := by simp [alignedVector,U]
  have hAlignedT (b : Fin (n+1)) : alignedVector a t (b,a)=T b := by simp [alignedVector,T]
  have hOff (b : Fin (n+1)) (j : Fin W) (hj : j≠a) : α (b,j)=0 ∧ β (b,j)=0 := by
    have h₁ := h (b,j) (b,a) (Or.inl rfl)
    have h₂ := h (b,a) (b,j) (Or.inl rfl)
    have hu₀ : alignedVector a u (b,j)=0 := by simp [alignedVector,Pi.single_eq_of_ne hj]
    have ht₀ : alignedVector a t (b,j)=0 := by simp [alignedVector,Pi.single_eq_of_ne hj]
    rw [hAlignedT,hu₀,zero_mul,add_zero] at h₁
    rw [ht₀,hAlignedU,mul_zero,zero_add] at h₂
    exact ⟨(mul_eq_zero.mp h₁).resolve_right (hT b),(mul_eq_zero.mp h₂).resolve_left (hU b)⟩
  let x (b : Fin (n+1)) := α (b,a)/U b
  let y (b : Fin (n+1)) := β (b,a)/T b
  have hx (b : Fin (n+1)) : α (b,a)=x b*U b := by
    dsimp [x]
    exact (div_mul_cancel₀ _ (hU b)).symm
  have hy (b : Fin (n+1)) : β (b,a)=y b*T b := by
    dsimp [y]
    exact (div_mul_cancel₀ _ (hT b)).symm
  have hSum (b c : Fin (n+1)) (hAdj : OpenAdjacent b c) : x b+y c=0 := by
    have hh := h (b,a) (c,a) hAdj
    rw [hAlignedT,hAlignedU,hx,hy] at hh
    have he : (x b+y c)*(U b*T c)=0 := by linear_combination hh
    exact (mul_eq_zero.mp he).resolve_right (mul_ne_zero (hU b) (hT c))
  have hOpp (b : Fin (n+1)) : y b= -x b := by linear_combination hSum b b (Or.inl rfl)
  have hConst (k : ℕ) (hk : k<n+1) : x ⟨k,hk⟩=x 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      let b : Fin (n+1) := ⟨k,by omega⟩
      let c : Fin (n+1) := ⟨k+1,hk⟩
      have hh := hSum b c (Or.inr (Or.inl rfl))
      rw [hOpp c] at hh
      change x c=x 0
      exact ((sub_eq_zero.mp hh).symm).trans (ih b.isLt)
  let c := x 0
  refine ⟨c,?_,?_⟩
  · funext p
    obtain ⟨b,j⟩ := p
    by_cases hj : j=a
    · subst j
      rw [hx,hConst b.val b.isLt,Pi.smul_apply,hAlignedU,smul_eq_mul]
    · have hh : alignedVector a u (b,j)=0 := by simp [alignedVector,Pi.single_eq_of_ne hj]
      rw [Pi.smul_apply,hh,smul_zero,(hOff b j hj).1]
  · funext p
    obtain ⟨b,j⟩ := p
    by_cases hj : j=a
    · subst j
      rw [hy,hOpp,hConst b.val b.isLt,Pi.smul_apply,hAlignedT,smul_eq_mul]
    · have hh : alignedVector a t (b,j)=0 := by simp [alignedVector,Pi.single_eq_of_ne hj]
      rw [Pi.smul_apply,hh,smul_zero,(hOff b j hj).2]

end NHBandPoisson
