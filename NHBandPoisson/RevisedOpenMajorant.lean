module

public import NHBandPoisson.RevisedOpenExpansion

/-! A coefficientwise version of (C.4). After fixing all row
multiplicities the determinant Cauchy–Schwarz bound loses only the
number of longitudinal slots. Thus a table restriction can be imposed
before comparing a spectral insertion with the centered marks. -/

@[expose] public noncomputable section

open Matrix MvPolynomial Finset
open NHBandPoisson.RevisedRing NHBandPoisson.ColumnPoly
open scoped ComplexOrder MatrixOrder

namespace NHBandPoisson.RevisedOpen

variable {n : ℕ} {f : Fiber n}

theorem Model.hermitian_pos (h : Model f) (A : Finset (Fin (n+1))) (k : Fin (n+1)) :
    (f.hermitian A (Real.sqrt f.q) (f.masked A) k).PosSemidef := by
  rw [hermitian_real h]
  obtain ⟨M,hM⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (realForm_pos h A k).nonneg
  change realForm f A k=Mᴴ*M at hM
  have he : Complex.ofRealHom.mapMatrix (Mᴴ)=(Complex.ofRealHom.mapMatrix M)ᴴ := by
    ext i j
    simp
  rw [hM,map_mul,he]
  exact posSemidef_conjTranspose_mul_self _

theorem Fiber.hermitian_empty (f : Fiber n) (z : ℂ) (d : Fin (n+1) → ℝ) :
    (linearPencil (f.hermitian ∅ z d)).det=
      MvPolynomial.map Complex.ofRealHom (∑ i,C (d i)*f.markedPoly i) := by
  rw [hermitian_pencil,border_mixed]
  simp [Fiber.markedPoly,mixedEntry,cut,quadraticAdj,sum_mul,mul_assoc,RingHom.map_det]

theorem Model.spectral_moment_le (h : Model f) (A : Finset (Fin (n+1))) (r : Fin (n+1) → Fin (n+1)) :
    let z : ℂ := Real.sqrt f.q
    let H := f.hermitian A z (f.masked A) ∘ r
    let G := f.hermitian ∅ z (f.masked A) ∘ r
    (determinantMoment H).re≤(n+1:ℝ)*(determinantMoment G).re := by
  intro z H G
  let γ (i) := (H i 0 0).re
  have hp (i) : (H i).PosSemidef := h.hermitian_pos A (r i)
  have hg (i) : (G i-coordinateMoment 0 (γ i:ℂ)).PosSemidef := by
    have he : G i-coordinateMoment 0 (γ i:ℂ)=f.hermitian ∅ z (f.masked ∅) (r i) := by
      ext e d
      cases e using Fin.cases <;> cases d using Fin.cases <;>
        simp [G,γ,H,Fiber.hermitian,border,coordinateMoment,Fiber.masked]
    rw [he]
    exact h.hermitian_pos ∅ (r i)
  have hm (i) : minorRowMoments H i 0=minorRowMoments G i 0 := by
    funext b
    ext e d
    simp [minorRowMoments,H,G,Fiber.hermitian,border,Fin.succAbove_zero]
  refine (determinantMoment_le_spectral_column_sum H hp 0).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simp_rw [hm]
  exact determinantMoment_spectral_sum_le G 0 γ hg

theorem Model.spectral_diagonal_le (h : Model f) (A : Finset (Fin (n+1))) :
    ColumnPoly.Le (f.spectralPoly A)
      (C (n+1:ℝ)*(∑ i,C (f.masked A i)*f.markedPoly i)) := by
  let z : ℂ := Real.sqrt f.q
  let H := f.hermitian A z (f.masked A)
  let G := f.hermitian ∅ z (f.masked A)
  have hz : f.q=‖z‖^2 := by
    rw [show z=(Real.sqrt f.q:ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt h.radius]
  have hH := f.hermitian_spectral A z hz
  have hG := f.hermitian_empty z (f.masked A)
  intro d
  rw [coeff_C_mul]
  have h₁ : ((linearPencil H).det.coeff d).re=(f.spectralPoly A).coeff d := by
    simp [H,hH,coeff_map]
  have h₂ : ((linearPencil G).det.coeff d).re=(∑ i,C (f.masked A i)*f.markedPoly i).coeff d := by
    simp [G,hG,coeff_map]
  rw [← h₁,← h₂]
  by_cases hd : ∃ r : Fin (n+1) → Fin (n+1),rowDegree r=d
  · obtain ⟨r,rfl⟩ := hd
    have ht : (determinantMoment (H ∘ r)).re ≤ (n+1:ℝ)*(determinantMoment (G ∘ r)).re :=
      h.spectral_moment_le A r
    have he : (∏ b,((rowDegree r b).factorial:ℂ))=
        Complex.ofReal (∏ b,((rowDegree r b).factorial:ℝ)) := by simp
    rw [determinantMoment_eq_coeff,determinantMoment_eq_coeff,he,Complex.re_ofReal_mul,
      Complex.re_ofReal_mul,mul_left_comm (n+1:ℝ)] at ht
    exact le_of_mul_le_mul_left ht (prod_pos fun _ _ ↦ by positivity)
  · simp [linearPencil_coeff_zero H hd,linearPencil_coeff_zero G hd]

theorem Model.masked_le (h : Model f) (A : Finset (Fin (n+1))) (i : Fin (n+1)) :
    f.masked A i≤3*f.W := by
  have hx : f.x i≤1 := by
    rw [h.center]
    exact (div_le_one (h.toRowData.S_pos i)).mpr (h.own i)
  unfold Fiber.masked
  split
  · rw [Fiber.b,Fiber.t,beta_rows]
    by_cases ha : f.a i=0
    · simp [ha]
    have hp : (1:ℝ)≤f.a i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ha
    rw [div_le_iff₀ (zero_lt_one.trans_le hp)]
    exact mul_le_mul_of_nonneg_left (hx.trans hp) (by positivity)
  · positivity

theorem Model.spectral_majorant (h : Model f) (A : Finset (Fin (n+1))) :
    ColumnPoly.Le (f.spectralPoly A)
      (C ((n+1:ℝ)*(3*f.W))*(∑ i,f.markedPoly i)) := by
  refine (h.spectral_diagonal_le A).trans ?_
  intro d
  rw [coeff_C_mul,coeff_C_mul,coeff_sum,coeff_sum,mul_assoc,mul_sum (s:=univ) (a:=(3:ℝ)*f.W)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ ?_) (by positivity)
  rw [coeff_C_mul]
  exact mul_le_mul_of_nonneg_right (h.masked_le A i) (h.marked_nonneg i d)

end NHBandPoisson.RevisedOpen
