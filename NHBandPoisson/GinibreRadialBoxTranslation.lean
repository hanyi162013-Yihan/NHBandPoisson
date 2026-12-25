module

public import NHBandPoisson.GinibreRadialBoxCoordinates

/-! Apply the box contour estimate to the entire Wishart integrand. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "H" => HermitianMatrixCoordinates k

theorem norm_integral_ginibreRadialBox_translate_sub_le (hk : 0 < k)
    (n : ℕ) (P : M → ℂ) (hP : Differentiable ℂ P) (E : M)
    {a b t C : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (ht : 0 < t) (ht' : t < 1)
    (hNear : (k:ℝ)*(2*a+(k:ℝ)^3*b) ≤ 1/2)
    (hFar : (k:ℝ)^2*t+(k:ℝ)^3*b < a)
    (hE : ‖E‖ ≤ b/2) (hC : 0 ≤ C)
    (hBound : ∀ A : M, ‖A‖ ≤ 1+2*a+b → ‖P A‖ ≤ C) :
    let w : ℝ := ((k+n:ℕ):ℝ)
    let K := ((1/2:ℝ)^k)⁻¹^k *
      Real.exp (w*((k:ℝ)*(b+(k:ℝ)^3*b)-(k:ℝ)-ginibreWishartScalarGap t))*C
    ‖(∫ x in ginibreRadialBox k a, ginibreComplexRadialWeight w n P
          (hermitianMatrixOfCoordinates x+E))-
        ∫ x in ginibreRadialBox k a, ginibreComplexRadialWeight w n P
          (hermitianMatrixOfCoordinates x)‖ ≤
      (2*a)^(k*k-1)*(K+K)*((k*k:ℕ):ℝ)*(b/2) := by
  intro w K
  let d := k*k-1
  have hd : d+1=k*k := Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.mul_pos hk hk))
  let e : Fin (d+1) ≃ F × F := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin,Fintype.card_prod,hd])
  let v (j : Fin (d+1)) := ginibreComplexHermitianReadout E (e j)
  let f := ginibreComplexRadialWeight w n P
  let g (z : Fin (d+1) → ℂ) := f ((1:M)+ginibreComplexHermitianMatrix (z ∘ e.symm))
  have hReindex : Differentiable ℂ (fun z : Fin (d+1) → ℂ ↦ z ∘ e.symm) := by
    rw [differentiable_pi]
    exact fun j ↦ differentiable_apply (e.symm j)
  have hg : Differentiable ℂ g := (differentiable_ginibreComplexRadialWeight w n P hP).comp
    ((differentiable_const (c := (1:M))).fun_add
      (differentiable_ginibreComplexHermitianMatrix.comp hReindex))
  have hv (j : Fin (d+1)) : ‖v j‖ ≤ b/2 :=
    ((norm_le_pi_norm (ginibreComplexHermitianReadout E) (e j)).trans
      (norm_ginibreComplexHermitianReadout_le E)).trans hE
  have hFace (x s : Fin (d+1) → ℝ) (hx : ∀ j, x j ∈ Icc (-a) a)
      (hs : ∀ j, s j ∈ Icc (0:ℝ) 1) (hBoundary : ∃ j, x j = -a ∨ x j = a) :
      ‖g (fun j ↦ (x j:ℂ)+0+(s j:ℂ)*v j)‖ ≤ K := by
    let y := x ∘ e.symm
    let z (j : F × F) := (s (e.symm j):ℂ)*v (e.symm j)
    let B := ginibreComplexHermitianMatrix z
    let S := (1:M)+ginibreHermitianRealCoordinates y
    have hY (j : F × F) : |y j| ≤ a := abs_le.mpr (hx (e.symm j))
    have hFaceY : ∃ j : F × F, |y j| = a := by
      obtain ⟨j,hj | hj⟩ := hBoundary
      · refine ⟨e j,?_⟩
        simpa only [y,Function.comp_apply,Equiv.symm_apply_apply,hj,abs_neg,abs_of_pos ha]
      · refine ⟨e j,?_⟩
        simpa only [y,Function.comp_apply,Equiv.symm_apply_apply,hj,abs_of_pos ha]
    have hZ : ‖z‖ ≤ b/2 := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ by
      have hs' := hs (e.symm j)
      unfold z
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hs'.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs'.2).trans (hv _)
    have hB : ‖B‖ ≤ b := by
      calc
        _ ≤ 2*‖z‖ := norm_ginibreComplexHermitianMatrix_le _
        _ ≤ 2*(b/2) := by gcongr
        _ = b := by ring
    have hS : ‖ginibreHermitianRealCoordinates y‖ ≤ 2*a := by
      rw [← ginibreComplexHermitianMatrix_real]
      have h' := (pi_norm_le_iff_of_nonneg ha.le).mpr
        (fun j ↦ show ‖(y j:ℂ)‖ ≤ a by simpa only [Complex.norm_real,Real.norm_eq_abs] using hY j)
      exact (norm_ginibreComplexHermitianMatrix_le _).trans (by gcongr)
    let _ : Nonempty F := ⟨⟨0,hk⟩⟩
    have hM : ‖S+B‖ ≤ 1+2*a+b :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        (norm_one (α := M)).le hS)) hB)
    have hG : g (fun j ↦ (x j:ℂ)+0+(s j:ℂ)*v j) = f (S+B) := by
      have hAdd := (ginibreComplexHermitianMatrixLinear k).map_add
        (fun j ↦ (y j:ℂ)) z
      change ginibreComplexHermitianMatrix (fun j ↦ (y j:ℂ)+z j) =
        ginibreComplexHermitianMatrix (fun j ↦ (y j:ℂ))+B at hAdd
      unfold g S
      simp only [Function.comp_apply,add_zero]
      change f ((1:M)+ginibreComplexHermitianMatrix (fun j ↦ (y j:ℂ)+z j)) = _
      rw [hAdd,ginibreComplexHermitianMatrix_real,add_assoc]
    rw [hG]
    exact (norm_ginibreComplexRadialWeight_face_le n P ha hb ht ht' hNear hFar y hY hFaceY B hB).trans
      (mul_le_mul_of_nonneg_left (hBound _ hM) (by positivity))
  have hBox := norm_ginibreComplexBoxIntegral_translate_sub_le
    (show -a ≤ a by linarith) g hg 0 v hFace
  have hV : ginibreComplexHermitianMatrix (v ∘ e.symm) = E := by
    have h : v ∘ e.symm = ginibreComplexHermitianReadout E := by
      funext j
      simp only [v,Function.comp_apply,Equiv.apply_symm_apply]
    rw [h,ginibreComplexHermitianMatrix_readout]
  have h0 : ginibreComplexHermitianMatrix ((0 : Fin (d+1) → ℂ) ∘ e.symm) = (0:M) :=
    (ginibreComplexHermitianMatrixLinear k).map_zero
  have hSum : (∑ j, ‖v j‖) ≤ ((k*k:ℕ):ℝ)*(b/2) := by
    calc
      _ ≤ ∑ _j : Fin (d+1), b/2 := Finset.sum_le_sum (fun j _ ↦ hv j)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hd]
  rw [zero_add] at hBox
  change ‖ginibreComplexBoxIntegral (-a) a
        (fun z ↦ f ((1:M)+ginibreComplexHermitianMatrix (z ∘ e.symm))) v -
      ginibreComplexBoxIntegral (-a) a
        (fun z ↦ f ((1:M)+ginibreComplexHermitianMatrix (z ∘ e.symm))) 0‖ ≤ _ at hBox
  rw [ginibreComplexBoxIntegral_eq_radialBox e,ginibreComplexBoxIntegral_eq_radialBox e,hV,h0] at hBox
  simp only [add_zero] at hBox
  refine hBox.trans ?_
  have hWidth : a - -a = 2*a := by ring
  have hK : 0 ≤ K := by positivity
  rw [hWidth, mul_assoc ((2*a)^d*(K+K))]
  exact mul_le_mul_of_nonneg_left hSum (by positivity)

end NHBandPoisson
