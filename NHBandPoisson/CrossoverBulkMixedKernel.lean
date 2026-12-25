module

public import NHBandPoisson.CrossoverBulkPositiveMixedGaussian

/-! Finite local shifts of two trace fields can be absorbed in the
cyclic lag kernel. This operation preserves the sum of absolute coefficients. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Fin.CommRing

namespace NHBandPoisson

variable {l : ℕ} {A B : Type*} [Fintype A] [Fintype B]
local notation "J" => Fin (l+1)

theorem crossoverBulkMixedScalarLag_shift_both (a : J→ℂ) (x y : J→ℝ) (s t : J) :
    crossoverBulkMixedScalarLag a (fun i ↦ x (i+s)) (fun i ↦ y (i+t))=
      crossoverBulkMixedScalarLag (fun h ↦ a (h+(s-t))) x y := by
  unfold crossoverBulkMixedScalarLag
  conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight (s-t))]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  simp only [Equiv.coe_addRight]
  congr 1
  conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight (-s))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Equiv.coe_addRight,add_assoc,neg_add_cancel,add_zero]
  have h : i+(-s+(h+(s-t+t)))=i+h := by abel
  rw [h]

def crossoverBulkMixedStencilKernel (a : J→ℂ) (c : A→ℂ) (d : B→ℂ)
    (s : A→J) (t : B→J) (h : J) : ℂ :=
  ∑ p : A×B,c p.1*d p.2*a (h+(s p.1-t p.2))

theorem norm_sum_crossoverBulkMixedStencilKernel_le (a : J→ℂ) (c : A→ℂ) (d : B→ℂ)
    (s : A→J) (t : B→J) :
    (∑ h,‖crossoverBulkMixedStencilKernel a c d s t h‖)≤
      ((∑ p,‖c p‖)*(∑ p,‖d p‖))*(∑ h,‖a h‖) := by
  calc
    _ ≤ ∑ h : J,∑ p : A×B,‖c p.1*d p.2*a (h+(s p.1-t p.2))‖ := Finset.sum_le_sum fun h _ ↦ norm_sum_le _ _
    _ = _ := by
      simp only [norm_mul]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum]
      have h (p : A×B) : (∑ j : J,‖a (j+(s p.1-t p.2))‖)=∑ j,‖a j‖ :=
        Equiv.sum_comp (Equiv.addRight (s p.1-t p.2)) (fun j ↦ ‖a j‖)
      simp only [h,← Finset.sum_mul,Fintype.sum_prod_type,← Finset.mul_sum]

set_option maxHeartbeats 4800000 in
theorem crossoverBulkMixedScalarLag_finite_stencils_eq (a : J→ℂ) (c : A→ℂ) (d : B→ℂ)
    (s : A→J) (t : B→J) (x y : J→ℝ) :
    (∑ h,a h*∑ i : J,(∑ u,c u*(x (i+s u):ℂ))*(∑ v,d v*(y (i+h+t v):ℂ)))=
      crossoverBulkMixedScalarLag (crossoverBulkMixedStencilKernel a c d s t) x y := by
  have h (i h : J) : (∑ u,c u*(x (i+s u):ℂ))*(∑ v,d v*(y (i+h+t v):ℂ))=
      ∑ p : A×B,(c p.1*(x (i+s p.1):ℂ))*(d p.2*(y (i+h+t p.2):ℂ)) := by
    rw [Finset.sum_mul]
    simp only [Fintype.sum_prod_type,Finset.mul_sum]
  simp_rw [h]
  have hOrder (j : J) :
      (∑ i : J,∑ p : A×B,(c p.1*(x (i+s p.1):ℂ))*(d p.2*(y (i+j+t p.2):ℂ)))=
        ∑ p : A×B,∑ i : J,(c p.1*(x (i+s p.1):ℂ))*(d p.2*(y (i+j+t p.2):ℂ)) := Finset.sum_comm
  simp only [hOrder,Finset.mul_sum]
  rw [Finset.sum_comm]
  have hPair (p : A×B) :
      (∑ h : J,∑ i : J,a h*((c p.1*(x (i+s p.1):ℂ))*(d p.2*(y (i+h+t p.2):ℂ))))=
        c p.1*d p.2*crossoverBulkMixedScalarLag a (fun i ↦ x (i+s p.1)) (fun i ↦ y (i+t p.2)) := by
    unfold crossoverBulkMixedScalarLag
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hPair,crossoverBulkMixedScalarLag_shift_both]
  unfold crossoverBulkMixedScalarLag crossoverBulkMixedStencilKernel
  conv_lhs => simp only [Finset.mul_sum]
  have hTerm (j : J) :
      (∑ p : A×B,c p.1*d p.2*a (j+(s p.1-t p.2)))*(∑ i : J,(x i:ℂ)*(y (i+j):ℂ))=
        ∑ p : A×B,∑ i : J,(c p.1*d p.2*a (j+(s p.1-t p.2)))*((x i:ℂ)*(y (i+j):ℂ)) := by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp_rw [hTerm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end NHBandPoisson
