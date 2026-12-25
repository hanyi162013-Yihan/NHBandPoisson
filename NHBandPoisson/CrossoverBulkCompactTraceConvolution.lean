module

public import NHBandPoisson.CrossoverBulkCompactTraceStencils
public import NHBandPoisson.CrossoverBulkMixedKernel

/-! A pair of finite angular stencils can be absorbed into the
scalar convolution kernel for the empirical matrix traces. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Fin.CommRing

namespace NHBandPoisson

variable {l k : ℕ} {A B : Type*} [Fintype A] [Fintype B]
local notation "J" => Fin (l+1)
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ

set_option maxHeartbeats 4500000 in
theorem crossoverBulkCompactTraceLag_stencilPair_readout (c : A→ℂ) (d : B→ℂ)
    (s : A→J) (t : B→J) (Y : J→M) (h : J) :
    (∑ i : J,((∑ u,c u • Y (i+s u))*(∑ v,d v • Y (i+h+t v))).trace)=
      ∑ u,∑ v,(c u*d v)*crossoverBulkCompactTraceLag Y (h+(t v-s u)) := by
  have hExpand (h i : J) :
      ((∑ u,c u • Y (i+s u))*(∑ v,d v • Y (i+h+t v))).trace =
        ∑ p : A×B,(c p.1*d p.2)*(Y (i+s p.1)*Y (i+h+t p.2)).trace := by
    simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.trace_smul,smul_eq_mul,Fintype.sum_prod_type,mul_assoc,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
  have hShift (h u v : J) :
      (∑ i : J,(Y (i+u)*Y (i+h+v)).trace)=crossoverBulkCompactTraceLag Y (h+(v-u)) := by
    rw [← Equiv.sum_comp (Equiv.addRight (-u)) (fun i : J ↦ (Y (i+u)*Y (i+h+v)).trace)]
    unfold crossoverBulkCompactTraceLag
    apply Finset.sum_congr rfl
    intro i _
    simp only [Equiv.coe_addRight]
    rw [show i + -u + u=i by abel,show i + -u + h + v=i+(h+(v-u)) by abel]
  simp only [hExpand,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,hShift]

set_option maxHeartbeats 4500000 in
theorem crossoverBulkCompactTraceLag_stencilPair_eq (a : J→ℂ) (c : A→ℂ) (d : B→ℂ)
    (s : A→J) (t : B→J) (Y : J→M) :
    (∑ h,a h*∑ i : J,((∑ u,c u • Y (i+s u))*(∑ v,d v • Y (i+h+t v))).trace)=
      ∑ h,crossoverBulkMixedStencilKernel a c d s t h*crossoverBulkCompactTraceLag Y h := by
  have hExpand (h i : J) :
      ((∑ u,c u • Y (i+s u))*(∑ v,d v • Y (i+h+t v))).trace =
        ∑ p : A×B,(c p.1*d p.2)*(Y (i+s p.1)*Y (i+h+t p.2)).trace := by
    simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.trace_smul,smul_eq_mul,Fintype.sum_prod_type,mul_assoc,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
  simp_rw [hExpand]
  have hShift (h u v : J) :
      (∑ i : J,(Y (i+u)*Y (i+h+v)).trace)=crossoverBulkCompactTraceLag Y (h+(v-u)) := by
    rw [← Equiv.sum_comp (Equiv.addRight (-u)) (fun i : J ↦ (Y (i+u)*Y (i+h+v)).trace)]
    unfold crossoverBulkCompactTraceLag
    apply Finset.sum_congr rfl
    intro i _
    simp only [Equiv.coe_addRight]
    rw [show i + -u + u=i by abel,show i + -u + h + v=i+(h+(v-u)) by abel]
  have hOrder (h : J) :
      (∑ i : J,∑ p : A×B,(c p.1*d p.2)*(Y (i+s p.1)*Y (i+h+t p.2)).trace)=
      ∑ p : A×B,(c p.1*d p.2)*crossoverBulkCompactTraceLag Y (h+(t p.2-s p.1)) := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,hShift]
  simp only [hOrder,Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold crossoverBulkMixedStencilKernel
  conv_rhs => simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Equiv.sum_comp (Equiv.addRight (s p.1-t p.2)) (fun h : J ↦
    a h*((c p.1*d p.2)*crossoverBulkCompactTraceLag Y (h+(t p.2-s p.1))))]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Equiv.coe_addRight]
  rw [show j+(s p.1-t p.2)+(t p.2-s p.1)=j by abel]
  ring

end NHBandPoisson
