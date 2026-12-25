module

public import NHBandPoisson.RevisedOpenAllocation

/-! Sum the conditional allocation estimate over one common finite set
of multiplicities. The designated cells depend on the multiplicity but
are independent of the forced counts. -/

@[expose] public noncomputable section

open Finset MvPolynomial
open NHBandPoisson.RevisedRing

namespace NHBandPoisson.RevisedOpen

variable {W n : ℕ} [NeZero n] {P : Fin n → Fin n → Prop} [DecidableRel P]
  {physical : Finset (Fin n)} {q t : ℝ}

omit [NeZero n] in
theorem multiWeight_sum (q : ℝ) (h : (Fin n → Fin W) → MvPolynomial (Fin n) ℝ)
    (χ : (Fin n → Fin W) → Table (Fin n) → ℝ) :
    (∑ l,multiWeight q l * functional P (capacity l) (fun i ↦ capacity l i-1) (χ l) (h l)) =
      ∑ d∈univ.biUnion (fun l ↦ (h l).support),
        ∑ l,multiWeight q l * ((h l).coeff d * mass P (capacity l) (fun i ↦ capacity l i-1) (χ l) d) := by
  classical
  rw [sum_comm (s:=univ.biUnion (fun l ↦ (h l).support))]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [← mul_sum]
  congr 1
  let D := univ.biUnion fun l ↦ (h l).support
  have hd : (h l).support⊆D := fun _ h' ↦ mem_biUnion.mpr ⟨l,mem_univ _,h'⟩
  conv_lhs => rw [(h l).as_sum,map_sum]
  simp_rw [on_monomial]
  refine sum_subset hd fun d _ hd' ↦ ?_
  rw [notMem_support_iff.mp hd',zero_mul]

theorem compare_allocations (hs : BandShape P physical)
    (h : (Fin n → Fin W) → MvPolynomial (Fin n) ℝ)
    (χ : (Fin n → Fin W) → Table (Fin n) → ℝ)
    (hc : ∀ l d,(h l).coeff d ≠ 0 → ∃ r : Fin n → Fin n,rowDegree r=d ∧ ∀ j,P (r j) j)
    (hm : ∀ d r,rowDegree r=d → (∀ j,P (r j) j) →
      (∑ x∈carrier P W,weight q r (fun l ↦ (h l).coeff d) x * χ x.1 (remove r x.2)) ≤
        t * ∑ x∈carrier P W,weight q r (fun l ↦ (h l).coeff d) x) :
    (∑ l,multiWeight q l * functional P (capacity l) (fun i ↦ capacity l i-1) (χ l) (h l)) ≤
      t * ∑ l,multiWeight q l * functional P (capacity l) (fun i ↦ capacity l i-1) (fun _ ↦ 1) (h l) := by
  rw [multiWeight_sum q h χ,multiWeight_sum q h (fun _ _ ↦ 1),mul_sum]
  refine sum_le_sum fun d hd ↦ ?_
  obtain ⟨l,_,hl⟩ := mem_biUnion.mp hd
  obtain ⟨r,rfl,hr⟩ := hc l d (mem_support_iff.mp hl)
  let a := fun l ↦ (h l).coeff (rowDegree r)
  rw [allocated_mass hs hr q a χ,allocated_mass hs hr q a (fun _ _ ↦ 1),mul_left_comm t]
  simp only [mul_one]
  exact mul_le_mul_of_nonneg_left (hm _ r rfl hr) (allocationScale_pos _ _ _).le

end NHBandPoisson.RevisedOpen
