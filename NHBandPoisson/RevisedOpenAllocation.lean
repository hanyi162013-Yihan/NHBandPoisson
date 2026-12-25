module

public import NHBandPoisson.RevisedRingLocal

/-! Restore the equal margins using one designated cell in each
column. The product of Poisson and multinomial probabilities differs
from the original forced-count weight by one table-independent factor. -/

@[expose] public noncomputable section

open Finset MvPolynomial
open NHBandPoisson.RevisedRing
open scoped Fin.NatCast Fin.CommRing

namespace NHBandPoisson.RevisedOpen

variable {W n : ℕ} [NeZero n] {P : Fin n → Fin n → Prop} [DecidableRel P]
  {physical : Finset (Fin n)} {q : ℝ} {r : Fin n → Fin n}

def multiWeight (q : ℝ) (l : Fin n → Fin W) :=
  ∏ i, (((W-1).factorial:ℝ)/((l i).val.factorial:ℝ))*
    (3*W*q:ℝ)^(l i).val*((W-(l i).val).factorial:ℝ)

def rowScale (W : ℕ) (q : ℝ) :=
  ((W-1).factorial:ℝ)*Real.exp (W*q)*3^W

def allocationScale (W n : ℕ) (q : ℝ) := (rowScale W q)^n

theorem allocationScale_pos (W n : ℕ) (q : ℝ) : 0<allocationScale W n q := by
  unfold allocationScale rowScale
  positivity

theorem nominal_product (hn : 3≤n) (i : Fin n) (f : Fin n → ℝ)
    (hf : ∀ j, ¬Adjacent i j → f j=1) :
    ∏ j,f j = f (i-1)*f i*f (i+1) := by
  let g : Fin n → Additive ℝ := fun j ↦ Additive.ofMul (f j)
  have hg (j) (hj : ¬Adjacent i j) : g j=0 := by unfold g; rw [hf j hj]; rfl
  have h := congrArg Additive.toMul (nominal_sum hn i g hg)
  simpa [g] using h

theorem nominal_factorials (hs : BandShape P physical)
    {x : Config W n} (hx : x∈carrier P W) (i : Fin n) :
    (∏ j,((x.2 i j).factorial:ℝ))=∏ j,((row x.2 i j).factorial:ℝ) := by
  rw [nominal_product hs.size i _ (fun j hj ↦ by
    rw [(mem_carrier.mp hx).2.2 _ _ (mt hs.localize hj)];simp)]
  simp [row,Fin.prod_univ_succ,mul_assoc]

theorem row_normalization (q : ℝ) (l : Fin W) (b : Fin 3 → ℕ) :
    (((W-1).factorial:ℝ)/(l.val.factorial:ℝ))*(3*W*q:ℝ)^l.val*
        ((W-l.val).factorial:ℝ)*(∏ j,((b j).factorial:ℝ))⁻¹ =
      rowScale W q * rowWeight W q l.val b := by
  have he : (3:ℝ)^W=3^l.val*3^(W-l.val) := by rw [← pow_add,Nat.add_sub_of_le l.isLt.le]
  rw [rowScale,rowWeight,kernelPoissonWeight,kernelMultinomialWeight,he,
    Real.exp_neg,div_pow,one_pow,mul_pow,mul_pow,mul_pow]
  rw [Nat.cast_prod]
  field_simp

theorem table_normalization (hs : BandShape P physical)
    {x : Config W n} (hx : x∈carrier P W) (q : ℝ) :
    multiWeight q x.1 * tableWeight x.2 = allocationScale W n q * rowProduct q x := by
  rw [multiWeight,tableWeight,Fintype.prod_prod_type]
  simp_rw [nominal_factorials hs hx]
  rw [← prod_inv_distrib,← prod_mul_distrib]
  simp_rw [row_normalization,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rfl

omit [NeZero n] in
theorem sum_carrier (P : Fin n → Fin n → Prop) [DecidableRel P] (f : Config W n → ℝ) :
    (∑ x∈carrier P W,f x) =
    ∑ l : Fin n → Fin W,∑ B∈canonicalSupportedTables (capacity l) (capacity l) P,f (l,B) := by
  classical
  unfold carrier
  rw [sum_biUnion]
  · refine sum_congr rfl fun l _ ↦ sum_image ?_
    exact (show Function.Injective (Prod.mk l : Table (Fin n) → _) from
      fun _ _ h ↦ congrArg Prod.snd h).injOn
  · intro l _ l' _ hne
    simp only [Function.onFun]
    refine disjoint_left.mpr fun x hx hx' ↦ ?_
    obtain ⟨B,_,h⟩ := mem_image.mp hx
    obtain ⟨B',_,h'⟩ := mem_image.mp hx'
    exact hne (congrArg Prod.fst (h.trans h'.symm))

theorem allocated_mass (hs : BandShape P physical) (hr : ∀ j,P (r j) j)
    (q : ℝ) (a : (Fin n → Fin W) → ℝ) (χ : (Fin n → Fin W) → Table (Fin n) → ℝ) :
    (∑ l,multiWeight q l * (a l * mass P (capacity l) (fun i ↦ capacity l i-1) (χ l) (rowDegree r))) =
    allocationScale W n q * ∑ x∈carrier P W, weight q r a x * χ x.1 (remove r x.2) := by
  rw [sum_carrier,mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  have ha (i) : 0<capacity l i := Nat.sub_pos_of_lt (l i).isLt
  rw [mass_reserved r ha hr,mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun B hB ↦ ?_
  have hx : (l,B)∈carrier P W := mem_carrier.mpr ((mem_canonicalSupportedTables _ _ _ _).mp hB)
  let x : Config W n := (l,B)
  change multiWeight q x.1*(a x.1*(tableWeight x.2*designated r x.2*χ x.1 (remove r x.2)))=
    allocationScale W n q*(a x.1*designated r x.2*rowProduct q x*χ x.1 (remove r x.2))
  have ht := table_normalization hs hx q
  change multiWeight q x.1 * tableWeight x.2 = allocationScale W n q * rowProduct q x at ht
  linear_combination a x.1*designated r x.2*χ x.1 (remove r x.2)*ht

end NHBandPoisson.RevisedOpen
