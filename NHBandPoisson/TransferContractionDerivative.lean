module

public import NHBandPoisson.TransferGoodRuns

/-! The run bound survives contraction with nonnegative endpoint weights. -/

@[expose] public section

open scoped Matrix BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem abs_mul_variation_le {a b da db A B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hda : |da| ≤ A*a) (hdb : |db| ≤ B*b) :
    |da*b+a*db| ≤ (A+B)*(a*b) := by
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_right hda hb)
    (mul_le_mul_of_nonneg_left hdb ha)).trans_eq (by ring)

omit [DecidableEq I] in
/-- A scalar contraction pays the same matrix bound plus the two endpoint
bounds, with no lower bound on the endpoint weights. -/
theorem exists_transferContraction_derivative (a b : ℝ → I → ℝ) (M : ℝ → Matrix I I ℝ)
    (da db : I → ℝ) (dM : Matrix I I ℝ) (s A B C : ℝ)
    (ha : ∀ i, 0 ≤ a s i) (hb : ∀ i, 0 ≤ b s i) (hM : ∀ i j, 0 ≤ M s i j)
    (hda : ∀ i, HasDerivAt (fun t ↦ a t i) (da i) s)
    (hdb : ∀ i, HasDerivAt (fun t ↦ b t i) (db i) s)
    (hdM : ∀ i j, HasDerivAt (fun t ↦ M t i j) (dM i j) s)
    (ha' : ∀ i, |da i|≤A*a s i) (hb' : ∀ i, |db i|≤B*b s i)
    (hM' : ∀ i j, |dM i j|≤C*M s i j) :
    ∃ D, HasDerivAt (fun t ↦ (a t ᵥ* M t) ⬝ᵥ b t) D s ∧
      |D|≤(A+C+B)*((a s ᵥ* M s) ⬝ᵥ b s) := by
  let d (i j : I) := (da i*M s i j+a s i*dM i j)*b s j+(a s i*M s i j)*db j
  have hDer (i j : I) : HasDerivAt (fun t ↦ (a t i*M t i j)*b t j) (d i j) s :=
    ((hda i).mul (hdM i j)).mul (hdb j)
  have hEq (t : ℝ) : (a t ᵥ* M t) ⬝ᵥ b t = ∑ j : I, ∑ i : I, (a t i*M t i j)*b t j := by
    simp only [dotProduct,Matrix.vecMul_apply_eq_sum,Finset.sum_mul]
  refine ⟨∑ j : I, ∑ i : I, d i j, ?_, ?_⟩
  · simpa only [hEq] using
      (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
        HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hDer i j)
  · rw [hEq,Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    exact abs_mul_variation_le (mul_nonneg (ha i) (hM i j)) (hb j)
      (abs_mul_variation_le (ha i) (hM i j) (ha' i) (hM' i j)) (hb' j)

theorem transferProductVariation_map_error (l : List ((Matrix I I ℝ) × Matrix I I ℝ)) (a b : ℝ) :
    transferProductVariation (l.map (fun p ↦ ⟨p.1,p.2,a⟩)) =
      transferProductVariation (l.map (fun p ↦ ⟨p.1,p.2,b⟩)) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons,transferProductVariation,transferProduct,List.map_map,Function.comp_def]
    rw [ih]

/-- The derivative of an indexed ordered product is the corresponding
algebraic variation, with any uniform relative error parameter. -/
theorem hasDerivAt_ofFn_transferProduct_entry {n : ℕ}
    (M : Fin n → ℝ → Matrix I I ℝ) (dM : Fin n → Matrix I I ℝ) (t ε : ℝ)
    (h : ∀ j i k, HasDerivAt (fun s ↦ M j s i k) (dM j i k) t) (i k : I) :
    HasDerivAt (fun s ↦ (List.ofFn (fun j ↦ M j s)).prod i k)
      (transferProductVariation (List.ofFn (fun j ↦ ⟨M j t,dM j,ε⟩)) i k) t := by
  let P (j : Fin n) := (M j,dM j)
  let L := List.ofFn P
  have hL (r : (ℝ → Matrix I I ℝ) × Matrix I I ℝ) (hr : r ∈ L) (i k : I) :
      HasDerivAt (fun s ↦ r.1 s i k) (r.2 i k) t := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
    exact h j i k
  have H := hasDerivAt_transferProduct_entry t L hL i k
  have he := transferProductVariation_map_error (List.ofFn (fun j ↦ (M j t,dM j))) 0 ε
  simp only [List.map_ofFn,Function.comp_def] at he
  change HasDerivAt _ (transferProductVariation (List.ofFn (fun j ↦ ⟨M j t,dM j,ε⟩)) i k) t
  rw [← he]
  simpa only [L,P,List.map_ofFn,Function.comp_def] using H

end NHBandPoisson
