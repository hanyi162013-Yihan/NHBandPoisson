module

public import NHBandPoisson.DeterminantSpread

/-! Spread the distinguished amplitude mean independently in each block. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]

/-- Spreading a block's rank-one mean evenly over its surviving rows
preserves the moment. A block whose distinguished row is absent contributes
no such mean. -/
theorem determinantMoment_spread_optionalBlockMeans
    (M : I → Matrix I I ℂ) (block : I → B) (distinguished : B → Option I)
    (hcenter : ∀ b j, distinguished b = some j → block j = b)
    (hM : ∀ i j, block i = block j → M i = M j)
    (v w : B → I → ℂ) :
    determinantMoment (fun i ↦ M i +
      if distinguished (block i) = some i then Matrix.vecMulVec (v (block i)) (w (block i)) else 0) =
    determinantMoment (fun i ↦ M i +
      if (distinguished (block i)).isSome then
        (((Finset.univ.filter (fun j ↦ block j = block i)).card : ℂ)⁻¹) •
          Matrix.vecMulVec (v (block i)) (w (block i)) else 0) := by
  let S (b : B) := Finset.univ.filter (fun i : I ↦ block i = b)
  let R (b : B) := Matrix.vecMulVec (v b) (w b)
  let A (t : Finset B) (i : I) := M i + if block i ∈ t then
      if (distinguished (block i)).isSome then ((S (block i)).card : ℂ)⁻¹ • R (block i) else 0
      else if distinguished (block i) = some i then R (block i) else 0
  have hstep (t : Finset B) (b : B) (hb : b ∉ t) :
      determinantMoment (A t) = determinantMoment (A (insert b t)) := by
    cases hd : distinguished b with
    | none =>
      congr 1
      funext i
      by_cases hi : block i = b <;> simp [A,hi,hd,hb]
    | some j =>
      let C (i : I) := if i ∈ S b then M i else A t i
      have hj : block j = b := hcenter b j hd
      have hjS : j ∈ S b := by simp [S, hj]
      have hC (i : I) (hi : i ∈ S b) : C i = C j := by
        have hbi : block i = b := (Finset.mem_filter.mp hi).2
        simp only [C, ite_eq_left hi, ite_eq_left hjS]
        exact hM i j (hbi.trans hj.symm)
      have hstart : Function.update C j (C j + R b) = A t := by
        funext i
        by_cases hi : i ∈ S b
        · have hbi : block i = b := (Finset.mem_filter.mp hi).2
          by_cases hij : i = j
          · subst i
            simp [C, hjS, A, hj, hb, hd, R]
          · rw [Function.update_of_ne hij]
            simp [C, hi, A, hbi, hb, hd, Ne.symm hij]
        · have hh : i ≠ j := fun he ↦ hi (he ▸ hjS)
          simp [Function.update_of_ne hh, C, hi]
      have hend : spreadRows C (S b) (R b) (fun _ ↦ ((S b).card : ℂ)⁻¹) = A (insert b t) := by
        funext i
        by_cases hi : i ∈ S b
        · have hbi : block i = b := (Finset.mem_filter.mp hi).2
          simp [spreadRows, hi, C, A, hbi, hd]
        · have hbi : block i ≠ b := fun h ↦ hi (by simp [S, h])
          simp [spreadRows, hi, C, A, hbi]
      rw [← hstart, ← hend]
      exact determinantMoment_spread_rankOne C (S b) j hjS hC (v b) (w b)
  have hAll (t : Finset B) : determinantMoment (A ∅) = determinantMoment (A t) := by
    induction t using Finset.induction_on with
    | empty => rfl
    | insert b t hb ih => exact ih.trans (hstep t b hb)
  simpa only [A, R, S, Finset.notMem_empty, ite_false, Finset.mem_univ, ite_true] using hAll Finset.univ

/-- In the case of one distinguished row in every block, each block's
rank-one mean is spread without a selection condition. -/
theorem determinantMoment_spread_blockMeans
    (M : I → Matrix I I ℂ) (block : I → B) (distinguished : B → I)
    (hcenter : ∀ b, block (distinguished b) = b)
    (hM : ∀ i j, block i = block j → M i = M j)
    (v w : B → I → ℂ) :
    determinantMoment (fun i ↦ M i +
      if i = distinguished (block i) then Matrix.vecMulVec (v (block i)) (w (block i)) else 0) =
    determinantMoment (fun i ↦ M i +
      (((Finset.univ.filter (fun j ↦ block j = block i)).card : ℂ)⁻¹) •
        Matrix.vecMulVec (v (block i)) (w (block i))) := by
  have h := determinantMoment_spread_optionalBlockMeans M block (fun b ↦ some (distinguished b))
    (fun b j hj ↦ (Option.some.inj hj) ▸ hcenter b) hM v w
  simpa only [Option.some.injEq,Option.isSome_some,ite_true,eq_comm (a := distinguished (block _))] using h

end NHBandPoisson
