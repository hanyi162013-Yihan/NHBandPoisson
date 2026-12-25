module

public import NHBandPoisson.WeakConvergenceVaryingReadout

/-! Eventual boundedness along every selection implies a common
eventual bound over all points in the selected sets. -/

open Filter Function Set
open scoped Topology

namespace NHBandPoisson

public theorem exists_eventually_forall_mem_le_of_along_selections {X : Type*}
    (S : ℕ → Set X) (hS : ∀ n, (S n).Nonempty) (F : ℕ → X → ℝ)
    (h : ∀ f : ℕ → X, (∀ n, f n ∈ S n) → ∃ C : ℝ, ∀ᶠ n in atTop, F n (f n) ≤ C) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x ∈ S n, F n x ≤ C := by
  classical
  by_contra hAll
  have hBad (C : ℝ) : ∃ᶠ n in atTop, ∃ x ∈ S n, C < F n x := by
    by_contra hEventually
    apply hAll
    refine ⟨C,(not_frequently.mp hEventually).mono fun n hn x hx ↦ ?_⟩
    exact le_of_not_gt (fun hEx ↦ hn ⟨x,hx,hEx⟩)
  have hPick (i N : ℕ) : ∃ (n : ℕ) (x : X), N ≤ n ∧ x ∈ S n ∧ (i:ℝ) < F n x := by
    obtain ⟨n,⟨x,hx,hxF⟩,hN⟩ := ((hBad i).and_eventually (eventually_ge_atTop N)).exists
    exact ⟨n,x,hN,hx,hxF⟩
  choose idx val hIdx hMem hHigh using hPick
  let σ : ℕ → ℕ := Nat.rec (idx 0 0) (fun j last ↦ idx (j+1) (last+1))
  let x : ℕ → X
    | 0 => val 0 0
    | j+1 => val (j+1) (σ j+1)
  have hσ : StrictMono σ := strictMono_nat_of_lt_succ fun j ↦ by
    change σ j < idx (j+1) (σ j+1)
    exact Nat.lt_of_succ_le (hIdx (j+1) (σ j+1))
  have hx (j : ℕ) : x j ∈ S (σ j) := by
    cases j with
    | zero => exact hMem 0 0
    | succ j => exact hMem (j+1) (σ j+1)
  have hVal (j : ℕ) : (j:ℝ) < F (σ j) (x j) := by
    cases j with
    | zero => exact hHigh 0 0
    | succ j => exact hHigh (j+1) (σ j+1)
  let y (n : ℕ) := (hS n).choose
  let f := Function.extend σ x y
  have hf (j : ℕ) : f (σ j) = x j := hσ.injective.extend_apply x y j
  have hfs (n : ℕ) : f n ∈ S n := by
    rcases em (∃ j : ℕ, σ j = n) with ⟨j,hj⟩ | hn
    · rw [← hj,hf]
      exact hx j
    · rw [show f n = y n from Function.extend_apply' x y n hn]
      exact (hS n).choose_spec
  obtain ⟨C,hC⟩ := h f hfs
  have hAt := hσ.tendsto_atTop.eventually hC
  have hCast : Tendsto (fun j : ℕ ↦ (j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨j,hCj,hj⟩ := (hAt.and (hCast.eventually_ge_atTop C)).exists
  change F (σ j) (f (σ j)) ≤ C at hCj
  rw [hf] at hCj
  exact (not_lt_of_ge (hCj.trans hj)) (hVal j)

end NHBandPoisson
