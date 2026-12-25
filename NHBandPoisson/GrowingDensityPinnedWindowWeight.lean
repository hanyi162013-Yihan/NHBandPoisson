module

public import NHBandPoisson.GrowingDensityPinnedTableNormalization
public import NHBandPoisson.GrowingDensityPinnedWindowCost

/-! For a fixed sign assignment, conditioning on the exterior of a
window removes exactly the factors indexed by those exterior rows. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

variable {n : ℕ}

def growingDensityPinnedWindowMarkedEdges (κ : OpenPathEdgeAssignment n)
    (R : Finset (Fin (n+1))) : Finset (Fin n) :=
  Finset.univ.filter (fun e ↦ κ.val e∈R)

def growingDensityPinnedWindowFactor (W : ℕ) (r : Fin (n+1)) (transverse : Bool)
    (κ : OpenPathEdgeAssignment n) (q : ℝ) (y : Fin n → ℝ)
    (R : Finset (Fin (n+1))) (x : KernelFullTable n) : ℝ :=
  let A := growingDensityPinnedTableCapacity W r x.1
  (if r∈R then growingDensityPinnedReferenceBranchFactor W r transverse A else 1) *
    (∏ e∈growingDensityPinnedWindowMarkedEdges κ R,growingDensityPinnedFixedSignMarkFactor W r κ x e) *
    ∏ i∈R,growingDensityPinnedFixedSignRowFactor W r transverse A q y κ i

def growingDensityPinnedWindowWeight (W : ℕ) (r : Fin (n+1)) (transverse : Bool)
    (κ : OpenPathEdgeAssignment n) (q : ℝ) (y : Fin n → ℝ)
    (R : Finset (Fin (n+1))) (x : KernelFullTable n) : ℝ :=
  growingDensityPinnedWindowReferenceProduct W r q R x *
    growingDensityPinnedWindowFactor W r transverse κ q y R x

theorem growingDensityPinnedFixedSignTableWeight_eq_window_mul_compl (W : ℕ) (r : Fin (n+1))
    (transverse : Bool) (κ : OpenPathEdgeAssignment n) (q : ℝ) (y : Fin n → ℝ)
    (R : Finset (Fin (n+1))) (x : KernelFullTable n) :
    growingDensityPinnedFixedSignTableWeight W r transverse κ q y x =
      growingDensityPinnedWindowWeight W r transverse κ q y R x *
        growingDensityPinnedWindowWeight W r transverse κ q y Rᶜ x := by
  let A := growingDensityPinnedTableCapacity W r x.1
  let S := growingDensityPinnedWindowMarkedEdges κ R
  let P (i : Fin (n+1)) := kernelPoissonWeight ((W:ℝ)*q) (x.1 i) *
    kernelMultinomialWeight (A i) (pathNominalRow x.2 i)
  let M := growingDensityPinnedFixedSignMarkFactor W r κ x
  let U := growingDensityPinnedFixedSignRowFactor W r transverse A q y κ
  let B := growingDensityPinnedReferenceBranchFactor W r transverse A
  have hS : growingDensityPinnedWindowMarkedEdges κ Rᶜ=Sᶜ := by
    ext e
    simp [growingDensityPinnedWindowMarkedEdges,S]
  change ((∏ i,P i)*(B*(∏ e,M e)*(∏ i,U i))) =
    ((∏ i∈R,P i)*((if r∈R then B else 1)*(∏ e∈S,M e)*(∏ i∈R,U i))) *
    ((∏ i∈Rᶜ,P i)*((if r∈Rᶜ then B else 1)*
      (∏ e∈growingDensityPinnedWindowMarkedEdges κ Rᶜ,M e)*(∏ i∈Rᶜ,U i)))
  rw [hS,← Finset.prod_mul_prod_compl R P,← Finset.prod_mul_prod_compl S M,
    ← Finset.prod_mul_prod_compl R U]
  by_cases hr : r∈R
  · simp only [hr,ite_true,Finset.mem_compl,not_true_eq_false,ite_false,one_mul]
    ac_rfl
  · simp only [hr,ite_false,Finset.mem_compl,not_false_eq_true,ite_true,one_mul]
    ac_rfl

theorem growingDensityPinnedWindowWeight_congr (W : ℕ) (r : Fin (n+1)) (transverse : Bool)
    (κ : OpenPathEdgeAssignment n) (q : ℝ) (y : Fin n → ℝ)
    (R : Finset (Fin (n+1))) (x z : KernelFullTable n)
    (h : ∀ i∈R, x.1 i=z.1 i ∧ ∀ j, x.2 i j=z.2 i j) :
    growingDensityPinnedWindowWeight W r transverse κ q y R x =
      growingDensityPinnedWindowWeight W r transverse κ q y R z := by
  have hA (i : Fin (n+1)) (hi : i∈R) :
      growingDensityPinnedTableCapacity W r x.1 i=growingDensityPinnedTableCapacity W r z.1 i := by
    simp [growingDensityPinnedTableCapacity,(h i hi).1]
  have hRow (i : Fin (n+1)) (hi : i∈R) :
      pathNominalRow x.2 i=pathNominalRow z.2 i := by
    funext j
    simp [pathNominalRow,(h i hi).2]
  unfold growingDensityPinnedWindowWeight growingDensityPinnedWindowReferenceProduct
    growingDensityPinnedWindowFactor
  dsimp only
  congr 1
  · exact Finset.prod_congr rfl (fun i hi ↦ by rw [(h i hi).1,hA i hi,hRow i hi])
  · congr 1
    · congr 1
      · by_cases hr : r∈R
        · simp [hr,growingDensityPinnedReferenceBranchFactor,hA r hr]
        · simp [hr]
      · apply Finset.prod_congr rfl
        intro e he
        have hi : κ.val e∈R := (Finset.mem_filter.mp he).2
        rw [growingDensityPinnedFixedSignMarkFactor,growingDensityPinnedFixedSignMarkFactor,(h _ hi).2]
    · apply Finset.prod_congr rfl
      intro i hi
      simp only [growingDensityPinnedFixedSignRowFactor,growingDensityPinnedReferenceBeta,hA i hi]

def growingDensityPinnedExteriorFiber (W : ℕ) (r : Fin (n+1))
    (R : Finset (Fin (n+1))) (x : KernelFullTable n) : Finset (KernelFullTable n) := by
  classical
  exact (growingDensityPinnedFeasibleTables W r).filter
    (fun z ↦ ∀ i∉R, z.1 i=x.1 i ∧ ∀ j, z.2 i j=x.2 i j)

theorem mem_growingDensityPinnedExteriorFiber (W : ℕ) (r : Fin (n+1))
    (R : Finset (Fin (n+1))) (x z : KernelFullTable n) :
    z∈growingDensityPinnedExteriorFiber W r R x ↔
      z∈growingDensityPinnedFeasibleTables W r ∧ (∀ i∉R, z.1 i=x.1 i ∧ ∀ j, z.2 i j=x.2 i j) := by
  classical
  exact Finset.mem_filter

theorem growingDensityPinnedFixedSignTableWeight_eq_window_mul_exterior (W : ℕ) (r : Fin (n+1))
    (transverse : Bool) (κ : OpenPathEdgeAssignment n) (q : ℝ) (y : Fin n → ℝ)
    (R : Finset (Fin (n+1))) (x z : KernelFullTable n) (hz : z∈growingDensityPinnedExteriorFiber W r R x) :
    growingDensityPinnedFixedSignTableWeight W r transverse κ q y z =
      growingDensityPinnedWindowWeight W r transverse κ q y R z *
        growingDensityPinnedWindowWeight W r transverse κ q y Rᶜ x := by
  rw [growingDensityPinnedFixedSignTableWeight_eq_window_mul_compl W r transverse κ q y R z]
  congr 1
  apply growingDensityPinnedWindowWeight_congr
  exact fun i hi ↦ (mem_growingDensityPinnedExteriorFiber W r R x z).mp hz |>.2 i (Finset.mem_compl.mp hi)

theorem growingDensityPinnedFixedSignTableProbability_conditioned_exterior (W : ℕ) (r : Fin (n+1))
    (transverse : Bool) (κ : OpenPathEdgeAssignment n) (q : ℝ) (y : Fin n → ℝ)
    (R : Finset (Fin (n+1))) (x z : KernelFullTable n) (hz : z∈growingDensityPinnedExteriorFiber W r R x)
    (hExt : growingDensityPinnedWindowWeight W r transverse κ q y Rᶜ x ≠ 0) :
    growingDensityPinnedFixedSignTableWeight W r transverse κ q y z /
        (∑ u∈growingDensityPinnedExteriorFiber W r R x,
          growingDensityPinnedFixedSignTableWeight W r transverse κ q y u) =
      growingDensityPinnedWindowWeight W r transverse κ q y R z /
        (∑ u∈growingDensityPinnedExteriorFiber W r R x,growingDensityPinnedWindowWeight W r transverse κ q y R u) := by
  let S := growingDensityPinnedExteriorFiber W r R x
  let F := growingDensityPinnedFixedSignTableWeight W r transverse κ q y
  let L := growingDensityPinnedWindowWeight W r transverse κ q y R
  let E := growingDensityPinnedWindowWeight W r transverse κ q y Rᶜ x
  have h (u : KernelFullTable n) (hu : u∈S) : F u=L u*E :=
    growingDensityPinnedFixedSignTableWeight_eq_window_mul_exterior W r transverse κ q y R x u hu
  have hZ : (∑ u∈S,F u)=(∑ u∈S,L u)*E := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl h
  change F z/(∑ u∈S,F u)=L z/(∑ u∈S,L u)
  rw [h z hz,hZ,mul_div_mul_right _ _ hExt]

end NHBandPoisson
