module

public import NHBandPoisson.SchurFlagLocalCoarea
public import NHBandPoisson.SchurFlagRingChart

/-! The normalized chart fibres are counted by ordered subsets of the
characteristic roots. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix BigOperators ENNReal

namespace NHBandPoisson

variable {k m N : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "E" => SchurFlagChartCoordinates k m

def schurFlagChartEigenvalues (x : E) : Fin k → ℂ :=
  fun j ↦ schurFlagUpperDirection k m x j j

abbrev SchurFlagInvariantPoints (X : Matrix R R ℂ) :=
  {x : E // X * schurFlagLocalFrame x = schurFlagLocalFrame x * schurFlagUpperDirection k m x}

/-- In a simple matrix every invariant normalized frame gives distinct
roots on its Schur diagonal. -/
theorem schurFlagChartEigenvalues_simple
    (X : Matrix R R ℂ) (hX : X.charpoly.Separable) (x : SchurFlagInvariantPoints X) :
    Function.Injective (schurFlagChartEigenvalues x.val) ∧
      ∀ j, X.charpoly.IsRoot (schurFlagChartEigenvalues x.val j) := by
  let q : R → Fin k ↪ R := fun _ ↦ ⟨Sum.inl,Sum.inl_injective⟩
  let A := schurFlagUpperDirection k m x.val
  have hP (r : R) : schurFlagRowPivotBlock q ((1 : Matrix R R ℂ) * schurFlagLocalFrame x.val) r =
      (schurFlagLocalTop x.val)ᵀ := by
    rw [Matrix.one_mul]
    ext i j
    rfl
  have hMinor (r : R) : (schurFlagRowPivotBlock q ((1 : Matrix R R ℂ) * schurFlagLocalFrame x.val) r).det ≠ 0 := by
    rw [hP,Matrix.det_transpose,det_schurFlagLocalTop]
    exact one_ne_zero
  have hu : ‖(1 : Matrix R R ℂ).det‖ = 1 := by simp
  have h0 : (0 : Matrix (Fin k) (Fin k) ℂ).IsUpperTriangular := fun _ _ _ ↦ rfl
  have hSolve : schurFlagSolvePivots q ((1 : Matrix R R ℂ) * schurFlagLocalFrame x.val) (0+A) X = 0 := by
    symm
    apply schurFlagSolvePivots_unique q _ _ X 0 hMinor
    simpa only [schurFlagInsertPivots_zero,add_zero,zero_add,Matrix.one_mul] using x.property
  have hComp : schurFlagPivotCompletedMatrix q 1 X 0 x.val = X := by
    simp only [schurFlagPivotCompletedMatrix,schurFlagAnchoredPivot,LinearEquiv.symm_apply_apply]
    change X + schurFlagInsertPivots q (schurFlagSolvePivots q ((1 : Matrix R R ℂ) * schurFlagLocalFrame x.val) (0+A) X) = X
    rw [hSolve,schurFlagInsertPivots_zero,add_zero]
  have hS' := schurFlag_chart_simpleSpectrum q 1 X 0 h0 x.val hu hMinor (hComp.symm ▸ hX)
  refine ⟨?_, ?_⟩
  · change Function.Injective (fun j : Fin k ↦ A j j)
    simpa only [zero_add] using hS'.1
  · intro j
    let U := schurFlagChangeFrame x.val
    let S := schurFlagMovingAdaptedMatrix q 1 X 0 x.val
    have hU : IsUnit U.det := by simp [U]
    have hSimilarity : S.charpoly = X.charpoly := by
      simp only [S,schurFlagMovingAdaptedMatrix,Matrix.one_mul,hComp]
      change (U⁻¹ * X * U).charpoly = X.charpoly
      rw [Matrix.charpoly_mul_comm,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hU,Matrix.one_mul]
    have hBlock := congrArg Matrix.charpoly (schurFlagMovingAdaptedMatrix_eq_fromBlocks q 1 X 0 x.val hu hMinor)
    rw [Matrix.charpoly_fromBlocks_zero₂₁,zero_add] at hBlock
    have hA : A.IsUpperTriangular := schurFlagUpperDirection_isUpperTriangular x.val
    have hRoot : A.charpoly.eval (A j j) = 0 := by
      rw [Matrix.charpoly_of_isUpperTriangular A hA,Polynomial.eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp
    change X.charpoly.eval (A j j) = 0
    rw [← hSimilarity,show S.charpoly = _ from hBlock,Polynomial.eval_mul,hRoot,zero_mul]

/-- Once an injective full ordering of the roots is fixed, the chart
diagonal determines a unique ordered subset of their labels. -/
theorem existsUnique_schurFlagChartLabels
    (X : Matrix R R ℂ) (hX : X.charpoly.Separable) (z : Fin N → ℂ) (hz : Function.Injective z)
    (hZ : Finset.univ.val.map z = X.charpoly.roots) (x : SchurFlagInvariantPoints X) :
    ∃! e : Fin k ↪ Fin N, ∀ j, schurFlagChartEigenvalues x.val j = z (e j) := by
  have ⟨hi,hMem⟩ := schurFlagChartEigenvalues_simple X hX x
  have he (j : Fin k) : ∃ i : Fin N, schurFlagChartEigenvalues x.val j = z i := by
    have hp := (Polynomial.mem_roots X.charpoly_monic.ne_zero).mpr (hMem j)
    rw [← hZ] at hp
    obtain ⟨i,_,h⟩ := Multiset.mem_map.mp hp
    exact ⟨i,h.symm⟩
  choose f hf using he
  have hF : Function.Injective f := by
    intro a b h
    exact hi ((hf a).trans (h ▸ (hf b).symm))
  let e : Fin k ↪ Fin N := ⟨f,hF⟩
  refine ⟨e,hf,?_⟩
  intro e' h
  apply Function.Embedding.ext
  intro j
  exact hz ((h j).symm.trans (hf j))

/-- A chart containing every ordered tuple once has exactly the same
weighted count as the ordered embeddings of the root labels. -/
theorem tsum_schurFlagInvariantPoints_eq_sum_embeddings
    (X : Matrix R R ℂ) (hX : X.charpoly.Separable)
    (z : Fin N → ℂ) (hz : Function.Injective z)
    (hZ : Finset.univ.val.map z = X.charpoly.roots)
    (hExist : ∀ e : Fin k ↪ Fin N, ∃! x : E,
      X * schurFlagLocalFrame x = schurFlagLocalFrame x * schurFlagUpperDirection k m x ∧
        ∀ j, schurFlagChartEigenvalues x j = z (e j))
    (g : (Fin k → ℂ) → ℝ≥0∞) :
    (∑' x : SchurFlagInvariantPoints X, g (schurFlagChartEigenvalues x.val)) =
      ∑ e : Fin k ↪ Fin N, g (z ∘ e) := by
  classical
  let hChoice := existsUnique_schurFlagChartLabels X hX z hz hZ
  let f (x : SchurFlagInvariantPoints X) := (hChoice x).exists.choose
  have hf (x : SchurFlagInvariantPoints X) : schurFlagChartEigenvalues x.val = z ∘ f x :=
    funext (hChoice x).exists.choose_spec
  have hInj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    obtain ⟨a,_,ha⟩ := hExist (f y)
    exact (ha x ⟨x.property,fun j ↦ congrFun ((hf x).trans (congrArg (fun e : Fin k ↪ Fin N ↦ z ∘ e) hxy)) j⟩).trans
      (ha y ⟨y.property,congrFun (hf y)⟩).symm
  have hSurj : Function.Surjective f := by
    intro e
    obtain ⟨a,ha,_⟩ := hExist e
    let x : SchurFlagInvariantPoints X := ⟨a,ha.1⟩
    refine ⟨x,?_⟩
    apply Function.Embedding.ext
    intro j
    exact hz ((congrFun (hf x) j).symm.trans (ha.2 j))
  let E₀ := Equiv.ofBijective f ⟨hInj,hSurj⟩
  simp_rw [hf]
  calc
    _ = ∑' e : Fin k ↪ Fin N, g (z ∘ e) := E₀.tsum_eq (fun e ↦ g (z ∘ e))
    _ = _ := tsum_fintype _

end NHBandPoisson
