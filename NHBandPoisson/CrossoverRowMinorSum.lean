module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Data.Finset.Sort

/-! A row-sum bound for the absolute minors in the mixed-source
Cauchy–Binet expansion. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

private theorem norm_det_le_sum_row_permutations {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A.det‖≤∑ σ : Equiv.Perm (Fin n),∏ i,‖A i (σ i)‖ := by
  rw [← Matrix.det_transpose,Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro σ _
  have hS : ‖((Equiv.Perm.sign σ:ℤ):ℂ)‖=1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simp only [norm_mul,hS,one_mul,norm_prod,Matrix.transpose_apply]
  exact le_rfl

private theorem sum_along_embedding_le {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ↪ Y) (F : Y → ℝ) (hF : ∀ y,0≤F y) :
    (∑ x,F (e x))≤∑ y,F y := by
  classical
  rw [← Finset.sum_map Finset.univ e F]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun y _ _ ↦ hF y)

private def orderedColumnTuple {J : Type*} [LinearOrder J] {n : ℕ}
    (p : {s : Finset J // s.card=n} × Equiv.Perm (Fin n)) : Fin n → J :=
  p.1.val.orderEmbOfFin p.1.property ∘ p.2

private theorem orderedColumnTuple_injective {J : Type*} [LinearOrder J] {n : ℕ} :
    Function.Injective (orderedColumnTuple (J:=J) (n:=n)) := by
  have hRange (p : {s : Finset J // s.card=n} × Equiv.Perm (Fin n)) :
      Set.range (orderedColumnTuple p)=(p.1.val:Set J) := by
    unfold orderedColumnTuple
    rw [p.2.surjective.range_comp]
    exact Finset.range_orderEmbOfFin _ _
  rintro ⟨s,π⟩ ⟨t,σ⟩ h
  have hSet : (s.val:Set J)=(t.val:Set J) := (hRange (s,π)).symm.trans
    ((congrArg Set.range h).trans (hRange (t,σ)))
  have hST : s=t := Subtype.ext (Finset.coe_injective hSet)
  subst t
  congr 1
  apply Equiv.ext
  intro i
  exact (s.val.orderEmbOfFin s.property).injective (congrFun h i)

private theorem exists_orderedColumnTuple {J : Type*} [LinearOrder J] {n : ℕ}
    {f : Fin n → J} (hf : Function.Injective f) : ∃ p, orderedColumnTuple p=f := by
  classical
  let s := Finset.univ.map (Function.Embedding.mk f hf)
  have hs : s.card=n := by simp [s]
  let e := s.orderIsoOfFin hs
  let g (i : Fin n) : s := ⟨f i,Finset.mem_map.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩
  have hg : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).2
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h),by rw [Fintype.card_fin,Fintype.card_coe,hs]⟩
  let π := (Equiv.ofBijective g hg).trans e.toEquiv.symm
  refine ⟨(⟨s,hs⟩,π),funext fun i ↦ ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (g i))

set_option maxHeartbeats 900000 in
/-- With the rows fixed, the sum of absolute minors over column sets
is bounded by the product of the absolute row sums. -/
theorem sum_norm_det_columnMinors_le_rowSums {n : ℕ} {J : Type*}
    [Fintype J] [LinearOrder J] (A : Matrix (Fin n) J ℂ) :
    (∑ s : {s : Finset J // s.card=n},
      ‖(A.submatrix id (s.val.orderEmbOfFin s.property)).det‖)≤
        ∏ i, ∑ j,‖A i j‖ := by
  classical
  let S := {s : Finset J // s.card=n}
  let P := Equiv.Perm (Fin n)
  let e (s : S) := s.val.orderEmbOfFin s.property
  let B : S × P → Fin n → J := orderedColumnTuple
  let F (f : Fin n → J) := ∏ i,‖A i (f i)‖
  let E : (S × P) ↪ (Fin n → J) := ⟨B,orderedColumnTuple_injective⟩
  calc
    _ ≤ ∑ s : S,∑ σ : P,F (B (s,σ)) := by
      apply Finset.sum_le_sum
      intro s _
      exact norm_det_le_sum_row_permutations (A.submatrix id (e s))
    _ = ∑ p : S × P,F (B p) := (Fintype.sum_prod_type (fun p : S × P ↦ F (B p))).symm
    _ ≤ ∑ f : Fin n → J,F f := sum_along_embedding_le E F
      (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    _ = _ := (Fintype.prod_sum (fun i j ↦ ‖A i j‖)).symm

set_option maxHeartbeats 1500000 in
/-- Cauchy–Binet with the middle index sets enumerated in increasing order. -/
theorem det_mul_eq_sum_orderedMinors {n : ℕ} {J : Type*} [Fintype J] [LinearOrder J]
    (A : Matrix (Fin n) J ℂ) (B : Matrix J (Fin n) ℂ) :
    (A*B).det = ∑ s : {s : Finset J // s.card=n},
      (A.submatrix id (s.val.orderEmbOfFin s.property)).det*
        (B.submatrix (s.val.orderEmbOfFin s.property) id).det := by
  classical
  let S := {s : Finset J // s.card=n}
  let P := Equiv.Perm (Fin n)
  let e (s : S) := s.val.orderEmbOfFin s.property
  let F (f : Fin n → J) := (∏ i,A i (f i))*(B.submatrix f id).det
  let E : (S × P) ↪ (Fin n → J) := ⟨orderedColumnTuple,orderedColumnTuple_injective⟩
  let D : (Fin n→ℂ) [⋀^Fin n]→ₗ[ℂ] ℂ := Matrix.detRowAlternating
  have hAB : A*B = fun i ↦ ∑ j,A i j • B j := by
    ext i j
    simp [Matrix.mul_apply,smul_eq_mul]
  have hSummand (p : S × P) : F (E p) =
      (((Equiv.Perm.sign p.2:ℤ):ℂ)*∏ i,A i (e p.1 (p.2 i)))*
        (B.submatrix (e p.1) id).det := by
    have hSub : B.submatrix (E p) id =
        (B.submatrix (e p.1) id).submatrix p.2 id := rfl
    change (∏ i,A i (e p.1 (p.2 i)))*(B.submatrix (E p) id).det = _
    rw [hSub,Matrix.det_permute]
    ring
  calc
    _ = ∑ f : Fin n → J,F f := by
      rw [hAB]
      change D.toMultilinearMap (fun i ↦ ∑ j,A i j • B j)=_
      rw [MultilinearMap.map_sum]
      apply Finset.sum_congr rfl
      intro f _
      exact D.map_smul_univ (fun i ↦ A i (f i)) (B.submatrix f id)
    _ = ∑ p : S × P,F (E p) := by
      rw [← Finset.sum_map Finset.univ E F]
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro f _ hf
      have hNot : ¬Function.Injective f := by
        intro h
        obtain ⟨p,hp⟩ := exists_orderedColumnTuple h
        exact hf (Finset.mem_map.mpr ⟨p,Finset.mem_univ p,hp⟩)
      obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hNot
      have hZero : (B.submatrix f id).det=0 :=
        Matrix.det_zero_of_row_eq hne (by funext k; exact congrArg (fun t ↦ B t k) hij)
      simp only [F,hZero,mul_zero]
    _ = ∑ s : S,∑ p : P,F (E (s,p)) := Fintype.sum_prod_type _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      simp only [hSummand,← Finset.sum_mul]
      congr 1
      rw [← Matrix.det_transpose (A.submatrix id (e s)),Matrix.det_apply']
      simp only [Matrix.transpose_apply,Matrix.submatrix_apply,id_eq]
      rfl

theorem det_add_factor_eq_sum_piecewise {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (X : Matrix (Fin n) (Fin r) ℂ) (Y : Matrix (Fin r) (Fin n) ℂ) :
    (A+X*Y).det = ∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun s ↦ s.card≤r),
      Matrix.det (s.piecewise (X*Y) A) := by
  classical
  let M (s : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℂ := s.piecewise (X*Y) A
  have hExpand : (A+X*Y).det=∑ s : Finset (Fin n),(M s).det := by
    rw [add_comm]
    exact (Matrix.detRowAlternating.map_add_univ (X*Y) A)
  rw [hExpand]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro s hs hNot
  have hLarge : r<s.card := by simpa only [Finset.mem_filter,hs,true_and,not_le] using hNot
  change (M s).det=0
  apply Matrix.det_eq_zero_of_not_linearIndependent_rows
  intro hInd
  let f : (Fin r→ℂ) →ₗ[ℂ] (Fin n→ℂ) := Yᵀ.mulVecLin
  have hSub := hInd.comp (Subtype.val : s→Fin n) Subtype.val_injective
  have hF : (M s ∘ (Subtype.val : s→Fin n)) = f ∘ (X ∘ (Subtype.val : s→Fin n)) := by
    funext i j
    have hM : M s i.val=(X*Y) i.val := by
      change (if (i.val∈s) then (X*Y) i.val else A i.val) = _
      rw [ite_eq_left i.property]
    change M s i.val j=(Yᵀ *ᵥ X i.val) j
    rw [hM,Matrix.mulVec_transpose]
    rfl
  rw [hF] at hSub
  have hCard := (LinearIndependent.of_comp f hSub).fintype_card_le_finrank
  rw [Fintype.card_coe,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hCard
  exact hLarge.not_ge hCard

set_option maxHeartbeats 1800000 in
/-- A correction of rank at most `r` contributes its row bound at
most `r` times in the absolute column-minor sum. -/
theorem sum_norm_det_columnMinors_add_factor_le {n r : ℕ} {J : Type*}
    [Fintype J] [LinearOrder J] (A : Matrix (Fin n) J ℂ)
    (X : Matrix (Fin n) (Fin r) ℂ) (Y : Matrix (Fin r) J ℂ)
    {C D : ℝ} (hC : 0≤C) (hD : 1≤D)
    (hA : ∀ i, (∑ j,‖A i j‖)≤C) (hXY : ∀ i, (∑ j,‖(X*Y) i j‖)≤C*D) :
    (∑ s : {s : Finset J // s.card=n},
      ‖((A+X*Y).submatrix id (s.val.orderEmbOfFin s.property)).det‖) ≤
        (2*C)^n*D^r := by
  classical
  let S := {s : Finset J // s.card=n}
  let e (s : S) := s.val.orderEmbOfFin s.property
  let rows := (Finset.univ : Finset (Finset (Fin n))).filter (fun t ↦ t.card≤r)
  let M (t : Finset (Fin n)) : Matrix (Fin n) J ℂ := t.piecewise (X*Y) A
  have hExpand (s : S) : ((A+X*Y).submatrix id (e s)).det =
      ∑ t ∈ rows, ((M t).submatrix id (e s)).det := by
    have hSub : (A+X*Y).submatrix id (e s) =
        A.submatrix id (e s)+(X*Y).submatrix id (e s) := rfl
    rw [hSub,Matrix.submatrix_mul X Y id id (e s) Function.bijective_id]
    rw [det_add_factor_eq_sum_piecewise]
    apply Finset.sum_congr rfl
    intro t _
    rw [← Matrix.submatrix_mul X Y id id (e s) Function.bijective_id]
    congr 1
    ext i j
    change (t.piecewise ((X*Y).submatrix id (e s)) (A.submatrix id (e s)) i) j =
      (t.piecewise (X*Y) A i) (e s j)
    by_cases hi : i∈t <;> simp only [Finset.piecewise,hi,ite_true,ite_false,Matrix.submatrix_apply,id_eq]
  have hProd (t : Finset (Fin n)) (ht : t∈rows) :
      (∏ i, ∑ j, ‖M t i j‖) ≤ C^n*D^r := by
    have hCard : t.card≤r := (Finset.mem_filter.mp ht).2
    calc
      _ ≤ ∏ i : Fin n, C*(if i∈t then D else 1) := by
        apply Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        intro i _
        by_cases hi : i∈t
        · simpa only [M,Finset.piecewise,hi,ite_true] using hXY i
        · simpa only [M,Finset.piecewise,hi,ite_false,mul_one] using hA i
      _ = C^n*D^t.card := by
        rw [Finset.prod_mul_distrib,Finset.prod_ite_mem,Finset.univ_inter]
        simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hCard) (pow_nonneg hC _)
  have hConst : 0≤C^n*D^r := mul_nonneg (pow_nonneg hC _) (pow_nonneg (zero_le_one.trans hD) _)
  calc
    _ ≤ ∑ s : S,∑ t ∈ rows,‖((M t).submatrix id (e s)).det‖ := by
      apply Finset.sum_le_sum
      intro s _
      rw [hExpand]
      exact norm_sum_le _ _
    _ = ∑ t ∈ rows,∑ s : S,‖((M t).submatrix id (e s)).det‖ := Finset.sum_comm
    _ ≤ ∑ t ∈ rows,C^n*D^r := by
      apply Finset.sum_le_sum
      intro t ht
      exact (sum_norm_det_columnMinors_le_rowSums (M t)).trans (hProd t ht)
    _ ≤ ∑ _ : Finset (Fin n),C^n*D^r :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ hConst)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_finset,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow,mul_assoc]

end NHBandPoisson
