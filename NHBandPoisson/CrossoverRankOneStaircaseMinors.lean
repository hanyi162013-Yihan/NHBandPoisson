module

public import NHBandPoisson.CrossoverRankOneModeStaircase
public import NHBandPoisson.CrossoverStaircaseIntervalBound
public import NHBandPoisson.CrossoverOffDiagonalMinor
public import NHBandPoisson.GinibreResidualBlockNorms

/-! The physical staircase uses the same cut heights as the Gaussian
disjoint-interval estimates. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {l p : ℕ}
local notation "J" => Fin (l+1)
local notation "X" => Fin 1 × Fin 1
local notation "A" => (X × Fin l) ⊕ X

theorem cyclicPrefixValues_free_eq_crossoverCutHeight (a : Fin l→ℝ) (i : J) :
    cyclicPrefixValues (Fin.snoc (α:=fun _ ↦ ℝ) a (-∑ j,a j)) i=crossoverCutHeight a i := by
  have hI : prefixBonds i=ginibreCutInterval (l+1) 0 i.val := by
    ext j
    simp [prefixBonds,ginibreCutInterval]
  rw [cyclicPrefixValues_eq_sum_prefixBonds,hI]
  rfl

def crossoverRankOneCutStaircase (a : Fin l→ℝ) (t : ℂ) : Matrix J J ℂ :=
  fun i j ↦ t*(Real.exp ((1/2)*crossoverCutHeight a i):ℂ)*
    crossoverStaircaseMinor id id i j*(Real.exp ((1/2)*crossoverCutHeight a j):ℂ)⁻¹

theorem smul_crossoverRankOneModeStaircase_eq_cut (a : Fin l→ℝ) (t : ℂ) :
    let b := Fin.snoc (α:=fun _ ↦ ℝ) a (-∑ i,a i)
    let e := crossoverRankOneModeSiteEquiv l
    t • crossoverRankOneModeStaircase b=(crossoverRankOneCutStaircase a t).submatrix e e := by
  intro b e
  let F (i : J) := (Real.exp ((1/2)*crossoverCutHeight a i):ℂ)
  let M := (∑ j,Real.exp (cyclicPrefixValues b j))/((l+1:ℕ):ℝ)
  have hM : 0<M := by
    refine div_pos (Finset.sum_pos (fun j _ ↦ Real.exp_pos (cyclicPrefixValues b j))
      Finset.univ_nonempty) (by positivity)
  have hF (i : J) : (Real.sqrt (crossoverRankOnePhysicalMass b i):ℂ)=F i/(Real.sqrt M:ℂ) := by
    unfold F crossoverRankOnePhysicalMass
    rw [Real.sqrt_div (Real.exp_pos _).le,← Real.exp_half,Complex.ofReal_div]
    rw [show cyclicPrefixValues b i=crossoverCutHeight a i from cyclicPrefixValues_free_eq_crossoverCutHeight a i]
    congr 2
    ring
  have hMs : (Real.sqrt M:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hM).ne'
  have hFe (i : J) : F i≠0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  ext i j
  rw [Matrix.smul_apply,smul_eq_mul,crossoverRankOneModeStaircase_apply]
  change t*((Real.sqrt (crossoverRankOnePhysicalMass b (e i)):ℂ)*
    (if e j<e i then 1 else 0)*(Real.sqrt (crossoverRankOnePhysicalMass b (e j)):ℂ)⁻¹)=
      t*F (e i)*(if e j<e i then 1 else 0)*(F (e j))⁻¹
  rw [hF,hF]
  field_simp [hMs,hFe]

private theorem norm_det_submatrix_crossoverRankOneCutStaircase_le_sorted
    {j : ℕ} (hj : j≤p) (a : Fin l→ℝ) (t : ℂ) (r c : Fin j→J)
    (hr : Monotone r) (hc : Monotone c) :
    ‖((crossoverRankOneCutStaircase a t).submatrix r c).det‖≤
      ‖t‖^j*Real.exp ((1/2)*ginibreScalarDiagonalIntervalSupport p a) := by
  have h := norm_det_exp_weighted_crossoverStaircaseMinor_le_intervalSupport_of_le
    hj r c hr hc a (1/2) t
  have hEq : (crossoverRankOneCutStaircase a t).submatrix r c =
      (fun i j ↦ t*(Real.exp ((1/2)*crossoverCutHeight a (r i)):ℂ)*
        crossoverStaircaseMinor r c i j*(Real.exp ((1/2)*crossoverCutHeight a (c j)):ℂ)⁻¹) := by
    ext i j
    rfl
  rw [hEq]
  simpa only [abs_of_pos (by norm_num : (0:ℝ)<1/2)] using h

private theorem exists_monotone_comp_reindex {I : Type*} [Fintype I]
    (r : I→J) (hr : Function.Injective r) :
    ∃ e : Fin (Fintype.card I)≃I, Monotone (r ∘ e) := by
  classical
  let S := Finset.univ.image r
  let f (i : I) : S := ⟨r i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have hf : Function.Bijective f := ⟨fun i j h ↦ hr (congrArg Subtype.val h), fun x ↦ by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp x.property
    exact ⟨i,Subtype.ext hi⟩⟩
  let g := Equiv.ofBijective f hf
  have hSize : S.card=Fintype.card I := by
    rw [Finset.card_image_of_injective _ hr,Finset.card_univ]
  let e := S.orderIsoOfFin hSize
  refine ⟨e.toEquiv.trans g.symm,?_⟩
  have he : r ∘ (e.toEquiv.trans g.symm)=fun i ↦ (e i).val := by
    funext i
    exact congrArg Subtype.val (g.apply_symm_apply (e i))
  rw [he]
  exact fun i j hij ↦ e.monotone hij

/-- Arbitrary row and column enumerations have the same uniform bound
as the increasing enumerations, including minors with repeated entries. -/
theorem norm_det_submatrix_crossoverRankOneCutStaircase_le {I : Type*}
    [Fintype I] [DecidableEq I] (hI : Fintype.card I≤p)
    (a : Fin l→ℝ) (t : ℂ) (r c : I→J) :
    ‖((crossoverRankOneCutStaircase a t).submatrix r c).det‖≤
      ‖t‖^(Fintype.card I)*Real.exp ((1/2)*ginibreScalarDiagonalIntervalSupport p a) := by
  let K := (crossoverRankOneCutStaircase a t).submatrix r c
  by_cases hK : K.det=0
  · change ‖K.det‖≤_
    rw [hK,norm_zero]
    positivity
  have hr : Function.Injective r := fun i j hij ↦ by
    by_contra hn
    apply hK
    exact Matrix.det_zero_of_row_eq hn (funext fun k ↦ by simp [K,Matrix.submatrix_apply,hij])
  have hc : Function.Injective c := fun i j hij ↦ by
    by_contra hn
    apply hK
    exact Matrix.det_zero_of_column_eq hn (fun k ↦ by simp [K,Matrix.submatrix_apply,hij])
  obtain ⟨e,he⟩ := exists_monotone_comp_reindex r hr
  obtain ⟨f,hf⟩ := exists_monotone_comp_reindex c hc
  change ‖K.det‖≤_
  rw [← norm_det_submatrix_equiv_equiv_complex K e f]
  exact norm_det_submatrix_crossoverRankOneCutStaircase_le_sorted hI a t (r ∘ e) (c ∘ f) he hf

set_option maxHeartbeats 1700000 in
/-- Bounds for the causal blocks give a bound for the augmented minor.
A nonzero off-diagonal minor selects matching rows and columns. -/
theorem norm_det_submatrix_ginibreResidualOffDiagonal_le_of_minors {I : Type u}
    [Fintype I] [DecidableEq I] (K : Matrix J J ℂ) (r c : I→J⊕J)
    {R C : ℝ} (hR₀ : 0≤R) (hC : 0≤C)
    (hMinor : ∀ (B : Type u) [Fintype B] [DecidableEq B], Fintype.card B≤Fintype.card I →
      ∀ r c : B→J, ‖(K.submatrix r c).det‖≤R^(Fintype.card B)*C) :
    ‖((ginibreResidualOffDiagonal K).submatrix r c).det‖≤R^(Fintype.card I)*C^2 := by
  classical
  let M := (ginibreResidualOffDiagonal K).submatrix r c
  let P (i : I) : Prop := (r i).isLeft
  let Q (j : I) : Prop := (c j).isRight
  let site : J⊕J→J := Sum.elim id id
  by_cases hM : M.det=0
  · change ‖M.det‖≤_
    rw [hM,norm_zero]
    positivity
  have hL (i j : I) (hi : P i) (hj : ¬Q j) : M i j=0 := by
    cases hr : r i <;> cases hc : c j <;>
      simp_all only [P,Q,Sum.isLeft_inl,Sum.isLeft_inr,Sum.isRight_inl,Sum.isRight_inr,
        Bool.false_eq_true,not_false_eq_true,not_true_eq_false,
        M,Matrix.submatrix_apply,ginibreResidualOffDiagonal,Matrix.fromBlocks_apply₁₁,Matrix.zero_apply]
  have hR (i j : I) (hi : ¬P i) (hj : Q j) : M i j=0 := by
    cases hr : r i <;> cases hc : c j <;>
      simp_all only [P,Q,Sum.isLeft_inl,Sum.isLeft_inr,Sum.isRight_inl,Sum.isRight_inr,
        Bool.false_eq_true,not_false_eq_true,not_true_eq_false,
        M,Matrix.submatrix_apply,ginibreResidualOffDiagonal,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply]
  obtain ⟨⟨e⟩,⟨f⟩,h⟩ := norm_det_eq_mul_of_offDiagonal M P Q hL hR hM
  let iL (i : {i // P i}) := site (r i.val)
  let jL (i : {i // P i}) := site (c (e i).val)
  let iR (i : {i // ¬P i}) := site (r i.val)
  let jR (i : {i // ¬P i}) := site (c (f i).val)
  have hU : M.submatrix (Subtype.val : {i // P i}→I) (fun j ↦ (e j).val)=
      K.submatrix iL jL := by
    ext i j
    have hi := i.property
    have hj := (e j).property
    cases hr : r i.val <;> cases hc : c (e j).val <;>
      simp_all [P,Q,M,ginibreResidualOffDiagonal,iL,jL,site]
  have hD : M.submatrix (Subtype.val : {i // ¬P i}→I) (fun j ↦ (f j).val)=
      -(K.submatrix jR iR)ᴴ := by
    ext i j
    have hi := i.property
    have hj := (f j).property
    cases hr : r i.val <;> cases hc : c (f j).val <;>
      simp_all [P,Q,M,ginibreResidualOffDiagonal,iR,jR,site]
  have hSizeL : Fintype.card {i // P i}≤Fintype.card I :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hSizeR : Fintype.card {i // ¬P i}≤Fintype.card I :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hTotal : Fintype.card {i // P i}+Fintype.card {i // ¬P i}=Fintype.card I := by
    simpa only [Fintype.card_sum] using Fintype.card_congr (Equiv.sumCompl P)
  have hUpper : ‖(K.submatrix iL jL).det‖≤R^(Fintype.card {i // P i})*C :=
    hMinor _ hSizeL iL jL
  have hLower : ‖(-(K.submatrix jR iR)ᴴ).det‖≤R^(Fintype.card {i // ¬P i})*C := by
    simp only [Matrix.det_neg,Matrix.det_conjTranspose,norm_mul,norm_pow,norm_neg,norm_one,
      one_pow,one_mul,norm_star]
    exact hMinor _ hSizeR jR iR
  change ‖M.det‖≤R^(Fintype.card I)*C^2
  rw [h e f,hU,hD]
  refine (mul_le_mul hUpper hLower (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← pow_add,hTotal,pow_two]

theorem norm_det_submatrix_offDiagonal_crossoverRankOneCutStaircase_le {I : Type*}
    [Fintype I] [DecidableEq I] (a : Fin l→ℝ) (t : ℂ) (r c : I→J⊕J) :
    ‖((ginibreResidualOffDiagonal (crossoverRankOneCutStaircase a t)).submatrix r c).det‖≤
      ‖t‖^(Fintype.card I)*Real.exp (ginibreScalarDiagonalIntervalSupport (Fintype.card I) a) := by
  let C := Real.exp (1/2*ginibreScalarDiagonalIntervalSupport (Fintype.card I) a)
  have h := norm_det_submatrix_ginibreResidualOffDiagonal_le_of_minors
    (crossoverRankOneCutStaircase a t) r c (norm_nonneg t) (Real.exp_nonneg _)
    (fun _ _ _ hCard r c ↦ norm_det_submatrix_crossoverRankOneCutStaircase_le hCard a t r c)
  change _≤‖t‖^(Fintype.card I)*C^2 at h
  refine h.trans_eq ?_
  dsimp only [C]
  rw [pow_two, ← Real.exp_add]
  rw [show 1/2*ginibreScalarDiagonalIntervalSupport (Fintype.card I) a +
    1/2*ginibreScalarDiagonalIntervalSupport (Fintype.card I) a =
    ginibreScalarDiagonalIntervalSupport (Fintype.card I) a by ring]

theorem norm_det_submatrix_offDiagonal_crossoverRankOneModeStaircase_le {I : Type*}
    [Fintype I] [DecidableEq I] (a : Fin l→ℝ) (t : ℂ) (r c : I→A⊕A) :
    let b := Fin.snoc (α:=fun _ ↦ ℝ) a (-∑ i,a i)
    ‖((ginibreResidualOffDiagonal (t • crossoverRankOneModeStaircase b)).submatrix r c).det‖≤
      ‖t‖^(Fintype.card I)*Real.exp (ginibreScalarDiagonalIntervalSupport (Fintype.card I) a) := by
  intro b
  let e := crossoverRankOneModeSiteEquiv l
  let E := e.sumCongr e
  have hS : t • crossoverRankOneModeStaircase b=(crossoverRankOneCutStaircase a t).submatrix e e :=
    smul_crossoverRankOneModeStaircase_eq_cut a t
  have h : ginibreResidualOffDiagonal (t • crossoverRankOneModeStaircase b)=
      (ginibreResidualOffDiagonal (crossoverRankOneCutStaircase a t)).submatrix E E := by
    rw [hS]
    ext (i|i) (j|j) <;> rfl
  rw [h,Matrix.submatrix_submatrix]
  exact norm_det_submatrix_offDiagonal_crossoverRankOneCutStaircase_le a t (E ∘ r) (E ∘ c)

/-- The two diagonal unitary gauges preserve the absolute determinant
of every minor, with arbitrary row and column selections. -/
theorem norm_det_submatrix_diagonal_unit_gauge {I F : Type*}
    [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
    (M : Matrix F F ℂ) (u v : F→ℂ) (hu : ∀ j,‖u j‖=1) (hv : ∀ j,‖v j‖=1)
    (r c : I→F) :
    ‖((diagonal u*M*diagonal v).submatrix r c).det‖=‖(M.submatrix r c).det‖ := by
  have h : (diagonal u*M*diagonal v).submatrix r c=
      diagonal (u ∘ r)*(M.submatrix r c)*diagonal (v ∘ c) := by
    ext i j
    simp only [Matrix.submatrix_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,Function.comp_apply]
  rw [h,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal,norm_mul,norm_mul]
  simp [norm_prod,hu,hv]

end NHBandPoisson
