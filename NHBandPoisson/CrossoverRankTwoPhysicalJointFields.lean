module

public import NHBandPoisson.CrossoverRankTwoPhysicalSchurAffine

/-! The physical determinant has a uniform exponential growth bound
on compact pairs of positive-frame and angular paths. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Filter Set
open scoped Kronecker Matrix.Norms.L2Operator NNReal

namespace NHBandPoisson

local notation "F" => Fin 2
local notation "M" => Matrix F F ℂ
local notation "P" => F×F
local notation "N" => P⊕P
local notation "H" => Matrix P P ℂ
local notation "G" => ComplexUnitary F
local notation "State" => (C(unitInterval, F → ℝ) × C(unitInterval, F → F → ℂ))
local notation "Path" => C(unitInterval,EuclideanSpace ℂ P)
local notation "Ω" => State×Path
local notation "r" => Fintype.card N
local notation "PC" => C(unitInterval,Matrix (Fin r) (Fin r) ℂ)

def crossoverRankTwoJointFields (a : G) (c : ℂ) (z w : ℂ) (q : (Ω × ℂ)) : PC×PC :=
  crossoverPhysicalTensorPaths a (crossoverTensorSource !![z,0;0,w] !![z,q.2;0,w])
    c (crossoverPhysicalLimitGram q.1.1) q.1.2

def crossoverRankTwoJointDeterminant (a : G) (c z w : ℂ) (q : (Ω × ℂ)) : ℂ :=
  let E := crossoverRankTwoJointFields a c z w q
  crossoverBlockEulerResponseDeterminant E.1 E.2

set_option maxRecDepth 4096 in
theorem continuous_crossoverRankTwoJointFields (a : G) (c z w : ℂ) :
    Continuous (crossoverRankTwoJointFields a c z w) := by
  let p (q : (Ω × ℂ)) := crossoverPhysicalLimitGram q.1.1
  let y (q : (Ω × ℂ)) := q.1.2
  let Z (q : (Ω × ℂ)) := crossoverTensorSource !![z,0;0,w] !![z,q.2;0,w]
  have hZ : Continuous Z := by
    have hT : Continuous (fun q : (Ω × ℂ) ↦ (!![z,q.2;0,w]:M)) := by
      apply continuous_matrix
      intro i j
      fin_cases i <;> fin_cases j <;> simp <;> fun_prop
    unfold Z crossoverTensorSource
    apply continuous_matrix
    rintro ⟨i,j⟩ ⟨p,q⟩
    simp only [Matrix.sub_apply,Matrix.kronecker_apply]
    exact continuous_const.sub ((hT.matrix_elem i p).mul continuous_const)
  have hpy : Continuous (fun q : (Ω × ℂ) ↦ (p q,y q)) :=
    ((continuous_crossoverPhysicalLimitGram.comp continuous_fst.fst).prodMk continuous_fst.snd)
  have hlift : Continuous (fun v : (Ω × ℂ)×unitInterval ↦ ((p v.1,y v.1),v.2)) :=
    (hpy.comp continuous_fst).prodMk continuous_snd
  have hw : Continuous (fun v : (Ω × ℂ)×unitInterval ↦
      crossoverPhysicalTensorWeights a (p v.1).val (y v.1) v.2) :=
    (continuous_crossoverPhysicalTensorWeights a).comp hlift
  let e := (Fintype.equivFin N).symm
  have hZt : Continuous (fun v : ((Ω × ℂ))×unitInterval ↦ Z v.1) := hZ.comp continuous_fst
  apply Continuous.prodMk
  · apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_const.matrix_fromBlocks ((hZt.mul hw.snd).const_smul c).neg
      ((hZt.matrix_conjTranspose.mul hw.fst).const_smul c).neg continuous_const).matrix_submatrix e e
  · apply ContinuousMap.continuous_of_continuous_uncurry
    exact (hw.fst.matrix_fromBlocks continuous_const continuous_const hw.snd).matrix_submatrix e e

set_option maxRecDepth 4096 in
theorem continuous_crossoverRankTwoJointDeterminant (a : G) (c z w : ℂ) :
    Continuous (crossoverRankTwoJointDeterminant a c z w) := by
  let _ : NeZero r := ⟨Fintype.card_ne_zero⟩
  let read (v : PC×PC) := crossoverBlockEulerResponseDeterminant v.1 v.2
  have hRead : Continuous read := continuous_crossoverBlockEulerResponseDeterminant
  exact hRead.comp (continuous_crossoverRankTwoJointFields a c z w)

set_option maxRecDepth 4096 in
theorem exists_crossoverRankTwoJointFields_growth
    (a : G) (c z w : ℂ) (S : Set Ω) (hS : IsCompact S) :
    ∃ K b : ℝ,0≤K ∧ ∀ x∈S,∀ u,‖crossoverRankTwoJointDeterminant a c z w (x,u)‖≤
      K*Real.exp (b*‖u‖) := by
  let Z₀ := crossoverTensorSource !![z,0;0,w] !![z,0;0,w]
  let Z₁ := -((!![0,1;0,0]:M) ⊗ₖ (1:M))
  let e (x : Ω) (Z : H) := crossoverPhysicalTensorPaths a Z c (crossoverPhysicalLimitGram x.1) x.2
  let A₀ x := crossoverBlockEulerAugmentedPath (e x Z₀).1 (e x Z₀).2
  let A₁ x := crossoverBlockEulerAugmentedPath (e x Z₁).1 0
  let A₂ x := crossoverBlockEulerAugmentedPath (e x (Complex.I • Z₁)).1 0
  have he (Z : H) : Continuous (fun x : Ω ↦ e x Z) :=
    (continuous_crossoverPhysicalTensorPaths a Z).comp (continuous_const.prodMk
      ((continuous_crossoverPhysicalLimitGram.comp continuous_fst).prodMk continuous_snd))
  have h₀ : Continuous A₀ := continuous_crossoverBlockEulerAugmentedPath.comp (he Z₀)
  have h₁ : Continuous A₁ := continuous_crossoverBlockEulerAugmentedPath.comp ((he Z₁).fst.prodMk continuous_const)
  have h₂ : Continuous A₂ :=
    continuous_crossoverBlockEulerAugmentedPath.comp ((he (Complex.I • Z₁)).fst.prodMk continuous_const)
  let A x := (A₀ x,A₁ x,A₂ x)
  obtain ⟨B,hB⟩ := (hS.image (h₀.prodMk (h₁.prodMk h₂))).isBounded.exists_norm_le
  let b := max 0 B
  have hb : 0≤b := le_max_left _ _
  let _ : NeZero r := ⟨Fintype.card_ne_zero⟩
  refine ⟨(Nat.factorial r:ℝ)*Real.exp ((r:ℝ)*b),2*(r:ℝ)*b,by positivity,?_⟩
  intro x hx u
  have hBx : ‖A x‖≤b := (hB _ ⟨x,hx,rfl⟩).trans (le_max_right _ _)
  have h0x : ‖A₀ x‖≤b := (norm_fst_le (A x)).trans hBx
  have h1x : ‖A₁ x‖≤b := (norm_fst_le (A x).2).trans ((norm_snd_le (A x)).trans hBx)
  have h2x : ‖A₂ x‖≤b := (norm_snd_le (A x).2).trans ((norm_snd_le (A x)).trans hBx)
  let Z := crossoverTensorSource !![z,0;0,w] !![z,u;0,w]
  let L := crossoverPhysicalTensorEvolution a c (crossoverPhysicalLimitGram x.1) x.2
  let T := (crossoverBlockEulerAugmentedEvolution (k:=2)).comp L
  have hZ : Z=Z₀+u.re • Z₁+u.im • (Complex.I • Z₁) := crossoverRankTwoTensorSource_affine z w u
  have hAx : crossoverBlockEulerAugmentedPath (e x Z).1 (e x Z).2=
      A₀ x+u.re • A₁ x+u.im • A₂ x := by
    rw [show (e x Z).2=(e x Z₀).2 from crossoverPhysicalTensorReadout_source_eq _ _ _ _ _ _,
      crossoverBlockEulerAugmentedPath_eq_evolution_add]
    change T Z+crossoverBlockEulerAugmentedPath 0 (e x Z₀).2=_
    rw [hZ,map_add,map_add,map_smul,map_smul]
    rw [show A₀ x=T Z₀+crossoverBlockEulerAugmentedPath 0 (e x Z₀).2 from
      crossoverBlockEulerAugmentedPath_eq_evolution_add _ _]
    change T Z₀+u.re • T Z₁+u.im • T (Complex.I • Z₁)+_=
      T Z₀+_+u.re • T Z₁+u.im • T (Complex.I • Z₁)
    abel
  have hn : ‖crossoverBlockEulerAugmentedPath (e x Z).1 (e x Z).2‖≤b+2*b*‖u‖ := by
    rw [hAx]
    have hu₁ := mul_le_mul (Complex.abs_re_le_norm u) h1x (norm_nonneg _) (norm_nonneg _)
    have hu₂ := mul_le_mul (Complex.abs_im_le_norm u) h2x (norm_nonneg _) (norm_nonneg _)
    calc
      _ ≤ ‖A₀ x‖+‖u.re • A₁ x‖+‖u.im • A₂ x‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ b+‖u‖*b+‖u‖*b := by
        simp only [norm_smul,Real.norm_eq_abs]
        exact add_le_add (add_le_add h0x hu₁) hu₂
      _ = _ := by ring
  change ‖crossoverBlockEulerResponseDeterminant (e x Z).1 (e x Z).2‖≤_
  refine (norm_crossoverBlockEulerResponseDeterminant_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hn (by positivity))) (by positivity)).trans_eq ?_
  rw [mul_add,Real.exp_add]
  ring

end NHBandPoisson
