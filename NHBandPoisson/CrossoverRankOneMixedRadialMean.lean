module

public import NHBandPoisson.CrossoverRankOneSchurSpecial
public import NHBandPoisson.CrossoverRankOneRadialSubstitution
public import NHBandPoisson.CrossoverRankOneMixedRadialIdentity

/-! In the mixed-source Schur polynomial the regular radials can be
replaced by their weighted means at the test energy. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace NHBandPoisson

private theorem fromBlocks_compressed_diagonal_eq_add_rankOne {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (Q : Matrix I K ℂ) (t r : I → ℂ) (B C D : Matrix K K ℂ) :
    Matrix.fromBlocks (Qᴴ*Matrix.diagonal (fun j ↦ r j*t j)*Q) B C D =
      Matrix.fromBlocks 0 B C D + ∑ j, r j • Matrix.vecMulVec
        (Sum.elim (fun i ↦ star (Q j i)) (fun _ ↦ 0)) (Sum.elim (fun i ↦ t j*Q j i) (fun _ ↦ 0)) := by
  ext (i|i) (j|j)
  · simp only [Matrix.fromBlocks_apply₁₁,Matrix.add_apply,Matrix.zero_apply,zero_add,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,Sum.elim_inl]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply]
    apply Finset.sum_congr rfl
    intro s _
    ring
  · simp [Matrix.sum_apply,Matrix.vecMulVec_apply]
  · simp [Matrix.sum_apply,Matrix.vecMulVec_apply]
  · simp [Matrix.sum_apply,Matrix.vecMulVec_apply]

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "X" => Fin 1 × Fin 1
local notation "K" => X × Fin l
local notation "A" => K ⊕ X
local notation "M" => Matrix (Fin 1) (Fin 1) ℂ
local notation "Prev" => Equiv.symm (finRotate (l+1))

set_option maxHeartbeats 1500000 in
theorem exists_crossoverRankOneMixedSiteMatrix_eq_rankOne (b y : J→ℝ)
    (a z : ℂ) (Q₀ : Matrix A K ℂ) :
    ∃ u v : J → (K ⊕ K) → ℂ, ∀ r : J → ℂ,
      crossoverRankOneSiteMatrix b y a Q₀ r+crossoverScalarSourceShift (z-a) =
        (crossoverRankOneSiteMatrix b y a Q₀ 0+crossoverScalarSourceShift (z-a))+
          ∑ j, r j • Matrix.vecMulVec (u j) (v j) := by
  let e := ginibreCycleModeToRingIndex l X
  let : Unique X := ⟨⟨(0,0)⟩,fun _ ↦ Subsingleton.elim _ _⟩
  let p := e.trans (Equiv.prodUnique J X)
  let Y := crossoverRankOneAngularFrame y
  let t (i : J) := (Y i).val 0 0
  let Q := Q₀.submatrix p.symm id
  let B (r : J→ℂ) := (ginibreRingFlavorDiagonal
    (fun i ↦ crossoverRankOneScalarMatrix (r i)*(Y i).val)).submatrix e e
  have hB (r : J→ℂ) : B r=(Matrix.diagonal (fun i ↦ r i*t i)).submatrix p p := by
    ext i j
    have hi : (e i).2=(0,0) := Subsingleton.elim _ _
    have hj : (e j).2=(0,0) := Subsingleton.elim _ _
    have hij : (e i).1=(e j).1 ↔ i=j := p.injective.eq_iff
    simp [B,p,Y,t,ginibreRingFlavorDiagonal,ginibreRingFlavorBlocks,Matrix.submatrix_apply,
      Matrix.diagonal_apply,Matrix.ite_apply,hi,hj,hij,crossoverRankOneScalarMatrix]
  have hQ : Q.submatrix p id=Q₀ := by
    ext i j
    simp [Q,Matrix.submatrix_apply]
  have hGram (r : J→ℂ) : Q₀ᴴ*B r*Q₀=Qᴴ*Matrix.diagonal (fun i ↦ r i*t i)*Q := by
    rw [hB r,← hQ]
    simp only [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id]
  let u (j : J) := Sum.elim (fun i ↦ star (Q j i)) (fun _ : K ↦ (0:ℂ))
  let v (j : J) := Sum.elim (fun i ↦ t j*Q j i) (fun _ : K ↦ (0:ℂ))
  refine ⟨u,v,fun r ↦ ?_⟩
  let g (i : J) := crossoverRankOneScalarMatrix (Real.exp (-b (Prev i)/2):ℂ)
  let h (i : J) := crossoverRankOneScalarMatrix (Real.exp (b i/2):ℂ)
  let Θ := (ginibreRingThetaMatrix g h).submatrix e e
  let K₀ := (ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h Y)).submatrix e e
  let H := ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)
  let D := H*ginibreFlavoredCycleDifference l*H⁻¹
  let P := crossoverScalarSourceShift (I₀:=K) (z-a)
  change ginibreSpecialSiteCompressed (B r) Θ K₀ D a Q₀+P =
    (ginibreSpecialSiteCompressed (B 0) Θ K₀ D a Q₀+P)+_
  unfold ginibreSpecialSiteCompressed
  rw [hGram r,hGram 0]
  simp only [Pi.zero_apply,zero_mul,Matrix.diagonal_zero,Matrix.mul_zero,Matrix.zero_mul]
  rw [fromBlocks_compressed_diagonal_eq_add_rankOne Q t r]
  change (_+∑ j,r j • Matrix.vecMulVec (u j) (v j))+P=_
  abel

set_option maxHeartbeats 1600000 in
theorem integral_crossoverRankOneMixedSiteDeterminant_eq_mean
    (b y : J→ℝ) (a z : ℂ) (Q₀ : Matrix A K ℂ) (n : ℕ) (W : ℝ) (hW : 0<W)
    (h₀ : ∀ j : J, crossoverRankOneRadialMoment n 0 W ((‖z‖^2:ℝ):ℂ)
      (crossoverRankOneAngularFactor (y (Prev j)) (y j))≠0) :
    let q := ((‖z‖^2:ℝ):ℂ)
    let T (i : J) := crossoverRankOneAngularFactor (y (Prev i)) (y i)
    let R (i : J) := crossoverRankOneRadialMoment n 1 W q (T i) /
      crossoverRankOneRadialMoment n 0 W q (T i)
    (∫ r : J→ℝ, (∏ i,(q+T i*(r i:ℂ))^n) *
        crossoverRankOneMixedSiteDeterminant b y a z Q₀ (fun i ↦ (r i:ℂ))
        ∂Measure.pi (fun _ ↦ expMeasure W)) =
      (∏ i,crossoverRankOneRadialMoment n 0 W q (T i)) *
        crossoverRankOneMixedSiteDeterminant b y a z Q₀ R := by
  intro q T R
  let e := crossoverRadialScalingEquiv J W hW.ne'
  have hE : MeasurePreserving e (Measure.pi (fun _ : J ↦ expMeasure 1))
      (Measure.pi (fun _ : J ↦ expMeasure W)) := measurePreserving_crossoverUnitExpScale_pi hW
  rw [← hE.integral_comp']
  obtain ⟨u,v,hD⟩ := exists_crossoverRankOneMixedSiteMatrix_eq_rankOne b y a z Q₀
  let A₀ := crossoverRankOneSiteMatrix b y a Q₀ 0+crossoverScalarSourceShift (z-a)
  unfold crossoverRankOneMixedSiteDeterminant
  calc
    _ = ∫ x : J→ℝ, (∏ j,(q+T j*(x j/W:ℝ))^n) *
        (A₀+∑ j,((x j/W:ℝ):ℂ) • Matrix.vecMulVec (u j) (v j)).det
          ∂Measure.pi (fun _ ↦ expMeasure 1) := by
      apply integral_congr_ae (ae_of_all _ ?_)
      intro x
      change (∏ j,(q+T j*(x j/W:ℝ))^n) *
          (crossoverRankOneSiteMatrix b y a Q₀ (fun j ↦ ((x j/W:ℝ):ℂ))+
            crossoverScalarSourceShift (z-a)).det = _
      rw [hD]
    _ = _ := by
      rw [hD R]
      exact integral_crossoverRankOneRadials_eq_mean A₀ u v n W q T h₀

set_option maxHeartbeats 1700000 in
/-- Integrate exactly the ordinary radials on a selected set of sites,
leaving the remaining radials fixed. The polynomial uses the test energy. -/
theorem integral_crossoverRankOneMixedSiteDeterminant_eq_mean_on
    (b y : J→ℝ) (a z : ℂ) (Q₀ : Matrix A K ℂ) (S : Finset J) (R₀ : J→ℂ)
    (n : ℕ) (W : ℝ) (hW : 0<W)
    (h₀ : ∀ i∈S, crossoverRankOneRadialMoment n 0 W ((‖z‖^2:ℝ):ℂ)
      (crossoverRankOneAngularFactor (y (Prev i)) (y i))≠0) :
    let q := ((‖z‖^2:ℝ):ℂ)
    let T (i : J) := crossoverRankOneAngularFactor (y (Prev i)) (y i)
    let R (i : S) := crossoverRankOneRadialMoment n 1 W q (T i.val) /
      crossoverRankOneRadialMoment n 0 W q (T i.val)
    (∫ r : S→ℝ, (∏ i : S,(q+T i.val*(r i:ℂ))^n) *
        crossoverRankOneMixedSiteDeterminant b y a z Q₀
          (crossoverRankOneReplaceRadials S (fun i ↦ (r i:ℂ)) R₀)
        ∂Measure.pi (fun _ ↦ expMeasure W)) =
      (∏ i : S,crossoverRankOneRadialMoment n 0 W q (T i.val)) *
        crossoverRankOneMixedSiteDeterminant b y a z Q₀
          (crossoverRankOneReplaceRadials S R R₀) := by
  intro q T R
  let e := crossoverRadialScalingEquiv S W hW.ne'
  have hE : MeasurePreserving e (Measure.pi (fun _ : S ↦ expMeasure 1))
      (Measure.pi (fun _ : S ↦ expMeasure W)) := measurePreserving_crossoverUnitExpScale_pi hW
  rw [← hE.integral_comp']
  obtain ⟨u,v,hD⟩ := exists_crossoverRankOneMixedSiteMatrix_eq_rankOne b y a z Q₀
  let C (r : J→ℂ) := crossoverRankOneSiteMatrix b y a Q₀ r+crossoverScalarSourceShift (z-a)
  let K₀ (i : J) := Matrix.vecMulVec (u i) (v i)
  let B := C (crossoverRankOneReplaceRadials S 0 R₀)
  have hSplit (r : S→ℂ) :
      C (crossoverRankOneReplaceRadials S r R₀)=B+∑ i : S,r i • K₀ i.val := by
    let φ := Equiv.sumCompl (fun i : J ↦ i∈S)
    unfold B C
    rw [hD (crossoverRankOneReplaceRadials S r R₀),hD (crossoverRankOneReplaceRadials S 0 R₀)]
    have hSum (s : S→ℂ) :
        (∑ j,crossoverRankOneReplaceRadials S s R₀ j • K₀ j)=
          (∑ i : S,s i • K₀ i.val)+∑ i : {i : J // i∉S},R₀ i.val • K₀ i.val := by
      rw [← φ.sum_comp (fun j ↦ crossoverRankOneReplaceRadials S s R₀ j • K₀ j),Fintype.sum_sum_type]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by
          change crossoverRankOneReplaceRadials S s R₀ i.val • K₀ i.val=_
          simp only [crossoverRankOneReplaceRadials,dite_eq_left i.property]
      · exact Finset.sum_congr rfl fun i _ ↦ by
          change crossoverRankOneReplaceRadials S s R₀ i.val • K₀ i.val=_
          simp only [crossoverRankOneReplaceRadials,dite_eq_right i.property]
    rw [hSum r,hSum (0 : S→ℂ)]
    simp only [Pi.zero_apply,zero_smul,Finset.sum_const_zero,zero_add]
    abel
  unfold crossoverRankOneMixedSiteDeterminant
  calc
    _ = ∫ x : S→ℝ, (∏ i : S,(q+T i.val*(x i/W:ℝ))^n) *
        (B+∑ i : S,((x i/W:ℝ):ℂ) • K₀ i.val).det ∂Measure.pi (fun _ ↦ expMeasure 1) := by
      apply integral_congr_ae (ae_of_all _ ?_)
      intro x
      change (∏ i : S,(q+T i.val*(x i/W:ℝ))^n) *
        (C (crossoverRankOneReplaceRadials S (fun i ↦ ((x i/W:ℝ):ℂ)) R₀)).det=_
      rw [hSplit]
    _ = _ := by
      change _=(∏ i : S,crossoverRankOneRadialMoment n 0 W q (T i.val))*
        (C (crossoverRankOneReplaceRadials S R R₀)).det
      rw [hSplit]
      exact integral_crossoverRankOneRadials_eq_mean B (u ∘ Subtype.val) (v ∘ Subtype.val)
        n W q (T ∘ Subtype.val) (fun i ↦ h₀ i.val i.property)

end NHBandPoisson
