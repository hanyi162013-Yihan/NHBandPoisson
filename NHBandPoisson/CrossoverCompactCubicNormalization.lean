module

public import NHBandPoisson.CrossoverCompactFreeHeatCubicCoupling
public import NHBandPoisson.CrossoverCompactWickChannelReadout
public import NHBandPoisson.GinibreLinearAngularPhase

/-! The exact diffusion scaling of the compact linear-filter cubic
turns its Gaussian score into the normalized cyclic Wick sum. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {k L : ℕ}
local notation "I" => Fin k×Fin k
local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem crossoverCompactGaussianStepLog_eq (t : ℝ) (x : I→ℝ) :
    crossoverCompactGaussianStepLog t x=Real.sqrt t • crossoverCompactFrobeniusCoordinates k x := by
  rw [← map_smul,crossoverCompactFrobeniusCoordinates_apply,← ginibreHermitianCoordinateMap_apply]
  rfl

private theorem crossoverTraceCoordinateMatrix_compactBasis (x : I→ℝ) :
    crossoverTraceCoordinateMatrix (crossoverCompactHermitianBasis k) (fun p ↦ (x p:ℂ)) =
      crossoverCompactFrobeniusCoordinates k x := by
  have h := congrArg (crossoverCompactFrobeniusCoordinates k) (pi_eq_sum_univ' x)
  rw [map_sum] at h
  rw [h]
  simp only [crossoverTraceCoordinateMatrix,crossoverCompactHermitianBasis,
    map_smul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ext i j
  rfl

private theorem crossoverCompactFilteredMatrix_compactBasis (e : Equiv.Perm (Fin L))
    (T : Finset ℕ) (w : ℕ→ℝ) (x : Fin L×I→ℝ) (i : Fin L) :
    crossoverCompactFilteredMatrix (crossoverCompactHermitianBasis k) e T w x i =
      ∑ d∈T,w d • crossoverCompactFrobeniusCoordinates k (fun p ↦ x ((e^d) i,p)) := by
  rw [crossoverCompactFilteredMatrix,crossoverTraceCoordinateMatrix_compactBasis]
  simp_rw [← map_smul]
  rw [← map_sum]
  congr 1
  funext p
  simp only [crossoverFilteredCoordinate,crossoverFilteredInnovation,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]

theorem ginibreCyclicLinearFilterInverse_gaussianStepLog (q t : ℝ) (hq : 0≤q) (hq₁ : q<1)
    (e : Equiv.Perm (Fin L)) (x : Fin L×I→ℝ) (i : Fin L) :
    let a := ginibreAngularIncrementWeight q
    let w := crossoverScalarARWeight q L
    ginibreCyclicLinearFilterInverse e a (1-a) L
      (fun j ↦ crossoverCompactGaussianStepLog t (fun p ↦ x (j,p))) i =
      (Real.sqrt (2*(1-q)/3)*Real.sqrt t) •
        crossoverCompactFilteredMatrix (crossoverCompactHermitianBasis k) e (Finset.range L) w x i := by
  intro a w
  let b := 1-a
  let r := -a/b
  let d := (b*(1-r^L))⁻¹
  let s := Real.sqrt (2*(1-q)/3)
  have hs : 0<s := Real.sqrt_pos.mpr (by linarith)
  have hIter (j : ℕ) (i : Fin L) : ((e : Fin L→Fin L)^[j]) i=(e^j) i := by
    induction j generalizing i with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply,pow_succ,Equiv.Perm.mul_apply,ih]
  rw [crossoverCompactFilteredMatrix_compactBasis,ginibreCyclicLinearFilterInverse,ginibreCyclicGeometricSum]
  change d • (∑ j∈Finset.range L,r^j •
    crossoverCompactGaussianStepLog t (fun p ↦ x (((e : Fin L→Fin L)^[j]) i,p)))=_
  simp only [hIter,crossoverCompactGaussianStepLog_eq,Finset.smul_sum,smul_smul]
  apply Finset.sum_congr rfl
  intro j _
  have hw : w j=s⁻¹*d*r^j := crossoverScalarARWeight_eq_compact q hq hq₁ L j
  rw [hw]
  congr 1
  field_simp
  ring

private theorem sum_im_ginibreAngularLogCubic_smul {J : Type*} [Fintype J]
    (e : J≃J) (q c : ℝ) (X : J→M) :
    (∑ i,(ginibreAngularLogCubic q (c • X (e i)) (c • X i)).im)=
      c^3*∑ i,(ginibreAngularLogCubic q (X (e i)) (X i)).im := by
  have h := congrArg Complex.im (sum_ginibreAngularLogCubic_eq_mixed e q (fun i ↦ c • X i))
  rw [Complex.im_sum] at h
  rw [h]
  simp only [ginibreAngularMixedCubic_smul_smul,← Finset.smul_sum]
  have h' := congrArg Complex.im (sum_ginibreAngularLogCubic_eq_mixed e q X)
  rw [Complex.im_sum] at h'
  rw [h',mul_smul_comm,Complex.smul_im,smul_eq_mul]

theorem crossoverCompactLinearCubicPhase_gaussian_eq_wick [NeZero L]
    (q t W : ℝ) (hq : 0≤q) (hq₁ : q<1) (ht : 0<t) (hW : 0<W)
    (hScale : W*(2*(1-q)/3)*t=1) (x : Fin L×I→ℝ) :
    let H := crossoverCompactHermitianBasis k
    let w := crossoverScalarARWeight q L
    crossoverCompactLinearCubicPhase q W
      (fun i ↦ crossoverCompactGaussianStepLog t (fun p ↦ x (i,p))) =
      Real.sqrt ((L:ℝ)/W)*crossoverNormalizedChannelWickSumOn
        (crossoverCompactWickTerms I (Finset.range L)) crossoverCompactWickLag
        crossoverCompactWickLabel (crossoverCompactWickCoefficient H w) Finset.univ x := by
  intro H w
  let s := Real.sqrt (2*(1-q)/3)*Real.sqrt t
  let e := (finRotate L).symm
  let X := crossoverCompactFilteredMatrix H e (Finset.range L) w x
  let F := ∑ i,(ginibreAngularLogCubic q (X (e i)) (X i)).im
  have hX (i : Fin L) : ginibreCyclicLinearFilterInverse e (ginibreAngularIncrementWeight q)
      (1-ginibreAngularIncrementWeight q) L
        (fun j ↦ crossoverCompactGaussianStepLog t (fun p ↦ x (j,p))) i=s • X i :=
    ginibreCyclicLinearFilterInverse_gaussianStepLog q t hq hq₁ e x i
  have hWick := crossoverNormalizedChannelWickSumOn_compact H q (Finset.range L) w x
  change _ = (Real.sqrt L)⁻¹*F at hWick
  unfold crossoverCompactLinearCubicPhase
  change W*(∑ i,(ginibreAngularLogCubic q
    (ginibreCyclicLinearFilterInverse e (ginibreAngularIncrementWeight q)
      (1-ginibreAngularIncrementWeight q) L _ (e i))
    (ginibreCyclicLinearFilterInverse e (ginibreAngularIncrementWeight q)
      (1-ginibreAngularIncrementWeight q) L _ i)).im)=_
  simp_rw [hX]
  rw [sum_im_ginibreAngularLogCubic_smul,hWick]
  change W*(s^3*F)=Real.sqrt ((L:ℝ)/W)*((Real.sqrt L)⁻¹*F)
  have hs : s=(Real.sqrt W)⁻¹ := by
    have hc : 0≤2*(1-q)/3 := by linarith
    have hSq : W*s^2=1 := by
      unfold s
      rw [mul_pow,Real.sq_sqrt hc,Real.sq_sqrt ht.le,← mul_assoc,hScale]
    have h : (Real.sqrt W*s)^2=1 := by rw [mul_pow,Real.sq_sqrt hW.le,hSq]
    have hNonneg : 0≤Real.sqrt W*s := by unfold s; positivity
    have hOne : Real.sqrt W*s=1 := by nlinarith
    rw [← one_div]
    exact (eq_div_iff (Real.sqrt_pos.mpr hW).ne').mpr (by rwa [mul_comm])
  have hL : Real.sqrt (L:ℝ)≠0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast NeZero.pos L)
  rw [hs,Real.sqrt_div (Nat.cast_nonneg _)]
  nth_rw 1 [← Real.sq_sqrt hW.le]
  field_simp

end NHBandPoisson
