module

public import NHBandPoisson.GinibreHermitianRealVolume
public import NHBandPoisson.GinibreComplexFrobenius
public import NHBandPoisson.QuadraticRingIncrementDensity
public import NHBandPoisson.HermitianMatrixCongruence

/-! The positive-frame quadratic energy is a sum of the established scalar ring energies. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate

namespace NHBandPoisson

abbrev GinibreHermitianComponent (k : ℕ) :=
  Fin k ⊕ (FlagLowerEntry k ⊕ FlagLowerEntry k)

variable {k L : ℕ}
local notation "X" => HermitianMatrixCoordinates k
local notation "K" => GinibreHermitianComponent k

def ginibreHermitianTangentComponent (x : X) : K → ℝ
  | .inl i => x.1 i
  | .inr (.inl p) => Real.sqrt 2*(x.2 p).re
  | .inr (.inr p) => Real.sqrt 2*(x.2 p).im

theorem ginibreHermitianTangentComponent_sub (x y : X) (p : K) :
    ginibreHermitianTangentComponent (x-y) p =
      ginibreHermitianTangentComponent x p-ginibreHermitianTangentComponent y p := by
  rcases p with i|p
  · rfl
  · rcases p with p|p
    · change Real.sqrt 2*((x.2 p-y.2 p).re)=_
      rw [Complex.sub_re,mul_sub]
      rfl
    · change Real.sqrt 2*((x.2 p-y.2 p).im)=_
      rw [Complex.sub_im,mul_sub]
      rfl

theorem ginibreHermitianFrobeniusSq_eq_component (x : X) :
    ginibreComplexFrobeniusSq (hermitianMatrixOfCoordinates x) =
      ∑ p : K, ginibreHermitianTangentComponent x p ^ 2 := by
  let A := hermitianMatrixOfCoordinates x
  let e := ginibreHermitianRealIndex k
  have hSum : (∑ i, ∑ j, ‖A i j‖^2)=(∑ p : Fin k × Fin k, ‖A p.1 p.2‖^2) := by
    rw [Fintype.sum_prod_type]
  have hE : (∑ p : Fin k × Fin k, ‖A p.1 p.2‖^2) =
      ∑ p : K, ‖A (e p).1 (e p).2‖^2 :=
    (Fintype.sum_equiv e (fun p : K ↦ ‖A (e p).1 (e p).2‖^2)
      (fun p : Fin k × Fin k ↦ ‖A p.1 p.2‖^2) (fun _ ↦ rfl)).symm
  change (∑ j, ∑ i, ‖A i j‖^2)=_
  rw [Finset.sum_comm (f:=fun j i ↦ ‖A i j‖^2),hSum,hE]
  simp only [Fintype.sum_sum_type,ginibreHermitianTangentComponent]
  have hDiag (i : Fin k) : ‖A (e (.inl i)).1 (e (.inl i)).2‖^2=(x.1 i)^2 := by
    change ‖hermitianMatrixOfCoordinates x i i‖^2=_
    rw [hermitianMatrixOfCoordinates_diag,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hUpper (p : FlagLowerEntry k) : ‖A (e (.inr (.inl p))).1 (e (.inr (.inl p))).2‖^2=‖x.2 p‖^2 := by
    change ‖hermitianMatrixOfCoordinates x p.1 p.2.val‖^2=_
    rw [hermitianMatrixOfCoordinates_above x p.2.property]
  have hLower (p : FlagLowerEntry k) : ‖A (e (.inr (.inr p))).1 (e (.inr (.inr p))).2‖^2=‖x.2 p‖^2 := by
    change ‖hermitianMatrixOfCoordinates x p.2.val p.1‖^2=_
    rw [hermitianMatrixOfCoordinates_below x p.2.property,Complex.norm_conj]
  simp_rw [hDiag,hUpper,hLower]
  congr 1
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num),← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

def ginibrePositiveFrameQuadratic (q : ℝ) (Y : Fin L → X) : ℝ :=
  ((1-q)/3)*(∑ i, ginibreComplexFrobeniusSq (hermitianMatrixOfCoordinates (Y i))) +
    ((2*q-1)/18)*(∑ i, ginibreComplexFrobeniusSq
      (hermitianMatrixOfCoordinates (Y i-Y ((finRotate L).symm i))))

theorem ginibrePositiveFrameQuadratic_eq_scalar (q : ℝ) (Y : Fin L → X) :
    ginibrePositiveFrameQuadratic q Y =
      ∑ p : K, quadraticRingEnergy q (fun i ↦ ginibreHermitianTangentComponent (Y i) p) := by
  simp_rw [ginibrePositiveFrameQuadratic,ginibreHermitianFrobeniusSq_eq_component,
    ginibreHermitianTangentComponent_sub,quadraticRingEnergy_eq]
  rw [Finset.sum_comm (f:=fun i p ↦ ginibreHermitianTangentComponent (Y i) p ^ 2),
    Finset.sum_comm
      (f:=fun i p ↦ (ginibreHermitianTangentComponent (Y i) p-
        ginibreHermitianTangentComponent (Y ((finRotate L).symm i)) p)^2)]
  simp only [Finset.sum_add_distrib,Finset.mul_sum]

end NHBandPoisson
