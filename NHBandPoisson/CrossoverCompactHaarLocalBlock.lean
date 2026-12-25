module

public import NHBandPoisson.CrossoverCompactHaarLocalFilter
public import NHBandPoisson.GinibreCyclicHaarJacobian

/-! The diagonal block of the compact filter has the exact local
Haar factor of a power map with a fixed left translation. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped Topology Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => Fin k × Fin k
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "V" => (I→ℝ)

private theorem fderiv_crossoverCompactLogCoordinateRight_det (a b : ℝ) (X Y : M)
    (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hD : DifferentiableAt ℝ (fun p : M×M ↦ ginibreHermitianLogProduct p.1 p.2) (a • X,b • Y)) :
    (fderiv ℝ (crossoverCompactLogCoordinateRight (ginibreHermitianCoordinateReadout k (a • X)) b)
      (ginibreHermitianCoordinateReadout k Y)).det=(ginibreAngularLocalRightBlock a b X Y).det := by
  let H := ginibreHermitianCoordinateMap k
  let rd := ginibreHermitianCoordinateReadout k
  let x := rd (a • X)
  let y := rd Y
  let p (z : V) := (H x,b • H z)
  let f (p : M×M) := ginibreHermitianLogProduct p.1 p.2
  let F := crossoverCompactLogCoordinateRight x b
  let P : V→L[ℝ] M×M := (0:V→L[ℝ]M).prod (b • H)
  have hx : H x=a • X := ginibreHermitianCoordinateMap_readout_of_isHermitian _ (hX.smul (IsSelfAdjoint.all a))
  have hy : H y=Y := ginibreHermitianCoordinateMap_readout_of_isHermitian _ hY
  have hp : p y=(a • X,b • Y) := by dsimp only [p]; rw [hx,hy]
  have hF : F=rd ∘ f ∘ p := by
    funext z
    change rd (ginibreHermitianLogProduct (H x) (H (b • z)))=rd (ginibreHermitianLogProduct (H x) (b • H z))
    rw [map_smul]
  have hP : HasFDerivAt p P y := HasFDerivAt.prodMk (hasFDerivAt_const _ _)
    ((b • H).hasFDerivAt)
  have hdf := rd.hasFDerivAt.comp y (((hp.symm ▸ hD).hasFDerivAt).comp y hP)
  rw [← hF] at hdf
  change (fderiv ℝ F y).toLinearMap.det=(ginibreAngularLocalRightBlock a b X Y).det
  rw [← LinearMap.det_toMatrix',hdf.fderiv]
  congr 1
  ext i j
  change rd (fderiv ℝ f (p y) (P (Pi.single j 1))) i =
    rd (fderiv ℝ f (a • X,b • Y) (a • H (0:V),b • H (Pi.single j 1))) i
  have hApply : P (Pi.single j 1)=(0,b • H (Pi.single j 1)) := by
    simp [P]
  rw [hp,hApply,map_zero,smul_zero]

theorem exists_ginibreExponentialChartDensity_mul_abs_det_angularRightBlock (k₀ : ℕ) :
    ∃ δ>0,∀ (a b : ℝ) (X Y : Matrix (Fin k₀) (Fin k₀) ℂ),
      X.IsHermitian → Y.IsHermitian → ‖a • X‖<δ → ‖b • Y‖<δ →
      let Z := ginibreHermitianLogProduct (a • X) (b • Y)
      let rd := ginibreHermitianCoordinateReadout k₀
      ginibreExponentialChartDensity (rd Z) * |(ginibreAngularLocalRightBlock a b X Y).det| =
        |b|^(k₀*k₀)*ginibreExponentialChartDensity (b • rd Y) := by
  obtain ⟨r,hr,hLocal⟩ := exists_ginibreExponentialChartDensity_mul_abs_det_localFilter k₀
  obtain ⟨e,he,hDiff⟩ := exists_ginibreHermitianLogProduct_differentiableAt_real (k:=k₀)
  refine ⟨min r e,lt_min hr he,?_⟩
  intro a b X Y hX hY hA hB Z rd
  let x := rd (a • X)
  let y := rd Y
  have hx : ‖x‖<r := (norm_ginibreHermitianCoordinateReadout_le_operator _).trans_lt
    (hA.trans_le (min_le_left _ _))
  have hy : ‖b • y‖<r := by
    change ‖b • rd Y‖<r
    rw [← map_smul]
    exact (norm_ginibreHermitianCoordinateReadout_le_operator _).trans_lt (hB.trans_le (min_le_left _ _))
  have hd := hDiff (a • X,b • Y) ((max_lt hA hB).trans_le (min_le_right _ _))
  have hh := hLocal x y b hx hy
  let F := crossoverCompactLogCoordinateRight x b
  have hF : F y=rd Z := by
    change rd (ginibreHermitianLogProduct (ginibreHermitianCoordinateMap k₀ x)
      (ginibreHermitianCoordinateMap k₀ (b • y)))=rd Z
    rw [map_smul,show ginibreHermitianCoordinateMap k₀ x=a • X from
      ginibreHermitianCoordinateMap_readout_of_isHermitian _ (hX.smul (IsSelfAdjoint.all a)),
      show ginibreHermitianCoordinateMap k₀ y=Y from ginibreHermitianCoordinateMap_readout_of_isHermitian _ hY]
  have hDet : (fderiv ℝ F y).det=(ginibreAngularLocalRightBlock a b X Y).det :=
    fderiv_crossoverCompactLogCoordinateRight_det a b X Y hX hY hd
  change ginibreExponentialChartDensity (F y) * |(fderiv ℝ F y).det| = _ at hh
  rwa [hF,hDet] at hh

end NHBandPoisson
