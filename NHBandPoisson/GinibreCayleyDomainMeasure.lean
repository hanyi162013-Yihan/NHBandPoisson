module

public import NHBandPoisson.GinibreCayleyCoordinateDomain
public import NHBandPoisson.GinibreCayleyPoleLines
public import NHBandPoisson.GinibreScalarLineNull
public import Mathlib.Topology.Instances.Matrix

/-! The domain of Cayley left translation is conull in the real Hermitian coordinates. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "V" => (F × F → ℝ)

theorem continuous_ginibreCayleyTranslationQ_coords (u : U) :
    Continuous (fun x : V ↦ ginibreCayleyTranslationQ u (ginibreHermitianCoordinateMap k x)) := by
  have hC := (ginibreHermitianCoordinateMap k).continuous
  have hI : Continuous (fun x : V ↦ Complex.I • ginibreHermitianCoordinateMap k x) :=
    (continuous_const_smul Complex.I).comp hC
  exact ((continuous_const.mul (continuous_const.add hI))).add (continuous_const.sub hI)

theorem isOpen_ginibreCayleyTranslationDomain (u : U) :
    IsOpen (ginibreCayleyTranslationDomain u) := by
  unfold ginibreCayleyTranslationDomain
  simp only [isUnit_iff_ne_zero]
  exact isOpen_ne_fun ((continuous_ginibreCayleyTranslationQ_coords u).matrix_det) continuous_const

theorem volume_ginibreCayleyTranslationDomain_compl (u : U) :
    (volume : Measure V) (ginibreCayleyTranslationDomain u)ᶜ=0 := by
  let v := ginibreHermitianCoordinateReadout k (1:M)
  have hv : ginibreHermitianCoordinateMap k v=1 :=
    ginibreHermitianCoordinateMap_readout_of_isHermitian (1:M) Matrix.isHermitian_one
  apply volume_eq_zero_of_countable_scalar_lines volume _ (isOpen_ginibreCayleyTranslationDomain u).measurableSet.compl v
  intro x
  have hH : (ginibreHermitianCoordinateMap k x).IsHermitian := by
    rw [ginibreHermitianCoordinateMap_apply]
    exact isHermitian_ginibreHermitianRealCoordinates x
  apply (finite_ginibreCayleyPoles_scalar_line u (ginibreHermitianCoordinateMap k x) hH).countable.mono
  intro t ht
  change ¬IsUnit (ginibreCayleyTranslationQ u (ginibreHermitianCoordinateMap k (x+t • v))).det at ht
  rw [map_add,map_smul,hv] at ht
  exact ht

end NHBandPoisson
