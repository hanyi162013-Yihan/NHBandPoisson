module

public import NHBandPoisson.GinibreRealCongruenceDeterminant
public import NHBandPoisson.SimpleSpectrum
public import Mathlib.Algebra.BigOperators.Pi

/-! A Hermitian matrix in Lebesgue coordinates has simple spectrum
almost everywhere. The real coordinates are embedded as atomless
complex inputs to the existing polynomial null-set theorem. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "V" => (F × F → ℝ)
local notation "P" => MvPolynomial (F × F) ℂ

private def ginibreSymbolicHermitian (k : ℕ) : Matrix (Fin k) (Fin k) (MvPolynomial (Fin k × Fin k) ℂ) :=
  Matrix.of fun i j ↦ ∑ p : Fin k × Fin k,
    MvPolynomial.C ((ginibreHermitianCoordinateMap k (Pi.single p 1)) i j)*MvPolynomial.X p

private theorem ginibreSymbolicHermitian_map_eval (x : V) :
    (ginibreSymbolicHermitian k).map (MvPolynomial.eval (fun p ↦ (x p:ℂ))) =
      ginibreHermitianCoordinateMap k x := by
  have hx := congrArg (ginibreHermitianCoordinateMap k) (pi_eq_sum_univ' x)
  rw [map_sum] at hx
  ext i j
  have hh := congrArg (fun A : M ↦ A i j) hx
  rw [Matrix.sum_apply] at hh
  simp only [ginibreSymbolicHermitian,Matrix.map_apply,Matrix.of_apply,map_sum,map_mul,
    MvPolynomial.eval_C,MvPolynomial.eval_X]
  rw [hh]
  apply Finset.sum_congr rfl
  intro p _
  rw [map_smul,Matrix.smul_apply,Complex.real_smul,mul_comm]

private theorem ginibreSymbolicHermitian_resultant_ne_zero (k : ℕ) :
    spectralResultant (ginibreSymbolicHermitian k) ≠ 0 := by
  let d (i : Fin k) : ℂ := (i.val:ℂ)
  let D : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal d
  have hD : D.IsHermitian := by
    apply Matrix.isHermitian_diagonal_iff.mpr
    intro i
    change star (i.val:ℂ)=(i.val:ℂ)
    simp
  have hSep : D.charpoly.Separable := by
    dsimp only [D]
    rw [Matrix.charpoly_diagonal,Polynomial.separable_prod_X_sub_C_iff]
    intro i j h
    apply Fin.ext
    change (i.val:ℂ)=(j.val:ℂ) at h
    exact_mod_cast h
  let x := ginibreHermitianCoordinateReadout k D
  have hx : ginibreHermitianCoordinateMap k x = D :=
    ginibreHermitianCoordinateMap_readout_of_isHermitian D hD
  intro h
  have he := congrArg (MvPolynomial.eval (fun p ↦ (x p:ℂ))) h
  rw [← spectralResultant_map,ginibreSymbolicHermitian_map_eval,hx,map_zero] at he
  exact (spectralResultant_ne_zero_iff D).mpr hSep he

theorem ae_ginibreHermitianCoordinateMap_charpoly_separable (k : ℕ) :
    ∀ᵐ x ∂(volume : Measure (Fin k × Fin k → ℝ)),
      (ginibreHermitianCoordinateMap k x).charpoly.Separable := by
  let m := (volume : Measure ℝ).map ((↑) : ℝ → ℂ)
  have hE : MeasurableEmbedding ((↑) : ℝ → ℂ) :=
    Complex.continuous_ofReal.measurableEmbedding Complex.ofReal_injective
  let : SigmaFinite m := hE.sigmaFinite_map
  let : NullSingletonClass m := by
    constructor
    intro z
    by_cases h : z ∈ Set.range ((↑) : ℝ → ℂ)
    · obtain ⟨r,rfl⟩ := h
      dsimp only [m]
      have hPre : ((↑) : ℝ → ℂ) ⁻¹' {(r:ℂ)} = {r} := by ext x; simp
      rw [hE.map_apply,hPre,measure_singleton]
    · dsimp only [m]
      rw [hE.map_apply,Set.preimage_singleton_eq_empty.mpr h,measure_empty]
  let p : MvPolynomial (Fin k × Fin k) ℂ := spectralResultant (ginibreSymbolicHermitian k)
  have hP := ae_eval_ne_zero_pi m p (ginibreSymbolicHermitian_resultant_ne_zero k)
  have hM : MeasurePreserving (fun x : Fin k × Fin k → ℝ ↦ fun i ↦ (x i:ℂ))
      volume (Measure.pi fun _ : Fin k × Fin k ↦ m) := by
    rw [volume_pi]
    exact measurePreserving_pi _ _ (fun _ ↦ ⟨hE.measurable,rfl⟩)
  filter_upwards [hM.quasiMeasurePreserving.ae hP] with x hx
  change MvPolynomial.eval (fun i ↦ (x i:ℂ)) (spectralResultant (ginibreSymbolicHermitian k)) ≠ 0 at hx
  rw [← spectralResultant_map,ginibreSymbolicHermitian_map_eval] at hx
  exact (spectralResultant_ne_zero_iff _).mp hx

end NHBandPoisson
