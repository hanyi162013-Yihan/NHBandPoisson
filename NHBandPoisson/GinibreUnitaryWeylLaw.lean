module

public import NHBandPoisson.GinibreScalarCayleyHaar
public import NHBandPoisson.GinibreWeylAlternantNorm

/-! The normalized circular Weyl density and the orbital map from
angles and a Haar eigenbasis to the matrix group. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "A" => AddCircle (2*Real.pi)
local notation "U" => ComplexUnitary F
local notation "M" => Matrix F F ℂ
local notation "H" => complexUnitaryHaar F
local notation "ν" => (AddCircle.haarAddCircle : Measure A)
local notation "ω" => Measure.pi (fun _ : F ↦ ν)

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def ginibreCircularWeylWeight (x : F → A) : ℝ :=
  ‖(Matrix.vandermonde (fun i ↦ (AddCircle.toCircle (x i):ℂ))).det‖^2

theorem continuous_ginibreCircularWeylWeight :
    Continuous (ginibreCircularWeylWeight (k:=k)) := by
  have h : Continuous (fun x : F → A ↦ Matrix.vandermonde
      (fun i ↦ (AddCircle.toCircle (x i):ℂ))) := by
    apply continuous_matrix
    intro i j
    simp only [Matrix.vandermonde_apply]
    exact (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp (continuous_apply i))).pow _
  exact h.matrix_det.norm.pow _

theorem lintegral_ginibreCircularWeylWeight :
    (∫⁻ x : F → A, ENNReal.ofReal (ginibreCircularWeylWeight x) ∂ω) = (k.factorial:ℝ≥0∞) := by
  have hi : Integrable (ginibreCircularWeylWeight (k:=k)) ω :=
    continuous_ginibreCircularWeylWeight.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
  unfold ginibreCircularWeylWeight
  rw [integral_ginibreCircularVandermonde_norm_sq,ENNReal.ofReal_natCast]

def ginibreCircularWeylLaw (k : ℕ) : Measure (Fin k → A) :=
  ((k.factorial:ℝ≥0∞)⁻¹) •
    ((Measure.pi (fun _ : Fin k ↦ ν)).withDensity (fun x ↦ ENNReal.ofReal (ginibreCircularWeylWeight x)))

instance isProbabilityMeasure_ginibreCircularWeylLaw (k : ℕ) : IsProbabilityMeasure (ginibreCircularWeylLaw k) := by
  constructor
  rw [ginibreCircularWeylLaw,Measure.smul_apply,smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,lintegral_ginibreCircularWeylWeight,
    ENNReal.inv_mul_cancel (by exact_mod_cast (Nat.factorial_pos k).ne') (ENNReal.natCast_ne_top _)]

def ginibreAngleDiagonalUnitary (x : F → A) : U :=
  ⟨Matrix.diagonal (fun i ↦ (AddCircle.toCircle (x i):ℂ)),Matrix.mem_unitaryGroup_iff'.mpr (by
    change (Matrix.diagonal (fun i ↦ (AddCircle.toCircle (x i):ℂ)))ᴴ*
      Matrix.diagonal (fun i ↦ (AddCircle.toCircle (x i):ℂ))=(1:M)
    rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
    congr 1
    funext i
    change star (AddCircle.toCircle (x i):ℂ)*(AddCircle.toCircle (x i):ℂ)=1
    rw [Complex.star_def,Complex.conj_mul',Circle.norm_coe]
    norm_num)⟩

theorem continuous_ginibreAngleDiagonalUnitary :
    Continuous (ginibreAngleDiagonalUnitary (k:=k)) := by
  apply Continuous.subtype_mk
  change Continuous (fun x : F → A ↦ Matrix.diagonal (fun i ↦ (AddCircle.toCircle (x i):ℂ)))
  apply continuous_matrix
  intro i j
  by_cases hij : i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    exact continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp (continuous_apply i))
  · simp only [Matrix.diagonal_apply_ne _ hij]
    exact continuous_const

def ginibreUnitaryAngleOrbit (x : F → A) (u : U) : U :=
  u*ginibreAngleDiagonalUnitary x*u⁻¹

theorem continuous_ginibreUnitaryAngleOrbit :
    Continuous (fun p : (F → A) × U ↦ ginibreUnitaryAngleOrbit p.1 p.2) :=
  (continuous_snd.mul (continuous_ginibreAngleDiagonalUnitary.comp continuous_fst)).mul
    (continuous_inv.comp continuous_snd)

def ginibreUnitaryWeylOrbitalLaw (k : ℕ) : Measure (ComplexUnitary (Fin k)) :=
  ((ginibreCircularWeylLaw k).prod (complexUnitaryHaar (Fin k))).map
    (fun p ↦ ginibreUnitaryAngleOrbit p.1 p.2)

instance isProbabilityMeasure_ginibreUnitaryWeylOrbitalLaw (k : ℕ) :
    IsProbabilityMeasure (ginibreUnitaryWeylOrbitalLaw k) :=
  (Measure.isProbabilityMeasure_map_iff continuous_ginibreUnitaryAngleOrbit.measurable.aemeasurable).mpr
    inferInstance

end NHBandPoisson
