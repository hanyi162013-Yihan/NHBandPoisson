module

public import NHBandPoisson.CrossoverRankOneVelocityCofactor
public import NHBandPoisson.CrossoverRankOneSchurBlockMark

/-! Conditional on the rank-one line, sample a location by its
physical block masses independently of the omitted cofactor row. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped NNReal ENNReal BigOperators

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "U" => ComplexUnitary R
local notation "J" => Fin (l+1)
variable (d : (Fin 1 ⊕ Fin m) ≃ Site (1+k) (l+1))
variable (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
local notation "S" => schurFlagReindexedRingSupport d
local notation "Y" => SchurFlagSplitRows S q

def crossoverRankOneCenterLocationWeight (u : U) (j : J) : ℝ≥0∞ :=
  ENNReal.ofReal (crossoverRankOneSchurBlockMass d u j)

theorem measurable_crossoverRankOneCenterLocationWeight :
    Measurable (fun p : U×J ↦ crossoverRankOneCenterLocationWeight d p.1 p.2) := by
  apply measurable_from_prod_countable_left
  intro j
  exact ((measurable_pi_apply j).comp (measurable_crossoverRankOneSchurBlockMass d)).ennreal_ofReal

theorem sum_crossoverRankOneCenterLocationWeight (u : U) :
    ∑ j,crossoverRankOneCenterLocationWeight d u j=1 := by
  unfold crossoverRankOneCenterLocationWeight
  rw [← ENNReal.ofReal_sum_of_nonneg, sum_crossoverRankOneSchurBlockMass,ENNReal.ofReal_one]
  intro j _
  rw [crossoverRankOneSchurBlockMass_eq_blockMass]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

def crossoverRankOneCenterCofactorLocationLaw : Measure ((U×R)×J) :=
  ∑ j : J,((crossoverRankOneCenterCofactorLaw d q).withDensity
    (fun p ↦ crossoverRankOneCenterLocationWeight d p.1 j)).map (fun p ↦ (p,j))

set_option maxHeartbeats 1600000 in
theorem lintegral_crossoverRankOneCenterCofactorLocationLaw {f : (U×R)×J→ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ p,f p ∂crossoverRankOneCenterCofactorLocationLaw d q) =
      ∫⁻ p : U×R,∑ j,crossoverRankOneCenterLocationWeight d p.1 j*f (p,j)
        ∂crossoverRankOneCenterCofactorLaw d q := by
  let μ := crossoverRankOneCenterCofactorLaw d q
  let w (j : J) (p : U×R) := crossoverRankOneCenterLocationWeight d p.1 j
  let k (j : J) (p : U×R) := (p,j)
  have hw (j : J) : Measurable (w j) := ((measurable_pi_apply j).comp
    ((measurable_crossoverRankOneSchurBlockMass d).comp measurable_fst)).ennreal_ofReal
  have hk (j : J) : Measurable (k j) := measurable_id.prodMk measurable_const
  have h (j : J) :
      (∫⁻ p,f p ∂(μ.withDensity (w j)).map (k j))=∫⁻ p : U×R,w j p*f (p,j) ∂μ := by
    rw [lintegral_map hf (hk j),lintegral_withDensity_eq_lintegral_mul _
      (g:=fun p : U×R ↦ f (k j p)) (hw j) (hf.comp (hk j))]
    rfl
  change (∫⁻ p,f p ∂∑ j : J,(μ.withDensity (w j)).map (k j))=_
  rw [lintegral_finsetSum_measure]
  simp_rw [h]
  exact (lintegral_finsetSum _ (fun j _ ↦ (hw j).mul (hf.comp (hk j)))).symm

theorem isProbabilityMeasure_crossoverRankOneCenterCofactorLocationLaw
    (h0 : crossoverRankOnePinTestIntensity d q 0 0≠0)
    (hTop : crossoverRankOnePinTestIntensity d q 0 0≠⊤) :
    IsProbabilityMeasure (crossoverRankOneCenterCofactorLocationLaw d q) := by
  let : IsProbabilityMeasure (crossoverRankOneCenterCofactorLaw d q) :=
    isProbabilityMeasure_crossoverRankOneCenterCofactorLaw d q h0 hTop
  constructor
  have h := lintegral_crossoverRankOneCenterCofactorLocationLaw d q (measurable_const (a:=(1:ℝ≥0∞)))
  simpa only [lintegral_const,mul_one,one_mul,sum_crossoverRankOneCenterLocationWeight,measure_univ] using h

theorem isProbabilityMeasure_crossoverRankOneCenterCofactorLocationLaw_of_density_ne_zero
    (l k : ℕ) (h : crossoverRankOneSpectralDensity l k 0 ≠ 0) :
    let d := crossoverRankOneRingLayout l k
    let q := schurFlagRingPivots d (by omega : 1≤1+k)
    IsProbabilityMeasure (crossoverRankOneCenterCofactorLocationLaw d q) := by
  intro d q
  have h' : (crossoverRankOnePinTestIntensity d q 0 0).toReal ≠ 0 :=
    (toReal_crossoverRankOnePinTestIntensity_self l k 0).trans_ne h
  exact isProbabilityMeasure_crossoverRankOneCenterCofactorLocationLaw d q
    (ENNReal.toReal_ne_zero.mp h').1 (ENNReal.toReal_ne_zero.mp h').2

theorem lintegral_crossoverRankOneCenterVelocity_product_location_le
    (φ : J→ℝ≥0∞) (g b : J→ℂ) :
    let w (u : U) := ∑ j,crossoverRankOneCenterLocationWeight d u j*φ j
    let L (g : J→ℂ) := ∫⁻ p : (U×R)×J,φ p.2*ENNReal.ofReal (‖g (d p.1.2).1‖^2)
      ∂crossoverRankOneCenterCofactorLocationLaw d q
    (∫⁻ p : U×Y,w p.1*ENNReal.ofReal
      ‖crossoverRankOneCenterVelocity d q g p*crossoverRankOneCenterVelocity d q b p‖
      ∂crossoverRankOneComplementPalmMeasure d q 0)≤
      (L g)^(1/2:ℝ)*(L b)^(1/2:ℝ) := by
  intro w L
  have hw : Measurable w := Finset.measurable_fun_sum _ fun j _ ↦
    (((measurable_pi_apply j).comp (measurable_crossoverRankOneSchurBlockMass d)).ennreal_ofReal).mul_const (φ j)
  have hW (g : J→ℂ) :
      (∫⁻ p : U×R,w p.1*ENNReal.ofReal (‖g (d p.2).1‖^2)
        ∂crossoverRankOneCenterCofactorLaw d q)=L g := by
    have hF : Measurable (fun p : (U×R)×J ↦ φ p.2*ENNReal.ofReal (‖g (d p.1.2).1‖^2)) :=
      ((measurable_of_countable φ).comp measurable_snd).mul
        ((measurable_of_countable (fun i : R ↦ ENNReal.ofReal (‖g (d i).1‖^2))).comp measurable_fst.snd)
    change _=(∫⁻ p : (U×R)×J,φ p.2*ENNReal.ofReal (‖g (d p.1.2).1‖^2) ∂_)
    rw [lintegral_crossoverRankOneCenterCofactorLocationLaw d q hF]
    refine lintegral_congr fun p ↦ ?_
    change (∑ j,crossoverRankOneCenterLocationWeight d p.1 j*φ j)*
      ENNReal.ofReal (‖g (d p.2).1‖^2) = _
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
  rw [← hW g,← hW b]
  exact lintegral_crossoverRankOneCenterVelocity_product_le d q hw g b

end NHBandPoisson
