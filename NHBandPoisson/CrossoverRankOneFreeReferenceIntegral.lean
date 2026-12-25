module

public import NHBandPoisson.CrossoverPinnedPairReferenceDensity
public import NHBandPoisson.CrossoverRankOneRadialNormalization

/-! The free-coordinate expression for the paired Gaussian reference
and the exact winding contribution to the quadratic action. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "Ω" => (J → ℝ) × (J → ℝ)
local notation "V" => (Fin l → ℝ) × (Fin l → ℝ)

def crossoverRankOneFreeArray (u : Fin l → ℝ) : J → ℝ :=
  Fin.snoc u (-∑ i, u i)

theorem sum_crossoverRankOneFreeArray (u : Fin l → ℝ) :
    (∑ i, crossoverRankOneFreeArray u i)=0 := by
  rw [Fin.sum_univ_castSucc]
  simp [crossoverRankOneFreeArray]

theorem continuous_crossoverRankOneFreeArray :
    Continuous (crossoverRankOneFreeArray (l:=l)) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · simp only [crossoverRankOneFreeArray,Fin.snoc_last]
    change Continuous (-(fun u : Fin l → ℝ ↦ ∑ i, u i))
    exact (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i).neg
  · simp only [crossoverRankOneFreeArray,Fin.snoc_castSucc]
    exact continuous_apply i

theorem crossoverRankOneFreeArray_reference_eq (q W : ℝ) (x : J → ℝ) :
    crossoverRankOneFreeArray (fun i : Fin l ↦ crossoverRankOneScalarReference q W x i.castSucc) =
      crossoverRankOneScalarReference q W x :=
  fin_snoc_free_eq_of_zero_sum _ (sum_crossoverRankOneScalarReference q W x)

theorem integral_crossoverRankOneMixedFreeReference_eq_volume
    {q q' δ W : ℝ} (hq : 0≤q) (hq' : 0≤q') (hδ : 0<δ) (hδ₁ : δ≤1)
    (hBulk : q≤1-δ) (hBulk' : q'≤1-δ) (hW : 0<W)
    (hL : 2≤l+1) (g : V → ℂ) (hg : Measurable g) :
    let Z := ginibreScalarTangentPartition l q W
    let Z' := ginibreScalarTangentPartition l q' W
    let ν := crossoverGaussianBlockLaw (l+1)
    let μ := (volume : Measure (Fin l → ℝ)).prod volume
    let d (x : V) := Real.exp (-W*(quadraticRingEnergy q (crossoverRankOneFreeArray x.1)+
      quadraticRingEnergy q' (crossoverRankOneFreeArray x.2)))
    (∫ x : Ω, g (crossoverRankOneMixedFreeReferenceCoordinates q q' W x) ∂ν.prod ν) =
      ((Z.toReal⁻¹:ℂ)*(Z'.toReal⁻¹:ℂ))*(∫ x : V, (d x:ℂ)*g x ∂μ) := by
  intro Z Z' ν μ d
  obtain ⟨_,_,_,_,hLaw⟩ :=
    map_crossoverRankOneMixedFreeReferenceCoordinates_eq_density hq hq' hδ hδ₁ hBulk hBulk' hW hL
  let f := ginibreScalarTangentFreeWeight (n:=l) q W
  let f' := ginibreScalarTangentFreeWeight (n:=l) q' W
  let F (x : V) := f x.1*f' x.2
  have hF (x : V) : F x=ENNReal.ofReal (d x) := by
    unfold F f f' d ginibreScalarTangentFreeWeight crossoverRankOneFreeArray
    rw [mul_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hFm : Measurable F :=
    ((measurable_ginibreScalarTangentFreeWeight _ _).comp measurable_fst).mul
      ((measurable_ginibreScalarTangentFreeWeight _ _).comp measurable_snd)
  have hFinite : ∀ᵐ x ∂μ, F x<∞ := ae_of_all _ fun x ↦ by rw [hF]; exact ENNReal.ofReal_lt_top
  have hm := (continuous_crossoverRankOneMixedFreeReferenceCoordinates (l:=l) q q' W).measurable
  have hMap : (∫ x : Ω, g (crossoverRankOneMixedFreeReferenceCoordinates q q' W x) ∂ν.prod ν) =
      ∫ x, g x ∂(ν.prod ν).map (crossoverRankOneMixedFreeReferenceCoordinates q q' W) :=
    (integral_map hm.aemeasurable hg.aestronglyMeasurable).symm
  rw [hMap,hLaw,integral_smul_measure,integral_withDensity_eq_integral_toReal_smul hFm hFinite,
    ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_inv,Complex.real_smul,Complex.ofReal_mul,
    Complex.ofReal_inv,Complex.ofReal_inv]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by
    change (F x).toReal • g x=(d x:ℂ)*g x
    rw [hF,ENNReal.toReal_ofReal (Real.exp_nonneg _),Complex.real_smul]

theorem integral_crossoverRankOneFreeReference_eq_volume
    {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ₁ : δ≤1) (hBulk : q≤1-δ) (hW : 0<W)
    (hL : 2≤l+1) (g : V → ℂ) (hg : Measurable g) :
    let Z := ginibreScalarTangentPartition l q W
    let ν := crossoverGaussianBlockLaw (l+1)
    let μ := (volume : Measure (Fin l → ℝ)).prod volume
    let d (x : V) := Real.exp (-W*(quadraticRingEnergy q (crossoverRankOneFreeArray x.1)+
      quadraticRingEnergy q (crossoverRankOneFreeArray x.2)))
    (∫ x : Ω, g (crossoverRankOneFreeReferenceCoordinates q W x) ∂ν.prod ν) =
      (Z.toReal⁻¹:ℂ)^2*(∫ x : V, (d x:ℂ)*g x ∂μ) := by
  intro Z ν μ d
  change (∫ x : Ω, g (crossoverRankOneMixedFreeReferenceCoordinates q q W x) ∂ν.prod ν)=_
  rw [pow_two]
  exact integral_crossoverRankOneMixedFreeReference_eq_volume hq hq hδ hδ₁ hBulk hBulk hW hL g hg

theorem crossoverRankOneWindingWeight_mul_mixedQuadraticFree_eq
    (q q' W : ℝ) (m : ℤ) (b v : J → ℝ) (hv : (∑ i, v i)=0) :
    let d := crossoverRankOneWindingMean (l+1) m
    let y (i : J) := v i+d
    crossoverRankOneReferenceWindingWeight q' W (l+1) m*
      Real.exp (-W*(quadraticRingEnergy q b+quadraticRingEnergy q' v)) =
      Real.exp (-W*(quadraticRingEnergy q b+quadraticRingEnergy q' y)) := by
  intro d y
  have hy := crossoverScalarActionQuadratic_winding q' (Nat.succ_pos l) v hv m W
  change W*(∑ i, crossoverScalarActionQuadratic q' (y ((finRotate (l+1)).symm i)) (y i)) =
    W*quadraticRingEnergy q' v+((1-q')*W/(3*((l+1:ℕ):ℝ)))*(2*Real.pi*(m:ℝ))^2 at hy
  rw [sum_crossoverScalarActionQuadratic] at hy
  have hd : ((1-q')*W/(3*((l+1:ℕ):ℝ)))*(2*Real.pi*(m:ℝ))^2=
      ((1-q')/3)*W*((l+1:ℕ):ℝ)*d^2 := by
    rw [← crossoverRankOneWindingMean_mul_length (l:=l) m]
    field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero l)]
    ring
  rw [hd] at hy
  unfold crossoverRankOneReferenceWindingWeight
  rw [← Real.exp_add]
  congr 1
  nlinarith only [hy]

theorem crossoverRankOneWindingWeight_mul_quadraticFree_eq
    (q W : ℝ) (m : ℤ) (b v : J → ℝ) (hv : (∑ i, v i)=0) :
    let d := crossoverRankOneWindingMean (l+1) m
    let y (i : J) := v i+d
    crossoverRankOneReferenceWindingWeight q W (l+1) m*
      Real.exp (-W*(quadraticRingEnergy q b+quadraticRingEnergy q v)) =
      Real.exp (-W*(quadraticRingEnergy q b+quadraticRingEnergy q y)) :=
  crossoverRankOneWindingWeight_mul_mixedQuadraticFree_eq q q W m b v hv

end NHBandPoisson
