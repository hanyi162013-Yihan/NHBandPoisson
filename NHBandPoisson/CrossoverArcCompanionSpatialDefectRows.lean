module

public import NHBandPoisson.CrossoverArcPhysicalRadialMean
public import NHBandPoisson.CrossoverRankOneDefectRadiusProduct

/-! Transfer of the defect-row interpolation bounds to spatial radial fields.
The cut and uncut matrices use the same regular-site radial entries.
Their difference is independent of all of those entries. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "I" => J ⊕ J

/-- Keep the field on regular sites and substitute the indicated defect entries. -/
def crossoverArcDefectRadialField (D : Finset J) (regular defect : J → ℂ) (i : J) : ℂ :=
  if i ∈ crossoverRankOneRadialDefectSites D then defect i else regular i

private theorem gradeZero_mean (y : J → ℝ) (i : J) :
    crossoverRankOneRadialMeanField 0 0 y i = 1 := by
  let : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hx : (∫ x : ℝ, x ∂expMeasure 1) = 1 := by
    simpa using integral_unitExp_pow 1
  have hxc : (∫ x : ℝ, (x : ℂ) ∂expMeasure 1) = 1 :=
    (integral_ofReal (f := fun x : ℝ ↦ x)).trans (by rw [hx]; norm_num)
  simp [crossoverRankOneRadialMeanField, crossoverRankOneRadialMoment, hxc]

theorem crossoverArcSpatialDefectDifference_eq
    (D : Finset J) (a : ℂ) (b y : J → ℝ) (m R : J → ℂ) :
    let b₀ := crossoverCutScalarIncrements D b
    let y₀ := crossoverCutScalarIncrements D y
    let B := crossoverRankOneRegularSiteEdge b y (crossoverArcDefectRadialField D m R) a
    let A := crossoverRankOneRegularSiteEdge b₀ y₀ (crossoverArcDefectRadialField D m 1) a
    B - A = crossoverRankOneRegularSiteEdge b y (crossoverRankOneMixedRadialField D 0 0 y R) a -
      crossoverRankOneRegularSiteEdge b₀ y₀ (crossoverRankOneRadialMeanField 0 0 y₀) a := by
  intro b₀ y₀ B A
  apply sub_eq_sub_iff_sub_eq_sub.mpr
  unfold B A
  rw [crossoverRankOneRegularSiteEdge_sub_radials, crossoverRankOneRegularSiteEdge_sub_radials]
  congr 1
  apply congrArg₂ Sum.elim _ rfl
  funext i
  by_cases h : i - 1 ∈ D ∨ i ∈ D <;>
    simp [crossoverArcDefectRadialField, crossoverRankOneRadialDefectSites,
      crossoverRankOneMixedRadialField, gradeZero_mean, h]

/-- The site-dependent radial field has the same row support and interpolation cost
as the scalar reference, uniformly in the regular field. -/
theorem crossoverArcSpatialDefect_rows_and_radius
    (D : Finset J) (a : ℂ) (b y : J → ℝ) (m R : J → ℂ)
    (ha : ‖a‖ ≤ 1) {ε K : ℝ} (hε : 0 ≤ ε) (hK : 0 < K)
    (hb : ∀ i ∉ D, |b i| ≤ ε) :
    let b₀ := crossoverCutScalarIncrements D b
    let y₀ := crossoverCutScalarIncrements D y
    let B := crossoverRankOneRegularSiteEdge b y (crossoverArcDefectRadialField D m R) a
    let A := crossoverRankOneRegularSiteEdge b₀ y₀ (crossoverArcDefectRadialField D m 1) a
    let e := crossoverRankOneSiteEdgeEquiv l
    let F := (crossoverAugmentedDefectRows 1 D).map e.symm.toEmbedding
    let E := B - A
    let C := 2*(1+4*K)*((1+240*Real.sqrt 6)*Real.exp (2*ε))
    (∀ i ∉ F, ∀ j, E i j = 0) ∧
      2^F.card*(∏ i∈F, (1+(crossoverDefectRowRadius K F E i)⁻¹)) ≤
        (C*((l+1:ℕ):ℝ))^(6*D.card)*Real.exp (4*(∑ i∈D, |b i|))*
          (∏ i∈crossoverRankOneRadialDefectSites D, (1+‖R i‖))^2 := by
  intro b₀ y₀ B A e F E C
  let M := crossoverRankOneMixedRadialField D 0 0 y R
  let M₀ := crossoverRankOneRadialMeanField 0 0 y₀
  have hE : E = (crossoverRankOneLocalGauged b y M a -
      crossoverRankOneLocalGauged b₀ y₀ M₀ a).submatrix e e :=
    crossoverArcSpatialDefectDifference_eq D a b y m R
  rw [hE]
  constructor
  · intro i hi j
    have hout : e i ∉ crossoverAugmentedDefectRows 1 D :=
      fun h ↦ hi (Finset.mem_map.mpr ⟨e i, h, e.symm_apply_apply i⟩)
    exact sub_eq_zero.mpr (crossoverRankOneMixedRadial_rows_eq_of_notMem_at_energy
      D 0 a 0 b y R (e i) hout (e j))
  · exact prod_crossoverRankOneDefectRowRadius_le D 0 a 0 b y R ha hε hK hb
      (fun i _ _ ↦ by rw [gradeZero_mean, norm_one]; norm_num)
      (fun i ↦ by rw [gradeZero_mean, norm_one]; norm_num)

end NHBandPoisson
