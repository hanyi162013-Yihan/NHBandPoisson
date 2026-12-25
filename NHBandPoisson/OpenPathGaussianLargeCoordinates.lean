module

public import NHBandPoisson.OpenPathCompensatedGaussianLimit
public import NHBandPoisson.OpenPathCompensatedOuterBound
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Contracting the coordinates outside a fixed interval decreases the
open Gaussian energy by a constant times the squared size of those coordinates. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators Matrix ENNReal

namespace NHBandPoisson

def openPathContractCoordinates {I : Type*} [DecidableEq I] (s : Finset I) (x : I → ℝ) : I → ℝ :=
  fun i ↦ if i ∈ s then x i / 2 else x i

def openPathLargeCoordinateSet {I : Type*} [Fintype I] [DecidableEq I]
    (s : Finset I) (T : ℝ) : Set (I → ℝ) :=
  {x | ∀ i, i ∈ s ↔ T < |x i|}

theorem measurableSet_openPathLargeCoordinateSet {I : Type*} [Fintype I] [DecidableEq I]
    (s : Finset I) (T : ℝ) : MeasurableSet (openPathLargeCoordinateSet s T) := by
  have he : openPathLargeCoordinateSet s T =
      ⋂ i : I, if i ∈ s then {x : I → ℝ | T < |x i|} else {x : I → ℝ | |x i| ≤ T} := by
    ext x
    change (∀ i, i ∈ s ↔ T < |x i|) ↔ _
    rw [mem_iInter]
    apply forall_congr'
    intro i
    by_cases hi : i ∈ s <;> simp [hi, not_lt]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  split_ifs
  · exact measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply i))
  · exact measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply i)) measurable_const

private theorem sq_sub_contracted_pair_le {a b T : ℝ} {p q : Prop} [Decidable p] [Decidable q]
    (ha : p ↔ T < |a|) (hb : q ↔ T < |b|) :
    (a - b) ^ 2 - ((if p then a / 2 else a) - (if q then b / 2 else b)) ^ 2 ≤
      (7 / 4) * ((if p then a ^ 2 else 0) + (if q then b ^ 2 else 0)) := by
  by_cases hp : p <;> by_cases hq : q <;> simp only [hp, hq, ite_true, ite_false]
  · nlinarith only [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]
  · have h := mul_le_mul_of_nonneg_left ((not_lt.mp (mt hb.mpr hq)).trans (ha.mp hp).le) (abs_nonneg a)
    rw [← abs_mul, ← abs_mul, abs_of_nonneg (mul_self_nonneg a)] at h
    nlinarith only [neg_abs_le (a * b), h]
  · have h := mul_le_mul_of_nonneg_right ((not_lt.mp (mt ha.mpr hp)).trans (hb.mp hq).le) (abs_nonneg b)
    rw [← abs_mul, ← abs_mul, abs_of_nonneg (mul_self_nonneg b)] at h
    nlinarith only [neg_abs_le (a * b), h]
  · ring_nf
    exact le_rfl

theorem openPathFlatPrecision_twoFifths_contract_le {n : ℕ} (s : Finset (Fin (n + 1)))
    {T : ℝ} {x : Fin (n + 1) → ℝ} (hx : x ∈ openPathLargeCoordinateSet s T) :
    let H := openPathFlatPrecision (2 / 5) n
    let y := openPathContractCoordinates s x
    y ⬝ᵥ (H *ᵥ y) + (2 / 9) * (∑ i ∈ s, x i ^ 2) ≤ x ⬝ᵥ (H *ᵥ x) := by
  intro H y
  let a (i : Fin (n + 1)) : ℝ := if i ∈ s then x i ^ 2 else 0
  have ha (i : Fin (n + 1)) : 0 ≤ a i := by unfold a; split_ifs <;> positivity
  have hA (i : Fin (n + 1)) : x i ^ 2 - y i ^ 2 = (3 / 4) * a i := by
    by_cases hi : i ∈ s <;> simp only [a, y, openPathContractCoordinates, hi, ite_true, ite_false] <;> ring
  have hAS : ∑ i, a i = ∑ i ∈ s, x i ^ 2 := by
    rw [Finset.sum_congr rfl (fun i _ ↦ show a i = _ from rfl), ← Finset.sum_filter]
    simp
  have hSite : (∑ i, x i ^ 2) - (∑ i, y i ^ 2) = (3 / 4) * (∑ i, a i) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hA i
  have hPair (i : Fin n) :
      (x i.succ - x i.castSucc) ^ 2 - (y i.succ - y i.castSucc) ^ 2 ≤
        (7 / 4) * (a i.succ + a i.castSucc) :=
    sq_sub_contracted_pair_le (hx i.succ) (hx i.castSucc)
  have hEdge : (∑ i : Fin n, (x i.succ - x i.castSucc) ^ 2) -
      (∑ i : Fin n, (y i.succ - y i.castSucc) ^ 2) ≤ (7 / 2) * (∑ i, a i) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun i _ ↦ hPair i).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have h₁ := Fin.sum_univ_succ a
    have h₂ := Fin.sum_univ_castSucc a
    linarith only [h₁, h₂, ha 0, ha (Fin.last n)]
  have hEnd₁ : 0 ≤ x 0 ^ 2 - y 0 ^ 2 := by rw [hA]; positivity
  have hEnd₂ : 0 ≤ x (Fin.last n) ^ 2 - y (Fin.last n) ^ 2 := by rw [hA]; positivity
  change y ⬝ᵥ (openPathFlatPrecision (2 / 5) n *ᵥ y) + _ ≤
    x ⬝ᵥ (openPathFlatPrecision (2 / 5) n *ᵥ x)
  simp only [openPathFlatPrecision_dotProduct, quadraticOpenBulkPrecision_dotProduct,
    openIncrementDifferenceMatrix_mulVec]
  norm_num
  rw [← hAS]
  linarith only [hSite, hEdge, hEnd₁, hEnd₂]

theorem map_openPathContractCoordinates_volume {I : Type*} [Fintype I] [DecidableEq I]
    (s : Finset I) : Measure.map (openPathContractCoordinates s) volume =
      ENNReal.ofReal ((2 : ℝ) ^ s.card) • volume := by
  let d (i : I) : ℝ := if i ∈ s then 1 / 2 else 1
  let A := Matrix.diagonal d
  let F := A.mulVecLin
  have hF : (F : (I → ℝ) → I → ℝ) = openPathContractCoordinates s := by
    funext x i
    change (Matrix.diagonal d *ᵥ x) i = _
    rw [Matrix.mulVec_diagonal]
    by_cases hi : i ∈ s <;> simp only [d, hi, ite_true, ite_false, openPathContractCoordinates] <;> ring
  have hDet : LinearMap.det F = (1 / 2 : ℝ) ^ s.card := by
    change LinearMap.det (Matrix.toLin' A) = _
    rw [LinearMap.det_toLin', show A = Matrix.diagonal d from rfl, Matrix.det_diagonal]
    simp only [d, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [← hF, Real.map_linearMap_volume_pi_eq_smul_volume_pi (by rw [hDet]; positivity), hDet,
    ← inv_pow, abs_of_nonneg (by positivity : 0 ≤ ((1 / 2 : ℝ)⁻¹) ^ s.card)]
  norm_num

theorem measurable_openPathContractCoordinates {I : Type*} [Fintype I] [DecidableEq I]
    (s : Finset I) : Measurable (openPathContractCoordinates s) := by
  apply Measurable.of_eval
  intro i
  change Measurable (fun x : I → ℝ ↦ if i ∈ s then x i / 2 else x i)
  by_cases hi : i ∈ s <;> simp only [hi, ite_true, ite_false] <;> fun_prop

theorem integrable_openPathFlatGaussianWeight_contract {n : ℕ} (s : Finset (Fin (n + 1))) :
    Integrable (fun x ↦ openPathFlatGaussianWeight (2 / 5) (openPathContractCoordinates s x)) := by
  have hI : Integrable (openPathFlatGaussianWeight (n := n) (2 / 5))
      (Measure.map (openPathContractCoordinates s) volume) := by
    rw [map_openPathContractCoordinates_volume]
    exact (integrable_openPathFlatGaussianWeight (by norm_num) (by norm_num) n).smul_measure
      ENNReal.ofReal_ne_top
  exact hI.comp_measurable (measurable_openPathContractCoordinates s)

theorem integral_openPathFlatGaussianWeight_contract {n : ℕ} (s : Finset (Fin (n + 1))) :
    (∫ x, openPathFlatGaussianWeight (2 / 5) (openPathContractCoordinates s x)) =
      (2 : ℝ) ^ s.card * ∫ x : Fin (n + 1) → ℝ, openPathFlatGaussianWeight (2 / 5) x := by
  rw [← integral_map (measurable_openPathContractCoordinates s).aemeasurable
    (measurable_openPathFlatGaussianWeight _ _).aestronglyMeasurable,
    map_openPathContractCoordinates_volume, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

theorem openPathFlatGaussianWeight_mul_exp_large_coordinates_le {n : ℕ} {T b : ℝ} (hT : 0 ≤ T)
    (hb : b ≤ 1 / 9) (s : Finset (Fin (n + 1))) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ openPathLargeCoordinateSet s T) :
    openPathFlatGaussianWeight (2 / 5) x * Real.exp (b * ∑ i ∈ s, x i ^ 2) ≤
      Real.exp (-(1 / 9 - b) * T ^ 2 * (s.card : ℝ)) *
        openPathFlatGaussianWeight (2 / 5) (openPathContractCoordinates s x) := by
  let y := openPathContractCoordinates s x
  let H := openPathFlatPrecision (2 / 5) n
  have hQ : y ⬝ᵥ (H *ᵥ y) + (2 / 9) * (∑ i ∈ s, x i ^ 2) ≤ x ⬝ᵥ (H *ᵥ x) :=
    openPathFlatPrecision_twoFifths_contract_le s hx
  have hS : T ^ 2 * (s.card : ℝ) ≤ ∑ i ∈ s, x i ^ 2 := by
    calc
      _ = ∑ _i ∈ s, T ^ 2 := by simp [nsmul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i hi ↦ by
        rw [← sq_abs (x i)]
        exact pow_le_pow_left₀ hT ((hx i).mp hi).le _
  have h := mul_le_mul_of_nonneg_left hS (sub_nonneg.mpr hb)
  unfold openPathFlatGaussianWeight
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change -(x ⬝ᵥ (H *ᵥ x)) / 2 + b * (∑ i ∈ s, x i ^ 2) ≤
    -(1 / 9 - b) * T ^ 2 * (s.card : ℝ) + -(y ⬝ᵥ (H *ᵥ y)) / 2
  linarith only [h, hQ]

def openPathLargeCoordinateSquareSum {I : Type*} [Fintype I] (T : ℝ) (x : I → ℝ) : ℝ :=
  ∑ i, if T < |x i| then x i ^ 2 else 0

theorem measurable_openPathLargeCoordinateSquareSum {I : Type*} [Fintype I] (T : ℝ) :
    Measurable (openPathLargeCoordinateSquareSum (I := I) T) := by
  apply Finset.measurable_sum
  intro i _
  exact Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply i)))
    (by fun_prop) measurable_const

theorem openPathLargeCoordinateSquareSum_eq {I : Type*} [Fintype I] [DecidableEq I]
    {s : Finset I} {T : ℝ} {x : I → ℝ} (hx : x ∈ openPathLargeCoordinateSet s T) :
    openPathLargeCoordinateSquareSum T x = ∑ i ∈ s, x i ^ 2 := by
  unfold openPathLargeCoordinateSquareSum
  have hs (i : I) : (T < |x i|) ↔ i ∈ s := (hx i).symm
  simp_rw [hs]
  rw [← Finset.sum_filter]
  simp

theorem openPathLargeCoordinateSet_pairwiseDisjoint {I : Type*} [Fintype I] [DecidableEq I] (T : ℝ) :
    Pairwise (fun s r : Finset I ↦ Disjoint (openPathLargeCoordinateSet s T) (openPathLargeCoordinateSet r T)) := by
  intro s r hsr
  rw [Set.disjoint_left]
  intro x hs hr
  exact hsr (Finset.ext fun i ↦ (hs i).trans (hr i).symm)

theorem openPathIncrementCube_compl_eq_biUnion_largeCoordinateSet (n : ℕ) (T : ℝ) :
    (openPathIncrementCube n T)ᶜ =
      ⋃ s ∈ ((Finset.univ : Finset (Fin n.succ)).powerset.erase ∅), openPathLargeCoordinateSet s T := by
  ext x
  simp only [mem_compl_iff, mem_openPathIncrementCube, not_forall, not_le, mem_iUnion,
    Finset.mem_erase, Finset.mem_powerset, Finset.subset_univ, and_true]
  constructor
  · rintro ⟨i, hi⟩
    let s : Finset (Fin n.succ) := Finset.univ.filter (fun i ↦ T < |x i|)
    have hs (j : Fin n.succ) : j ∈ s ↔ T < |x j| := by simp [s]
    exact ⟨s, Finset.ne_empty_of_mem ((hs i).mpr hi), hs⟩
  · rintro ⟨s, hs, hx⟩
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    exact ⟨i, (hx i).mp hi⟩

theorem sum_nonempty_powerset_pow_card {I : Type*} [DecidableEq I] (s : Finset I) (u : ℝ) :
    (∑ r ∈ s.powerset.erase ∅, u ^ r.card) = (1 + u) ^ s.card - 1 := by
  have h := Finset.sum_erase_add (s := s.powerset) (f := fun r : Finset I ↦ u ^ r.card)
    (Finset.empty_mem_powerset s)
  rw [Finset.card_empty, pow_zero, Finset.sum_powerset_apply_card (fun m ↦ u ^ m)] at h
  rw [add_comm, add_pow]
  simp only [one_pow, mul_one, nsmul_eq_mul] at h ⊢
  simp_rw [mul_comm ((s.card.choose _) : ℝ)] at h
  linarith only [h]

theorem integral_openPathFlatGaussianWeight_exp_largeCoordinateSquareSum_compl_le {n : ℕ}
    {T b : ℝ} (hT : 0 ≤ T) (hb : b ≤ 1 / 9) :
    let g := openPathFlatGaussianWeight (n := n) (2 / 5)
    let f (x : Fin (n + 1) → ℝ) := g x * Real.exp (b * openPathLargeCoordinateSquareSum T x)
    IntegrableOn f (openPathIncrementCube n T)ᶜ ∧
      (∫ x in (openPathIncrementCube n T)ᶜ, f x) ≤
        ((1 + 2 * Real.exp (-(1 / 9 - b) * T ^ 2)) ^ (n + 1) - 1) * ∫ x, g x := by
  intro g f
  let A := (Finset.univ : Finset (Fin n.succ)).powerset.erase ∅
  let U (s : Finset (Fin n.succ)) := openPathLargeCoordinateSet s T
  let C := -(1 / 9 - b) * T ^ 2
  let Z := ∫ x, g x
  have hf (x : Fin (n + 1) → ℝ) : 0 ≤ f x := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hM : Measurable f := (measurable_openPathFlatGaussianWeight _ _).mul
    ((measurable_openPathLargeCoordinateSquareSum T).const_mul b).exp
  have hU (s : Finset (Fin n.succ)) : MeasurableSet (U s) := measurableSet_openPathLargeCoordinateSet s T
  have hParts (s : Finset (Fin n.succ)) :
      IntegrableOn f (U s) ∧ (∫ x in U s, f x) ≤ (2 * Real.exp C) ^ s.card * Z := by
    let H (x : Fin (n + 1) → ℝ) := Real.exp (C * (s.card : ℝ)) * g (openPathContractCoordinates s x)
    have hHI : Integrable H := (integrable_openPathFlatGaussianWeight_contract s).const_mul _
    have hH₀ (x : Fin (n + 1) → ℝ) : 0 ≤ H x := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    have hPoint (x : Fin (n + 1) → ℝ) (hx : x ∈ U s) : f x ≤ H x := by
      change g x * Real.exp (b * openPathLargeCoordinateSquareSum T x) ≤ H x
      rw [openPathLargeCoordinateSquareSum_eq hx]
      exact openPathFlatGaussianWeight_mul_exp_large_coordinates_le hT hb s hx
    have hI : IntegrableOn f (U s) := hHI.integrableOn.mono' hM.aestronglyMeasurable
      ((ae_restrict_iff' (hU s)).mpr (ae_of_all _ fun x hx ↦ by
        rw [Real.norm_of_nonneg (hf x)]
        exact hPoint x hx))
    refine ⟨hI, (setIntegral_mono_on hI hHI.integrableOn (hU s) hPoint).trans ?_⟩
    calc
      _ ≤ ∫ x, H x := setIntegral_le_integral hHI (ae_of_all _ hH₀)
      _ = _ := by
        unfold H
        rw [integral_const_mul, integral_openPathFlatGaussianWeight_contract, mul_pow, ← Real.exp_nat_mul]
        unfold Z
        rw [mul_comm (s.card : ℝ) C]
        ring
  have hUnion : (openPathIncrementCube n T)ᶜ = ⋃ s ∈ A, U s :=
    openPathIncrementCube_compl_eq_biUnion_largeCoordinateSet n T
  rw [hUnion]
  refine ⟨integrableOn_finset_iUnion.mpr fun s _ ↦ (hParts s).1, ?_⟩
  rw [integral_biUnion_finset A (fun s _ ↦ hU s)
    (fun s _ r _ hsr ↦ openPathLargeCoordinateSet_pairwiseDisjoint T hsr) (fun s _ ↦ (hParts s).1)]
  calc
    _ ≤ ∑ s ∈ A, (2 * Real.exp C) ^ s.card * Z := Finset.sum_le_sum fun s _ ↦ (hParts s).2
    _ = _ := by
      rw [← Finset.sum_mul, sum_nonempty_powerset_pow_card, Finset.card_univ, Fintype.card_fin]

end NHBandPoisson
