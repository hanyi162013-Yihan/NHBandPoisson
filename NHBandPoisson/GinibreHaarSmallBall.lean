module

public import NHBandPoisson.GinibreCayleyMetricBounds
public import NHBandPoisson.UnitaryHaarSymmetries
public import Mathlib.Algebra.Order.Floor.Semiring

/-! Packing with Cayley coordinates gives the dimension-sharp Haar ball bound. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "X" => F × F → ℝ

def ginibreUnitaryEntryBall (s : ℝ) : Set U :=
  {V | ‖V.val-(1:M)‖ ≤ s}

theorem measurableSet_ginibreUnitaryEntryBall (s : ℝ) :
    MeasurableSet (ginibreUnitaryEntryBall (k:=k) s) := by
  have h : Continuous (fun V : U ↦ ‖V.val-(1:M)‖) :=
    (continuous_subtype_val.sub continuous_const).norm
  exact h.measurable measurableSet_Iic

private theorem norm_complexUnitary_entrywise_le_one (V : U) : ‖V.val‖ ≤ 1 :=
  (Matrix.norm_le_iff zero_le_one).mpr (norm_complexUnitary_entry_le_one V)

private theorem norm_sub_le_of_leftTranslate_entryBall (V W : U) {s : ℝ}
    (h : V⁻¹*W ∈ ginibreUnitaryEntryBall s) :
    ‖W.val-V.val‖ ≤ (k:ℝ)*s := by
  have he : V.val*((V⁻¹*W).val-1) = W.val-V.val := by
    change V.val*(V.valᴴ*W.val-(1:M)) = _
    rw [Matrix.mul_sub,← Matrix.mul_assoc,complexUnitary_mul_conjTranspose V,Matrix.one_mul,Matrix.mul_one]
  rw [← he]
  calc
    _ ≤ (k:ℝ)*‖V.val‖*‖(V⁻¹*W).val-(1:M)‖ := norm_mul_matrix_entrywise_le _ _
    _ ≤ (k:ℝ)*1*s := by
      gcongr
      · exact norm_complexUnitary_entrywise_le_one V
      · exact h
    _ = _ := by rw [mul_one]

private def ginibreHermitianGrid (m : ℕ) (x : F × F → Fin (m+1)) : X :=
  fun a ↦ ((x a).val:ℝ)/(m:ℝ)

private theorem abs_ginibreHermitianGrid_le (m : ℕ) (x : F × F → Fin (m+1)) :
    ∀ a, |ginibreHermitianGrid m x a| ≤ 1 := by
  intro a
  by_cases hm : m=0
  · simp [ginibreHermitianGrid,hm]
  · have hm' : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hx : ((x a).val:ℝ) ≤ (m:ℝ) := by exact_mod_cast Nat.le_of_lt_succ (x a).isLt
    unfold ginibreHermitianGrid
    rw [abs_of_nonneg (by positivity),div_le_one hm']
    exact hx

private theorem one_div_le_norm_ginibreHermitianGrid_sub (m : ℕ) (hm : 0 < m)
    {x y : F × F → Fin (m+1)} (hxy : x≠y) :
    1/(m:ℝ) ≤ ‖ginibreHermitianGrid m x-ginibreHermitianGrid m y‖ := by
  obtain ⟨a,ha⟩ : ∃ a, x a≠y a := by
    by_contra h
    push Not at h
    exact hxy (funext h)
  have hVal : (x a).val ≠ (y a).val := fun he ↦ ha (Fin.ext he)
  have hSep : 1 ≤ |((x a).val:ℝ)-((y a).val:ℝ)| := by
    rcases Nat.lt_or_gt_of_ne hVal with h | h
    · have h' : ((x a).val:ℝ)+1 ≤ ((y a).val:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h' : ((y a).val:ℝ)+1 ≤ ((x a).val:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  calc
    _ ≤ |((x a).val:ℝ)-((y a).val:ℝ)|/(m:ℝ) := div_le_div_of_nonneg_right hSep hm'.le
    _ = ‖(ginibreHermitianGrid m x-ginibreHermitianGrid m y) a‖ := by
      rw [Pi.sub_apply,Real.norm_eq_abs,ginibreHermitianGrid,ginibreHermitianGrid,← sub_div,
        abs_div,abs_of_pos hm']
    _ ≤ _ := norm_le_pi_norm _ _

set_option maxHeartbeats 3000000 in
/-- A Haar entry-norm ball has measure bounded by a constant times its radius to the power k². -/
theorem measureReal_ginibreUnitaryEntryBall_le (hk : 0 < k) {s : ℝ} (hs : 0 < s) :
    (complexUnitaryHaar F).real (ginibreUnitaryEntryBall s) ≤ (20*(k:ℝ)^3*s)^(k*k) := by
  let μ := complexUnitaryHaar F
  let t := 20*(k:ℝ)^3*s
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have ht : 0 < t := by unfold t; positivity
  by_cases hts : 1 ≤ t
  · exact (measureReal_le_one (μ := μ)).trans (one_le_pow₀ hts)
  let m := ⌊t⁻¹⌋₊
  have hm : 0 < m := by
    exact Nat.le_floor (a:=t⁻¹) (n:=1) (by
      simpa only [Nat.cast_one] using (one_le_inv₀ ht).mpr (le_of_not_ge hts))
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hScale : t*(m:ℝ) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (Nat.floor_le (a:=t⁻¹) (by positivity)) ht.le
    rwa [mul_inv_cancel₀ ht.ne'] at h
  let I := F × F → Fin (m+1)
  let H (x : I) := ginibreHermitianRealCoordinates (ginibreHermitianGrid m x)
  let C (x : I) := ginibreCayley (H x) (isHermitian_ginibreHermitianRealCoordinates _)
  let A (x : I) := (fun V : U ↦ (C x)⁻¹*V) ⁻¹' ginibreUnitaryEntryBall s
  have hCard : Fintype.card I = (m+1)^(k*k) := by
    simp [I]
  have hA (x : I) : MeasurableSet (A x) :=
    (measurable_const.mul measurable_id) (measurableSet_ginibreUnitaryEntryBall s)
  have hMeasure (x : I) : μ.real (A x) = μ.real (ginibreUnitaryEntryBall s) := by
    exact congrArg ENNReal.toReal
      ((measurePreserving_mul_left μ (C x)⁻¹).measure_preimage
        (measurableSet_ginibreUnitaryEntryBall s).nullMeasurableSet)
  have hDisjoint : Set.PairwiseDisjoint (↑(Finset.univ : Finset I)) A := by
    intro x _ y _ hxy
    change Disjoint (A x) (A y)
    rw [Set.disjoint_left]
    intro V hx hy
    have hx' := norm_sub_le_of_leftTranslate_entryBall (C x) V hx
    have hy' := norm_sub_le_of_leftTranslate_entryBall (C y) V hy
    have hCenter : ‖(C x).val-(C y).val‖ ≤ 2*(k:ℝ)*s := by
      rw [← sub_add_sub_cancel (C x).val V.val (C y).val]
      refine (norm_add_le _ _).trans ?_
      rw [norm_sub_rev (C x).val V.val]
      linarith
    have hBound (x : I) : ‖H x‖ ≤ 2 :=
      norm_ginibreHermitianRealCoordinates_le (abs_ginibreHermitianGrid_le m x)
    have hSep : 1/(m:ℝ) ≤ (5*(k:ℝ)^2)*(2*(k:ℝ)*s) := by
      calc
        _ ≤ ‖ginibreHermitianGrid m x-ginibreHermitianGrid m y‖ :=
          one_div_le_norm_ginibreHermitianGrid_sub m hm hxy
        _ ≤ ‖H x-H y‖ := norm_sub_le_ginibreHermitianRealCoordinates_sub _ _
        _ ≤ (5*(k:ℝ)^2)*‖(C x).val-(C y).val‖ :=
          norm_sub_le_ginibreCayley_sub _ _ _ _ (hBound x) (hBound y)
        _ ≤ _ := mul_le_mul_of_nonneg_left hCenter (by positivity)
    have hOne := (div_le_iff₀ hm').mp hSep
    have he : 5*(k:ℝ)^2*(2*(k:ℝ)*s)*(m:ℝ) = t*(m:ℝ)/2 := by unfold t; ring
    rw [he] at hOne
    linarith only [hOne,hScale]
  have hMass := measureReal_le_one (μ := μ) (s := ⋃ x ∈ (Finset.univ : Finset I), A x)
  rw [measureReal_biUnion_finset hDisjoint (fun x _ ↦ hA x)] at hMass
  simp only [hMeasure,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hCard,Nat.cast_pow,
    Nat.cast_add,Nat.cast_one] at hMass
  have hFloor : t⁻¹ ≤ (m:ℝ)+1 := (Nat.lt_floor_add_one t⁻¹).le
  have hPower := pow_le_pow_left₀ (inv_nonneg.mpr ht.le) hFloor (k*k)
  have hMass₀ : 0 ≤ μ.real (ginibreUnitaryEntryBall s) := measureReal_nonneg
  have hh := (mul_le_mul_of_nonneg_right hPower hMass₀).trans hMass
  rw [inv_pow] at hh
  have hPos : 0 < t^(k*k) := pow_pos ht _
  change μ.real (ginibreUnitaryEntryBall s) ≤ t^(k*k)
  apply le_of_mul_le_mul_left _ (inv_pos.mpr hPos)
  rwa [inv_mul_cancel₀ hPos.ne']

end NHBandPoisson
