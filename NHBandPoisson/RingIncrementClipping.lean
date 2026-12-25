module

public import NHBandPoisson.QuadraticRingGaussianInnovation
public import NHBandPoisson.GibbsConcentration

/-! Coordinatewise clipping followed by mean removal keeps the
increment constraint and agrees with the identity on the cube. -/

@[expose] public noncomputable section

open MeasureTheory WithLp
open scoped BigOperators

namespace NHBandPoisson

def symmetricClip (r x : ℝ) : ℝ := min r (max (-r) x)

theorem abs_symmetricClip_le {r : ℝ} (hr : 0 ≤ r) (x : ℝ) : |symmetricClip r x| ≤ r :=
  abs_le.mpr ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩

theorem symmetricClip_eq_self {r x : ℝ} (hx : |x| ≤ r) : symmetricClip r x = x := by
  rw [symmetricClip,max_eq_right (abs_le.mp hx).1,min_eq_right (abs_le.mp hx).2]

theorem abs_symmetricClip_sub_le (r x y : ℝ) : |symmetricClip r x-symmetricClip r y| ≤ |x-y| := by
  unfold symmetricClip
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)]
  have h := abs_max_sub_max_le_max (-r) x (-r) y
  simpa only [sub_self,abs_zero,max_eq_right (abs_nonneg (x-y))] using h

def ringIncrementClip {ℓ : ℕ} (r : ℝ) (y : RingIncrements ℓ) : RingIncrements ℓ :=
  let v : EuclideanSpace ℝ (Fin ℓ) := WithLp.toLp 2 (fun i ↦ symmetricClip r (y.val i))
  ⟨quadraticRingCenteredIncrement v,sum_quadraticRingCenteredIncrement v⟩

theorem continuous_ringIncrementClip {ℓ : ℕ} (r : ℝ) :
    Continuous (ringIncrementClip (ℓ:=ℓ) r) := by
  have h (i : Fin ℓ) : Continuous (fun y : RingIncrements ℓ ↦ symmetricClip r (y.val i)) := by
    unfold symmetricClip
    exact continuous_const.min (continuous_const.max ((continuous_apply i).comp continuous_subtype_val))
  have hY :
      Continuous (fun y : RingIncrements ℓ ↦ fun i : Fin ℓ ↦ symmetricClip r (y.val i)-
        (∑ j, symmetricClip r (y.val j))/(ℓ:ℝ)) :=
    continuous_pi fun i ↦ (h i).sub ((continuous_finsetSum _ fun j _ ↦ h j).div_const _)
  exact hY.subtype_mk _

theorem ringIncrementClip_eq_self {ℓ : ℕ} {r : ℝ} {y : RingIncrements ℓ}
    (hy : y ∈ incrementCube ℓ r) : ringIncrementClip r y = y := by
  apply Subtype.ext
  funext i
  change symmetricClip r (y.val i)-(∑ j, symmetricClip r (y.val j))/(ℓ:ℝ) = y.val i
  simp_rw [symmetricClip_eq_self (hy _)]
  rw [y.property,zero_div,sub_zero]

theorem ringIncrementClip_mem_cube {ℓ : ℕ} (hℓ : 0 < ℓ) {r : ℝ} (hr : 0 ≤ r)
    (y : RingIncrements ℓ) : ringIncrementClip r y ∈ incrementCube ℓ (2*r) := by
  intro i
  let v (j : Fin ℓ) := symmetricClip r (y.val j)
  have hPos : 0 < (ℓ:ℝ) := Nat.cast_pos.mpr hℓ
  have hM : |(∑ j, v j)/(ℓ:ℝ)| ≤ r := by
    rw [abs_div,abs_of_pos hPos]
    apply (div_le_iff₀ hPos).mpr
    exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
      (g:=fun _ ↦ r) fun _ _ ↦ abs_symmetricClip_le hr _)).trans_eq
      (by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm])
  change |v i-(∑ j, v j)/(ℓ:ℝ)| ≤ 2*r
  exact (abs_sub _ _).trans (by linarith only [abs_symmetricClip_le hr (y.val i),hM])

theorem sum_abs_ringIncrementClip_sub_le {ℓ : ℕ} (hℓ : 0 < ℓ) (r : ℝ)
    (x y : RingIncrements ℓ) :
    (∑ i, |(ringIncrementClip r x).val i-(ringIncrementClip r y).val i|) ≤ 2*∑ i, |x.val i-y.val i| := by
  let v : EuclideanSpace ℝ (Fin ℓ) :=
    WithLp.toLp 2 (fun j ↦ symmetricClip r (x.val j)-symmetricClip r (y.val j))
  have h (i : Fin ℓ) : (ringIncrementClip r x).val i-(ringIncrementClip r y).val i =
      quadraticRingCenteredIncrement v i := by
    change (symmetricClip r (x.val i)-(∑ j, symmetricClip r (x.val j))/(ℓ:ℝ))-
      (symmetricClip r (y.val i)-(∑ j, symmetricClip r (y.val j))/(ℓ:ℝ)) =
      symmetricClip r (x.val i)-symmetricClip r (y.val i)-
        (∑ j, (symmetricClip r (x.val j)-symmetricClip r (y.val j)))/(ℓ:ℝ)
    rw [Finset.sum_sub_distrib,sub_div]
    ring
  simp_rw [h]
  apply (sum_abs_quadraticRingCenteredIncrement_le hℓ v).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum fun i _ ↦ abs_symmetricClip_sub_le r _ _

end NHBandPoisson
