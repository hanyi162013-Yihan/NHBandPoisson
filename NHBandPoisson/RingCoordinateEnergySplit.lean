module

public import NHBandPoisson.RingGibbsLogRatioCubeLipschitz
public import NHBandPoisson.FlatScoreInverseCoordinate
public import NHBandPoisson.RingCoordinateHaarSplit

/-! In the inverse-Hessian direction, the coordinate splits off with a
positive variance bounded uniformly away from zero. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

theorem quadraticRingEnergy_coordinate_direction {L : ℕ} (q : ℝ) (j : Fin L)
    (v : RingIncrements L)
    (hv : ∀ y : RingIncrements L, (∑ i, v.val i*flatScoreLinear q L y.val i) = y.val j)
    (y : RingIncrements L) (t : ℝ) :
    quadraticRingEnergy q (y+t • v).val-quadraticRingEnergy q y.val =
      t*y.val j+t^2*v.val j/2 := by
  change quadraticRingEnergy q (y.val+t • v.val)-quadraticRingEnergy q y.val = _
  rw [quadraticRingEnergy_add_smul,hv y]
  have hh : quadraticRingEnergy q v.val = v.val j/2 := congrArg (fun x : ℝ ↦ x/2) (hv v)
  rw [hh]
  ring

theorem quadraticRingEnergy_nonneg {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hBulk : q ≤ 1-δ) {L : ℕ} (y : Fin L → ℝ) :
    0 ≤ quadraticRingEnergy q y := by
  apply div_nonneg _ (by norm_num)
  exact (by positivity : 0 ≤ (2*δ/9)*(∑ i, y i^2)).trans
    (flatScoreLinear_coercive hq hδ hδ' hBulk _)

theorem flatScoreCoordinate_direction_variance_ge {q δ : ℝ}
    (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ)
    {L : ℕ} (hL : 2 ≤ L) (j : Fin L) (v : RingIncrements L)
    (hv : ∀ y : RingIncrements L, (∑ i, v.val i*flatScoreLinear q L y.val i) = y.val j) :
    1/56 ≤ v.val j := by
  let u := centeredCoordinateDirection j
  have hL' : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hU : u.val j = 1-(L:ℝ)⁻¹ := by change (if j=j then 1 else 0)-(L:ℝ)⁻¹ = _; simp
  have hU₀ : 1/2 ≤ u.val j := by
    rw [hU]
    have h := inv_anti₀ (by norm_num : (0:ℝ) < 2) hL'
    linarith only [h]
  have hV : 0 < v.val j := by
    have hNe : v ≠ 0 := by
      intro h₀
      have h := hv u
      rw [h₀] at h
      simp only [Submodule.coe_zero,Pi.zero_apply,zero_mul,Finset.sum_const_zero] at h
      linarith only [h,hU₀]
    have hPos : 0 < ∑ i, v.val i^2 := by
      by_contra! h
      apply hNe
      apply Subtype.ext
      funext i
      have hle := Finset.single_le_sum (f := fun x ↦ v.val x^2)
        (fun x _ ↦ sq_nonneg _) (Finset.mem_univ i)
      change v.val i = 0
      nlinarith only [hle.trans h]
    rw [← hv v]
    exact (mul_pos (by positivity : 0 < 2*δ/9) hPos).trans_le
      (flatScoreLinear_coercive hq hδ.le hδ' hBulk _)
  have hUB : (∑ i, u.val i^2) ≤ 1 := by
    rw [centeredCoordinateDirection_sum_sq]
    exact sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg L))
  have hQ : quadraticRingEnergy q u.val ≤ 7 := by
    have hq' : q ≤ 1 := by linarith only [hBulk,hδ]
    have h := (le_abs_self _).trans (periodicEnergyCurvature_abs_le hq hq' (0 : Fin L → ℝ) u.val)
    unfold quadraticRingEnergy
    rw [flatScoreLinear_dot_self]
    linarith only [h,hUB]
  let t := -u.val j/v.val j
  have hE := quadraticRingEnergy_coordinate_direction q j v hv u t
  have hN := quadraticRingEnergy_nonneg hq hδ.le hδ' hBulk (u+t • v).val
  have hEq : t*u.val j+t^2*v.val j/2 = -(u.val j)^2/(2*v.val j) := by
    dsimp [t]
    field_simp [hV.ne']
    ring
  rw [hEq,neg_div] at hE
  have hD : (u.val j)^2/(2*v.val j) ≤ 7 := by linarith only [hN,hE,hQ]
  have h := (div_le_iff₀ (by positivity : 0 < 2*v.val j)).mp hD
  have hU₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hU₀ 2
  linarith only [h,hU₂]

theorem quadraticRingEnergy_ringCoordinateSplit_symm {q W : ℝ} (hW : 0 < W)
    {L : ℕ} (j : Fin L) (v : RingIncrements L) (hV : v.val j ≠ 0)
    (hv : ∀ y : RingIncrements L, (∑ i, v.val i*flatScoreLinear q L y.val i) = y.val j)
    (p : ℝ × RingCoordinateKernel j) :
    let T := ringCoordinateSplit j v hV (Real.sqrt W) (Real.sqrt_pos.mpr hW).ne'
    W*quadraticRingEnergy q (T.symm p).val =
      W*quadraticRingEnergy q p.2.val.val+p.1^2/(2*v.val j) := by
  intro T
  rw [ringCoordinateSplit_symm_apply]
  let t := p.1/(Real.sqrt W*v.val j)
  have h := quadraticRingEnergy_coordinate_direction q j v hv p.2.val t
  rw [ringCoordinateKernel_eval,mul_zero,zero_add] at h
  have hEq : W*(t^2*v.val j/2) = p.1^2/(2*v.val j) := by
    unfold t
    rw [div_pow,mul_pow,Real.sq_sqrt hW.le]
    field_simp [hV,hW.ne']
  linarith only [congrArg (W*·) h,hEq]

end NHBandPoisson
