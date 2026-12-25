module

public import NHBandPoisson.CrossoverArcReferenceChartTightness
public import NHBandPoisson.CrossoverArcCenterPhysicalReference

/-! The small path increments and bounded logarithmic heights read
out exactly as the coefficients needed on the physical chart. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

theorem ringIncrementPathReadout_crossoverArcGrid {l : ℕ} (b : RingIncrements (l+1))
    (j : Fin (l+2)) :
    ringIncrementPathReadout (l+1) 1 b (crossoverGridEndpoint l j)=
      ∑ i : Fin (l+1),if i.val<j.val then b.val i else 0 := by
  rw [ringIncrementPathReadout,quadraticRingInterpolatedPath_apply,one_mul]
  change (∑ i : Fin (l+1),b.val i*(quadraticRingPrefixWeight (l+1)
    (crossoverGridEndpoint l j:ℝ) i-(crossoverGridEndpoint l j:ℝ)))=_
  have hShift : (∑ i : Fin (l+1),b.val i*(crossoverGridEndpoint l j:ℝ))=0 := by
    rw [← Finset.sum_mul,b.property,zero_mul]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,hShift,sub_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [quadraticRingPrefixWeight_at_grid_endpoint]
  split_ifs <;> simp

theorem crossoverArcPathMeshIncrement_logReadout {l : ℕ} (b : RingIncrements (l+1))
    (j : Fin (l+1)) : crossoverArcPathMeshIncrement l (ringIncrementPathReadout (l+1) 1 b) j=b.val j := by
  unfold crossoverArcPathMeshIncrement
  rw [ringIncrementPathReadout_crossoverArcGrid,ringIncrementPathReadout_crossoverArcGrid,
    ← Finset.sum_sub_distrib]
  calc
    _ = (if j.val<j.succ.val then b.val j else 0)-
        (if j.val<j.castSucc.val then b.val j else 0) := by
      apply Finset.sum_eq_single j
      · intro i _ hij
        have hVal : i.val≠j.val := fun h ↦ hij (Fin.ext h)
        simp only [Fin.val_succ,Fin.val_castSucc]
        by_cases h : i.val<j.val
        · rw [ite_eq_left (show i.val<j.val+1 by omega),ite_eq_left h,sub_self]
        · rw [ite_eq_right (show ¬ i.val<j.val+1 by omega),ite_eq_right h,sub_zero]
      · exact fun h ↦ (h (Finset.mem_univ j)).elim
    _ = _ := by simp

theorem crossoverArcPathMeshIncrement_add (l : ℕ) (f g : P) (j : Fin (l+1)) :
    crossoverArcPathMeshIncrement l (f+g) j=
      crossoverArcPathMeshIncrement l f j+crossoverArcPathMeshIncrement l g j := by
  unfold crossoverArcPathMeshIncrement
  simp only [ContinuousMap.add_apply]
  ring

theorem crossoverArcPathMeshIncrement_winding (l : ℕ) (m : ℤ) (j : Fin (l+1)) :
    crossoverArcPathMeshIncrement l (crossoverWindingPath m) j=crossoverRankOneWindingMean (l+1) m := by
  unfold crossoverArcPathMeshIncrement crossoverWindingPath crossoverRankOneWindingMean
  simp only [ContinuousMap.smul_apply,ContinuousMap.coe_mk,smul_eq_mul,← mul_sub]
  change (2*Real.pi*(m:ℝ))*((((j.val+1:ℕ):ℝ)/(l+1))-((j.val:ℝ)/(l+1)))=_
  rw [← sub_div,Nat.cast_succ,add_sub_cancel_left,Nat.cast_succ]
  ring

theorem crossoverArcPathMeshIncrement_angularReference {l : ℕ} (q W : ℝ)
    (z : Fin (l+1)→ℝ) (m : ℤ) (j : Fin (l+1)) :
    crossoverArcPathMeshIncrement l (crossoverRankOneScalarReferencePath q W z+crossoverWindingPath m) j=
      crossoverRankOneScalarReference q W z j+crossoverRankOneWindingMean (l+1) m := by
  rw [crossoverArcPathMeshIncrement_add,crossoverArcPathMeshIncrement_winding,
    crossoverRankOneScalarReferencePath,crossoverArcPathMeshIncrement_logReadout]

theorem crossoverArcPhysicalMass_chart_bounds {l : ℕ} (b : RingIncrements (l+1)) {B : ℝ}
    (hNorm : ‖ringIncrementPathReadout (l+1) 1 b‖≤B) :
    (∀ i,Real.sqrt (crossoverRankOnePhysicalMass b.val i)≤Real.exp B ∧
      (Real.sqrt (crossoverRankOnePhysicalMass b.val i))⁻¹≤Real.exp B) ∧
    crossoverRankOnePhysicalReciprocalJacobian b.val≤Real.exp (2*B) := by
  let β := cyclicPrefixValues b.val
  let Z := (∑ j,Real.exp (β j))/((l+1:ℕ):ℝ)
  let F := crossoverRankOnePhysicalMass b.val
  have hL : 0<((l+1:ℕ):ℝ) := by positivity
  have hβ (i : Fin (l+1)) : |β i|≤B := by
    have h := (ringIncrementPathReadout (l+1) 1 b).norm_coe_le_norm (quadraticRingSiteTime i)
    simpa only [ringIncrementPathReadout_at_site,one_mul,Real.norm_eq_abs,β,
      cyclicPrefixValues_eq_sum_prefixBonds] using h.trans hNorm
  have hF (i : Fin (l+1)) : F i=Real.exp (β i)/Z := rfl
  have hZb : Z≤Real.exp B := by
    apply (div_le_iff₀ hL).mpr
    calc
      _ ≤ ∑ _ : Fin (l+1),Real.exp B :=
        Finset.sum_le_sum (fun i _ ↦ Real.exp_le_exp.mpr ((le_abs_self _).trans (hβ i)))
      _ = _ := by simp [mul_comm,Nat.cast_succ]
  have hLo : Real.exp (-B)≤Z := by
    apply (le_div_iff₀ hL).mpr
    calc
      _ = ∑ _ : Fin (l+1),Real.exp (-B) := by simp [mul_comm,Nat.cast_succ]
      _ ≤ _ := Finset.sum_le_sum (fun i _ ↦ Real.exp_le_exp.mpr ((abs_le.mp (hβ i)).1))
  have hInv (i : Fin (l+1)) : (F i)⁻¹≤Real.exp (2*B) := by
    rw [hF,inv_div]
    refine (div_le_div_of_nonneg_right hZb (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_sub]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hβ i)).1])
  have hSqrt : Real.sqrt (Real.exp (2*B))=Real.exp B := by
    rw [show 2*B=B+B by ring,Real.exp_add,← pow_two,Real.sqrt_sq (Real.exp_pos _).le]
  refine ⟨?_,?_⟩
  · intro i
    have hUp : F i≤Real.exp (2*B) := by
      rw [hF]
      apply (div_le_iff₀ ((Real.exp_pos _).trans_le hLo)).mpr
      calc
        _ ≤ Real.exp B := Real.exp_le_exp.mpr ((le_abs_self _).trans (hβ i))
        _ = Real.exp (2*B)*Real.exp (-B) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hLo (Real.exp_nonneg _)
    change Real.sqrt (F i)≤_ ∧ (Real.sqrt (F i))⁻¹≤_
    rw [← Real.sqrt_inv]
    exact ⟨(Real.sqrt_le_sqrt hUp).trans_eq hSqrt,(Real.sqrt_le_sqrt (hInv i)).trans_eq hSqrt⟩
  ·
    change (∑ i,(F i)⁻¹)/((l+1:ℕ):ℝ)≤_
    apply (div_le_iff₀ hL).mpr
    refine (Finset.sum_le_sum (fun i _ ↦ hInv i)).trans_eq ?_
    simp [mul_comm,Nat.cast_succ]

end NHBandPoisson
