module

public import NHBandPoisson.CrossoverShearWeightMesh

/-! Interpolation of a lattice path in a real normed space, using the
same prefix weights as the Gaussian driver paths. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def crossoverLatticeInterpolatedPath (l : ℕ) (z : Fin (l+2)→E) : C(unitInterval,E) :=
  ⟨fun t ↦ z 0+∑ i : Fin (l+1),quadraticRingPrefixWeight (l+1) (t:ℝ) i • (z i.succ-z i.castSucc),
    continuous_const.add (continuous_finsetSum _ fun i _ ↦
      ((continuous_quadraticRingPrefixWeight (l+1) i).comp continuous_subtype_val).smul continuous_const)⟩

theorem continuous_crossoverLatticeInterpolatedPath (l : ℕ) :
    Continuous (crossoverLatticeInterpolatedPath (E:=E) l) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (Fin (l+2)→E)×unitInterval ↦ p.1 0+
    ∑ i : Fin (l+1),quadraticRingPrefixWeight (l+1) (p.2:ℝ) i • (p.1 i.succ-p.1 i.castSucc))
  apply ((continuous_apply 0).comp continuous_fst).add
  apply continuous_finsetSum
  intro i _
  exact ((continuous_quadraticRingPrefixWeight (l+1) i).comp
    (continuous_subtype_val.comp continuous_snd)).smul
      (((continuous_apply i.succ).comp continuous_fst).sub ((continuous_apply i.castSucc).comp continuous_fst))

private theorem crossoverLattice_sum_increments (l : ℕ) (z : Fin (l+2)→E) (j : Fin (l+2)) :
    z 0+(∑ i : Fin (l+1),if i.val < j.val then z i.succ-z i.castSucc else 0)=z j := by
  induction j using Fin.induction with
  | zero => simp
  | succ j ih =>
    let d (i : Fin (l+1)) := z i.succ-z i.castSucc
    let S (n : ℕ) := ∑ i : Fin (l+1),if i.val<n then d i else 0
    have hDiff : S j.succ.val-S j.castSucc.val=d j := by
      unfold S
      rw [← Finset.sum_sub_distrib]
      calc
        _ = (if j.val < j.succ.val then d j else 0) -
            (if j.val < j.castSucc.val then d j else 0) := by
          apply Finset.sum_eq_single j
          · intro i _ hi
            have hval : i.val≠j.val := fun h ↦ hi (Fin.ext h)
            simp only [Fin.val_succ,Fin.val_castSucc]
            by_cases h : i.val < j.val
            · rw [ite_eq_left (show i.val < j.val+1 by omega),ite_eq_left h,sub_self]
            · rw [ite_eq_right (show ¬ i.val < j.val+1 by omega),ite_eq_right h,sub_zero]
          · exact fun h ↦ (h (Finset.mem_univ _)).elim
        _ = _ := by simp
    change z 0+S j.succ.val=z j.succ
    change z 0+S j.castSucc.val=z j.castSucc at ih
    rw [eq_add_of_sub_eq hDiff]
    unfold d
    rw [add_comm (z j.succ-z j.castSucc),← add_assoc,ih,add_sub_cancel]

theorem crossoverLatticeInterpolatedPath_at_grid (l : ℕ) (z : Fin (l+2)→E) (j : Fin (l+2)) :
    crossoverLatticeInterpolatedPath l z (crossoverGridEndpoint l j)=z j := by
  change z 0+∑ i : Fin (l+1),quadraticRingPrefixWeight (l+1)
    (crossoverGridEndpoint l j : ℝ) i • (z i.succ-z i.castSucc)=_
  simp_rw [quadraticRingPrefixWeight_at_grid_endpoint,ite_smul,one_smul,zero_smul]
  exact crossoverLattice_sum_increments l z j

set_option maxHeartbeats 5300000 in
theorem crossoverLatticeInterpolatedPath_in_cell (l : ℕ) (z : Fin (l+2)→E) (j : Fin (l+1))
    (t : unitInterval) (h₀ : (j.val:ℝ)≤(l+1:ℝ)*(t:ℝ)) (h₁ : (l+1:ℝ)*(t:ℝ)≤(j.val:ℝ)+1) :
    let a := (l+1:ℝ)*(t:ℝ)-(j.val:ℝ)
    crossoverLatticeInterpolatedPath l z t = (1-a) • z j.castSucc+a • z j.succ := by
  intro a
  let d (i : Fin (l+1)) := z i.succ-z i.castSucc
  let w (i : Fin (l+1)) := quadraticRingPrefixWeight (l+1) (t:ℝ) i
  let v (i : Fin (l+1)) := if i.val<j.val then d i else 0
  have ha₀ : 0≤a := sub_nonneg.mpr h₀
  have ha₁ : a≤1 := by unfold a; linarith only [h₁]
  have hW : w j=a := by
    unfold w quadraticRingPrefixWeight
    rw [Nat.cast_add,Nat.cast_one]
    change min 1 (max 0 a)=a
    rw [max_eq_right ha₀,min_eq_right ha₁]
  have hDiff : (∑ i,w i • d i)-(∑ i,v i)=a • d j := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ = w j • d j-v j := by
        apply Finset.sum_eq_single j
        · intro i _ hi
          have hval : i.val≠j.val := fun h ↦ hi (Fin.ext h)
          by_cases h : i.val<j.val
          · have hi' : (i.val:ℝ)+1≤(j.val:ℝ) := by exact_mod_cast h
            have hw : w i=1 := by
              unfold w quadraticRingPrefixWeight
              rw [Nat.cast_add,Nat.cast_one]
              have he : 1≤(l+1:ℝ)*(t:ℝ)-(i.val:ℝ) := by linarith only [hi',h₀]
              rw [max_eq_right (zero_le_one.trans he),min_eq_left he]
            rw [hw,one_smul,show v i=d i from ite_eq_left h,sub_self]
          · have hi' : (j.val:ℝ)+1≤(i.val:ℝ) := by
              exact_mod_cast (show j.val + 1 ≤ i.val by omega)
            have hw : w i=0 := by
              unfold w quadraticRingPrefixWeight
              rw [Nat.cast_add,Nat.cast_one]
              have he : (l+1:ℝ)*(t:ℝ)-(i.val:ℝ)≤0 := by linarith only [hi',h₁]
              rw [max_eq_left he,min_eq_right zero_le_one]
            rw [hw,zero_smul,show v i=0 from ite_eq_right h,sub_zero]
        · exact fun h ↦ (h (Finset.mem_univ _)).elim
      _ = a • d j := by rw [hW,show v j=0 from ite_eq_right (Nat.lt_irrefl _),sub_zero]
  have hPrefix : z 0+∑ i,v i=z j.castSucc := crossoverLattice_sum_increments l z j.castSucc
  change z 0+∑ i,w i • d i=_
  rw [eq_add_of_sub_eq hDiff,add_comm (a • d j),← add_assoc,hPrefix]
  unfold d
  rw [smul_sub,sub_smul (1:ℝ) a (z j.castSucc),one_smul]
  abel

def crossoverLatticeCell (l : ℕ) (t : unitInterval) : Fin (l+1) :=
  ⟨min ⌊(l+1:ℝ)*(t:ℝ)⌋₊ l,Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem crossoverLatticeCell_bounds (l : ℕ) (t : unitInterval) :
    (crossoverLatticeCell l t : ℕ) ≤ (⌊(l+1:ℝ)*(t:ℝ)⌋₊ : ℕ) ∧
    ((crossoverLatticeCell l t : ℕ):ℝ)≤(l+1:ℝ)*(t:ℝ) ∧
    (l+1:ℝ)*(t:ℝ)≤((crossoverLatticeCell l t : ℕ):ℝ)+1 := by
  let x := (l+1:ℝ)*(t:ℝ)
  have h₀ : 0≤x := mul_nonneg (by positivity) t.2.1
  have h₁ : x≤l+1 := by
    unfold x
    exact (mul_le_mul_of_nonneg_left t.2.2 (by positivity)).trans_eq (mul_one _)
  have hMin : min ⌊x⌋₊ l≤⌊x⌋₊ := min_le_left _ _
  refine ⟨hMin,(Nat.cast_le.mpr hMin).trans (Nat.floor_le h₀),?_⟩
  change x≤(min ⌊x⌋₊ l:ℕ)+1
  by_cases h : ⌊x⌋₊≤l
  · rw [min_eq_left h]
    exact (Nat.lt_floor_add_one x).le
  · rw [min_eq_right (le_of_not_ge h)]
    exact h₁

theorem dist_crossoverLatticeInterpolatedPath_left_le (l : ℕ)
    (z : Fin (l+2)→E) (t : unitInterval) :
    let j := crossoverLatticeCell l t
    dist (crossoverLatticeInterpolatedPath l z t) (z j.castSucc)≤dist (z j.succ) (z j.castSucc) := by
  intro j
  have h := (crossoverLatticeCell_bounds l t).2
  let a := (l+1:ℝ)*(t:ℝ)-(j.val:ℝ)
  have ha₀ : 0≤a := sub_nonneg.mpr h.1
  have ha₁ : a≤1 := by unfold a; linarith only [h.2]
  rw [crossoverLatticeInterpolatedPath_in_cell l z j t h.1 h.2,dist_eq_norm,dist_eq_norm]
  change ‖((1-a) • z j.castSucc+a • z j.succ)-z j.castSucc‖≤‖z j.succ-z j.castSucc‖
  have he : (1-a) • z j.castSucc+a • z j.succ-z j.castSucc=a • (z j.succ-z j.castSucc) := by
    rw [sub_smul (1:ℝ),one_smul,smul_sub]
    abel
  rw [he,norm_smul,Real.norm_of_nonneg ha₀]
  exact mul_le_of_le_one_left (norm_nonneg _) ha₁

end NHBandPoisson
