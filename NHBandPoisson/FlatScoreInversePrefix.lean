module

public import NHBandPoisson.FlatScoreInverseGradient
public import NHBandPoisson.ScoreArcDirections
public import NHBandPoisson.CumulativeIncrements
public import Mathlib.Order.Interval.Finset.Fin

/-! A prefix tests the quadratic Hessian through a centered indicator
with only two boundary jumps. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

theorem centeredIndicatorDirection_apply {ℓ : ℕ} (s : Finset (Fin ℓ)) (i : Fin ℓ) :
    (centeredIndicatorDirection s).val i =
      (if i ∈ s then 1 else 0)-(s.card : ℝ)/(ℓ : ℝ) := by
  have h := congrFun (map_sum (incrementHyperplane ℓ).subtype
    (fun j ↦ centeredCoordinateDirection j) s) i
  change (centeredIndicatorDirection s).val i = _ at h
  simp only [Finset.sum_apply,Submodule.subtype_apply] at h
  rw [h]
  change (∑ j ∈ s, ((if i = j then 1 else 0)-(ℓ : ℝ)⁻¹)) = _
  simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv]

theorem dot_centeredIndicatorDirections {ℓ : ℕ} (s t : Finset (Fin ℓ)) :
    (∑ i, (centeredIndicatorDirection s).val i*(centeredIndicatorDirection t).val i) =
      ((s ∩ t).card : ℝ)-(s.card : ℝ)*(t.card : ℝ)/(ℓ : ℝ) := by
  rw [dot_centeredIndicatorDirection]
  simp_rw [centeredIndicatorDirection_apply]
  rw [Finset.sum_sub_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,
    nsmul_eq_mul,mul_one]
  have he : t.filter (fun x ↦ x ∈ s) = s ∩ t := by ext; simp [and_comm]
  rw [he]
  ring

theorem card_prefixBonds {ℓ : ℕ} (j : Fin ℓ) : (prefixBonds j).card = j.val := by
  have h : prefixBonds j = Finset.Iio j := by
    ext i
    simp only [prefixBonds,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iio,Fin.lt_def]
  rw [h,Fin.card_Iio]

theorem dot_centeredPrefixDirections {ℓ : ℕ} (j k : Fin ℓ) :
    (∑ i, (centeredIndicatorDirection (prefixBonds j)).val i*
        (centeredIndicatorDirection (prefixBonds k)).val i) =
      (min j.val k.val : ℝ)-(j.val : ℝ)*(k.val : ℝ)/(ℓ : ℝ) := by
  rw [dot_centeredIndicatorDirections,card_prefixBonds,card_prefixBonds]
  let m : Fin ℓ := ⟨min j.val k.val,(min_le_left _ _).trans_lt j.isLt⟩
  have h : prefixBonds j ∩ prefixBonds k = prefixBonds m := by
    ext i
    simp [prefixBonds,m,lt_min_iff]
  rw [h,card_prefixBonds]
  change ((min j.val k.val : ℕ) : ℝ)-(j.val : ℝ)*(k.val : ℝ)/(ℓ : ℝ) = _
  rw [Nat.cast_min]

set_option maxHeartbeats 4200000 in
theorem sum_sq_ringBackwardDifference_centeredPrefix_le {ℓ : ℕ} (j : Fin ℓ) :
    (∑ i, ringBackwardDifference (centeredIndicatorDirection (prefixBonds j)).val i^2) ≤ 2 := by
  let e := finRotate ℓ
  let z : Fin ℓ := ⟨0,j.pos⟩
  let v := (centeredIndicatorDirection (prefixBonds j)).val
  let p (i : Fin ℓ) : ℝ := if i.val < j.val then 1 else 0
  have he (i : Fin ℓ) : ringBackwardDifference v (e i) = p (e i)-p i := by
    unfold ringBackwardDifference v p
    rw [e.symm_apply_apply,centeredIndicatorDirection_apply,centeredIndicatorDirection_apply]
    simp only [prefixBonds,Finset.mem_filter,Finset.mem_univ,true_and]
    ring
  have hStep (i : Fin ℓ) : (e i).val = (i.val+1)%ℓ := by
    let _ : NeZero ℓ := j.neZero
    change (finRotate ℓ i).val = _
    rw [finRotate_apply,Fin.add_def,Fin.val_one']
    change (i.val+1%ℓ)%ℓ = _
    rw [Nat.add_mod_mod]
  have hEq (i : Fin ℓ) (hz : e i ≠ z) (hj : e i ≠ j) : p (e i) = p i := by
    have hi : i.val+1 < ℓ := by
      by_contra! hi
      have hEq : i.val+1 = ℓ := by omega
      apply hz
      apply Fin.ext
      rw [hStep,hEq,Nat.mod_self]
    have hv : (e i).val = i.val+1 := (hStep i).trans (Nat.mod_eq_of_lt hi)
    have hjv : i.val+1 ≠ j.val := fun h ↦ hj (Fin.ext (hv.trans h))
    have ht : (e i).val < j.val ↔ i.val < j.val := by rw [hv]; omega
    simp only [p,ht]
  have hSq (i : Fin ℓ) : (p (e i)-p i)^2 ≤ 1 := by
    unfold p
    split_ifs <;> norm_num
  have hBd (i : Fin ℓ) : ringBackwardDifference v (e i)^2 ≤
      (if e i = j then 1 else 0)+(if e i = z then 1 else 0) := by
    rw [he]
    by_cases hj : e i = j
    · apply (hSq i).trans
      rw [ite_eq_left hj]
      split_ifs <;> norm_num
    by_cases hz : e i = z
    · exact (hSq i).trans (by simp only [ite_eq_right hj,ite_eq_left hz,zero_add,le_refl])
    rw [hEq i hz hj,sub_self,ite_eq_right hj,ite_eq_right hz]
    norm_num
  calc
    (∑ i, ringBackwardDifference v i^2) =
        ∑ i, ringBackwardDifference v (e i)^2 :=
      (Equiv.sum_comp e (fun i ↦ ringBackwardDifference v i^2)).symm
    _ ≤ ∑ i, ((if e i = j then 1 else 0)+(if e i = z then 1 else 0)) :=
      Finset.sum_le_sum fun i _ ↦ hBd i
    _ = 2 := by
      let f (u : Fin ℓ) : ℝ := (if u = j then 1 else 0)+(if u = z then 1 else 0)
      calc
        (∑ i, f (e i)) = ∑ i, f i := Equiv.sum_comp e f
        _ = 2 := by
          simp only [f,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
          norm_num

theorem abs_flatScore_inversePrefixDot_sub_bridgeKernel {q δ : ℝ} (hq : 0 ≤ q)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) {ℓ : ℕ} (j k : Fin ℓ)
    (v : Fin ℓ → ℝ) (hv : flatScoreLinear q ℓ v = (centeredIndicatorDirection (prefixBonds k)).val) :
    let a := 2*(1-q)/3
    let b := (2*q-1)/9
    |(∑ i, (centeredIndicatorDirection (prefixBonds j)).val i*v i)-
      ((min j.val k.val : ℝ)-(j.val : ℝ)*(k.val : ℝ)/(ℓ : ℝ))/a| ≤
      2*|b| / (a*(2*δ/9)) := by
  intro a b
  let u := (centeredIndicatorDirection (prefixBonds j)).val
  let d := Real.sqrt 2
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hd₂ : d^2 = 2 := Real.sq_sqrt (by norm_num)
  have hU : (∑ i, ringBackwardDifference u i^2) ≤ d^2 :=
    hd₂.symm ▸ sum_sq_ringBackwardDifference_centeredPrefix_le j
  have hV : (∑ i, ringBackwardDifference (flatScoreLinear q ℓ v) i^2) ≤ d^2 := by
    rw [hv,hd₂]
    exact sum_sq_ringBackwardDifference_centeredPrefix_le k
  have h := abs_flatScore_inverseDot_sub_scalarDot hq hδ hδ' hBulk hd hd u v hU hV
  change |(∑ i, u i*v i)-(∑ i, u i*flatScoreLinear q ℓ v i)/a| ≤
    |b| * (d*d)/(a*(2*δ/9)) at h
  rw [hv,dot_centeredPrefixDirections,← sq,hd₂,mul_comm |b|] at h
  exact h

end NHBandPoisson
