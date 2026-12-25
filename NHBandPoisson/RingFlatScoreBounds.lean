module

public import NHBandPoisson.GibbsBondSums

/-! A sum-of-squares estimate for the score remainder and a uniform
coordinate bound for the test direction from the flat Hessian. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

theorem exists_periodicScore_local_quadratic_error :
    ∃ C>0, ∀ q : ℝ, 0≤q → q≤1 → ∀ {ℓ : ℕ} (y : Fin ℓ → ℝ), (∀ j,|y j|≤1) →
      ∀ i, |periodicScore q y i-flatScoreLinear q ℓ y i| ≤
        C*(y ((finRotate ℓ).symm i)^2+y i^2+y (finRotate ℓ i)^2) := by
  classical
  obtain ⟨C,hC,hLocal⟩ := exists_periodicScore_quadratic_error
  refine ⟨C,hC,?_⟩
  intro q hq hq' ℓ y hy i
  let e := finRotate ℓ
  let s : Finset (Fin ℓ) := {e.symm i,i,e i}
  let u (j : Fin ℓ) := if j∈s then y j else 0
  let r := max |y (e.symm i)| (max |y i| |y (e i)|)
  have hr : 0≤r := (abs_nonneg _).trans (le_max_left _ _)
  have hr' : r≤1 := max_le (hy _) (max_le (hy _) (hy _))
  have hu (j : Fin ℓ) : |u j|≤r := by
    unfold u
    split_ifs with hj
    · simp only [s, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    · simpa only [abs_zero] using hr
  have hp := hLocal q r hq hq' hr hr' u hu i
  have hEq : |periodicScore q u i-flatScoreLinear q ℓ u i|=
      |periodicScore q y i-flatScoreLinear q ℓ y i| := by
    simp [periodicScore,flatScoreLinear_apply,u,s,e]
  rw [hEq] at hp
  have hsq : r^2≤y (e.symm i)^2+y i^2+y (e i)^2 := by
    unfold r
    rcases max_choice |y (e.symm i)| (max |y i| |y (e i)|) with h | h
    · rw [h,sq_abs]
      linarith [sq_nonneg (y i),sq_nonneg (y (e i))]
    · rw [h]
      rcases max_choice |y i| |y (e i)| with h' | h'
      · rw [h',sq_abs]
        linarith [sq_nonneg (y (e.symm i)),sq_nonneg (y (e i))]
      · rw [h',sq_abs]
        linarith [sq_nonneg (y (e.symm i)),sq_nonneg (y i)]
  exact hp.trans (mul_le_mul_of_nonneg_left hsq hC.le)

theorem exists_sum_abs_periodicScore_quadratic_error :
    ∃ B>0, ∀ q : ℝ, 0≤q → q≤1 → ∀ {ℓ : ℕ} (y : Fin ℓ → ℝ), (∀ j,|y j|≤1) →
      (∑ i,|periodicScore q y i-flatScoreLinear q ℓ y i|)≤B*∑ i,y i^2 := by
  obtain ⟨C,hC,hLocal⟩ := exists_periodicScore_local_quadratic_error
  refine ⟨3*C,by positivity,?_⟩
  intro q hq hq' ℓ y hy
  let e := finRotate ℓ
  calc
    _ ≤ ∑ i,C*(y (e.symm i)^2+y i^2+y (e i)^2) := Finset.sum_le_sum fun i _ ↦ hLocal q hq hq' y hy i
    _ = _ := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
        show (∑ i,y (e.symm i)^2)=∑ i,y i^2 from Equiv.sum_comp e.symm (fun i ↦ y i^2),
        show (∑ i,y (e i)^2)=∑ i,y i^2 from Equiv.sum_comp e (fun i ↦ y i^2)]
      ring

theorem flatScoreLinear_diagonalDominance {q δ : ℝ}
    (hq : 0≤q) (hδ₀ : 0≤δ) (hδ : δ≤1) (hqδ : q≤1-δ) :
    2*δ/9≤(4-2*q)/9-2*|(2*q-1)/9| := by
  rcases le_total 0 ((2*q-1)/9) with h | h
  · rw [abs_of_nonneg h]
    linarith
  · rw [abs_of_nonpos h]
    linarith

theorem abs_le_of_flatScoreLinear_bound {q δ M : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hqδ : q≤1-δ)
    {ℓ : ℕ} (hℓ : 0<ℓ) (v : Fin ℓ → ℝ)
    (hv : ∀ i,|flatScoreLinear q ℓ v i|≤M) :
    ∀ i, |v i|≤M/(2*δ/9) := by
  let : Nonempty (Fin ℓ) := ⟨⟨0,hℓ⟩⟩
  obtain ⟨j,_,hMax⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |v i|) Finset.univ_nonempty
  have hm (i : Fin ℓ) : |v i|≤|v j| := hMax i (Finset.mem_univ _)
  let b := (2*q-1)/9
  let d := (4-2*q)/9
  have hd : 0≤d := by dsimp [d]; linarith
  have hDiag : d*v j=flatScoreLinear q ℓ v j+b*(v ((finRotate ℓ).symm j)+v (finRotate ℓ j)) := by
    unfold d b
    rw [flatScoreLinear_apply]
    ring
  have hTriangle := abs_add_le (flatScoreLinear q ℓ v j) (b*(v ((finRotate ℓ).symm j)+v (finRotate ℓ j)))
  rw [← hDiag,abs_mul,abs_of_nonneg hd,abs_mul] at hTriangle
  have hNeigh : |v ((finRotate ℓ).symm j)+v (finRotate ℓ j)|≤2*|v j| := by
    exact (abs_add_le _ _).trans (by linarith [hm ((finRotate ℓ).symm j),hm (finRotate ℓ j)])
  have hMul := mul_le_mul_of_nonneg_left hNeigh (abs_nonneg b)
  have hDom := mul_le_mul_of_nonneg_right (flatScoreLinear_diagonalDominance hq hδ.le hδ' hqδ) (abs_nonneg (v j))
  have hProd : (2*δ/9)*|v j|≤M := by
    change _≤(d-2*|b|)*|v j| at hDom
    linarith only [hDom,hTriangle,hMul,hv j]
  intro i
  apply (hm i).trans
  apply (le_div_iff₀ (by positivity)).mpr
  simpa only [mul_comm] using hProd

private theorem abs_centeredIndicatorDirection_le_one {ℓ : ℕ} (hℓ : 0<ℓ)
    (s : Finset (Fin ℓ)) (i : Fin ℓ) : |(centeredIndicatorDirection s).val i|≤1 := by
  classical
  have he : (centeredIndicatorDirection s).val i =
      ∑ j ∈ s,(centeredCoordinateDirection j).val i := by
    have h := congrFun (map_sum (incrementHyperplane ℓ).subtype
      (fun j ↦ centeredCoordinateDirection j) s) i
    simpa only [centeredIndicatorDirection,Submodule.subtype_apply,Finset.sum_apply] using h
  have hcard : (s.card:ℝ)≤(ℓ:ℝ) := by
    exact_mod_cast (s.card_le_univ.trans_eq (Fintype.card_fin ℓ))
  have hℓ' : 0<(ℓ:ℝ) := by exact_mod_cast hℓ
  have hratio : 0≤(s.card:ℝ)/(ℓ:ℝ) ∧ (s.card:ℝ)/(ℓ:ℝ)≤1 :=
    ⟨by positivity,(div_le_one hℓ').mpr hcard⟩
  rw [he]
  change |∑ j ∈ s,((if i=j then (1:ℝ) else 0)-(ℓ:ℝ)⁻¹)|≤1
  simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.sum_const,nsmul_eq_mul,← div_eq_mul_inv]
  split_ifs <;> exact abs_le.mpr ⟨by linarith [hratio.1,hratio.2],by linarith [hratio.1,hratio.2]⟩

theorem exists_flatScoreDirection_for_sum_bounded {q δ : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hqδ : q≤1-δ) {ℓ : ℕ} (hℓ : 0<ℓ)
    (s : Finset (Fin ℓ)) :
    ∃ v : RingIncrements ℓ,
      (∀ y : RingIncrements ℓ, (∑ i,v.val i*flatScoreLinear q ℓ y.val i)=∑ j ∈ s,y.val j) ∧
      (∑ i,v.val i^2)≤(s.card:ℝ)/(2*δ/9)^2 ∧
      ∀ i,|v.val i|≤1/(2*δ/9) := by
  obtain ⟨v,hTest,hNorm⟩ := exists_flatScoreDirection_for_sum hq hδ hδ' hqδ s
  refine ⟨v,hTest,hNorm,?_⟩
  let a := flatScoreOnRing q ℓ v-centeredIndicatorDirection s
  have ha (i : Fin ℓ) : a.val i=flatScoreLinear q ℓ v.val i-(centeredIndicatorDirection s).val i := rfl
  have hZero : (∑ i,a.val i^2)=0 := by
    have h := hTest a
    rw [flatScoreLinear_symmetric,← dot_centeredIndicatorDirection s a] at h
    calc
      _ = ∑ i,a.val i*(flatScoreLinear q ℓ v.val i-(centeredIndicatorDirection s).val i) := by
        simp only [← ha,pow_two]
      _ = _ := by simp only [mul_sub,Finset.sum_sub_distrib,h,sub_self]
  apply abs_le_of_flatScoreLinear_bound hq hδ hδ' hqδ hℓ v.val
  intro i
  have h := Finset.single_le_sum (f := fun j ↦ a.val j^2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [hZero] at h
  have hEq : a.val i=0 := by nlinarith
  rw [ha,sub_eq_zero] at hEq
  rw [hEq]
  exact abs_centeredIndicatorDirection_le_one hℓ s i

end NHBandPoisson
