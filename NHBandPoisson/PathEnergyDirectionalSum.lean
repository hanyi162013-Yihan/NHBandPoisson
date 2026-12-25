module

public import NHBandPoisson.PathEnergyTaylorGlobal
public import NHBandPoisson.PathBoundarySums

/-! The uniform directional energy derivative sums a telescoping
interior expansion and two bounded endpoint terms. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

theorem openPathVertexRatio_interior {m : ℕ} (y : Fin (m+1) → ℝ) (j : Fin m) :
    openPathVertexRatio y j.succ.castSucc = neighborhoodRatio (y j.castSucc) (y j.succ) := by
  unfold openPathVertexRatio neighborhoodRatio
  have hL : openPathVertexLeft y j.succ.castSucc = Real.exp (-y j.castSucc) := by
    rw [← Fin.succ_castSucc,openPathVertexLeft_succ]
  rw [hL,openPathVertexRight_castSucc]

/-- The sum of the bond scores has an exact decomposition into endpoint
slopes and local two-increment interior derivatives. -/
theorem sum_openPathEdgeScore_eq_interior {m : ℕ} (q : Fin (m+2) → ℝ) (s : ℝ) (y : Fin (m+1) → ℝ)
    (hq : ∀ b, b≠Fin.last (m+1) → q b=s) :
    (∑ e, openPathEdgeScore q y e) =
      (Real.exp (y 0)*ratioEnergySlope (q 0) (openPathVertexRatio y 0) -
        Real.exp (-y (Fin.last m))*ratioEnergySlope (q (Fin.last (m+1)))
          (openPathVertexRatio y (Fin.last (m+1)))) +
       ∑ j : Fin m, pathInteriorDirectionalDerivative s (y j.castSucc) (y j.succ) := by
  let A (i : Fin (m+1)) := Real.exp (y i)*ratioEnergySlope (q i.castSucc) (openPathVertexRatio y i.castSucc)
  let B (i : Fin (m+1)) := Real.exp (-y i)*ratioEnergySlope (q i.succ) (openPathVertexRatio y i.succ)
  have hI (j : Fin m) :
      A j.succ-B j.castSucc=pathInteriorDirectionalDerivative s (y j.castSucc) (y j.succ) := by
    unfold A B
    rw [Fin.succ_castSucc,openPathVertexRatio_interior,hq _ (pathBond_castSucc_ne_last _),
      pathInteriorDirectionalDerivative_eq]
    ring
  simp_rw [openPathEdgeScore_eq_slope]
  rw [← Fin.succ_last]
  change (∑ i, (A i-B i)) = (A 0-B (Fin.last m)) +
    ∑ j : Fin m, pathInteriorDirectionalDerivative s (y j.castSucc) (y j.succ)
  rw [Finset.sum_sub_distrib,Fin.sum_univ_succ A,Fin.sum_univ_castSucc B,← Finset.sum_congr rfl (fun j _ ↦ hI j)]
  rw [Finset.sum_sub_distrib]
  ring

theorem sum_path_pairTaylor {m : ℕ} (y : Fin (m+1) → ℝ) (a b : ℝ) :
    (∑ j : Fin m, (a*(y j.castSucc+y j.succ)+b*((y j.succ)^2-(y j.castSucc)^2))) =
      2*a*(∑ i, y i)-a*(y 0+y (Fin.last m))+b*((y (Fin.last m))^2-(y 0)^2) := by
  let f (i : Fin (m+1)) := y i
  let g (i : Fin (m+1)) := (y i)^2
  have hF := Fin.sum_univ_succ f
  have hFl := Fin.sum_univ_castSucc f
  have hG := Fin.sum_univ_succ g
  have hGl := Fin.sum_univ_castSucc g
  simp only [f,g] at hF hFl hG hGl
  simp_rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib]
  have h1 : (∑ i : Fin m, y i.castSucc) = (∑ i : Fin (m+1), y i)-y (Fin.last m) := by linarith only [hFl]
  have h2 : (∑ i : Fin m, y i.succ) = (∑ i : Fin (m+1), y i)-y 0 := by linarith only [hF]
  have h3 : (∑ i : Fin m, (y i.castSucc)^2) = (∑ i : Fin (m+1), (y i)^2)-(y (Fin.last m))^2 := by linarith only [hGl]
  have h4 : (∑ i : Fin m, (y i.succ)^2) = (∑ i : Fin (m+1), (y i)^2)-(y 0)^2 := by linarith only [hG]
  rw [Finset.sum_add_distrib,h1,h2,h3,h4]
  ring

theorem sum_path_pair_cube_le {m : ℕ} (y : Fin (m+1) → ℝ) :
    (∑ j : Fin m, (|y j.castSucc|+|y j.succ|)^3) ≤ 8*∑ i, |y i|^3 := by
  let f (i : Fin (m+1)) := |y i|^3
  have hF : (∑ i : Fin m, f i.succ) ≤ ∑ i : Fin (m+1), f i := by
    rw [Fin.sum_univ_succ f]
    exact le_add_of_nonneg_left (by unfold f; positivity)
  have hFl : (∑ i : Fin m, f i.castSucc) ≤ ∑ i : Fin (m+1), f i := by
    rw [Fin.sum_univ_castSucc f]
    exact le_add_of_nonneg_right (by unfold f; positivity)
  refine (Finset.sum_le_sum (fun j _ ↦ add_cube_le_four_mul_sum_cube (abs_nonneg (y j.castSucc))
    (abs_nonneg (y j.succ)))).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  change 4*((∑ i : Fin m, f i.castSucc)+(∑ i : Fin m, f i.succ))≤8*∑ i, f i
  have h := mul_le_mul_of_nonneg_left (add_le_add hFl hF) (by norm_num : (0 : ℝ)≤4)
  exact h.trans_eq (by ring)

/-- The derivative along the constant direction is the linear term
(2(1-s)sum y/3), with cubic errors and a bounded endpoint error. -/
theorem abs_sum_openPathEdgeScore_sub_linear_le {m : ℕ}
    (q : Fin (m+2) → ℝ) (s D : ℝ) (y : Fin (m+1) → ℝ)
    (hq : ∀ b, 0≤q b) (hq' : ∀ b, q b≤1) (hs : 0≤s) (hs' : s≤1)
    (hInt : ∀ b, b≠Fin.last (m+1) → q b=s) (hy : ∀ i, |y i|≤D) :
    |(∑ e, openPathEdgeScore q y e) - (2*(1-s)/3)*(∑ e, y e)| ≤
      8*Real.exp D+2*D+2*D^2+(8*pathTaylorConstant D)*∑ e, |y e|^3 := by
  let a := (1-s)/3
  let b := (1+s)/18
  let A := Real.exp (y 0)*ratioEnergySlope (q 0) (openPathVertexRatio y 0)
  let B := Real.exp (-y (Fin.last m))*ratioEnergySlope (q (Fin.last (m+1)))
    (openPathVertexRatio y (Fin.last (m+1)))
  let P (j : Fin m) := a*(y j.castSucc+y j.succ)+b*((y j.succ)^2-(y j.castSucc)^2)
  let E (j : Fin m) := pathInteriorDirectionalDerivative s (y j.castSucc) (y j.succ)-P j
  let S := ∑ e, y e
  have hD : 0 ≤ D := (abs_nonneg _).trans (hy 0)
  have hA : |A|≤4*Real.exp D := by
    unfold A
    rw [abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans (hy 0)))
      (abs_ratioEnergySlope_le_four (hq 0) (hq' 0) (one_le_openPathVertexRatio y 0))
      (abs_nonneg _) (Real.exp_nonneg _)).trans_eq (mul_comm _ _)
  have hB : |B|≤4*Real.exp D := by
    unfold B
    rw [abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_mul (Real.exp_le_exp.mpr ((neg_le_abs _).trans (hy (Fin.last m))))
      (abs_ratioEnergySlope_le_four (hq _) (hq' _) (one_le_openPathVertexRatio y _))
      (abs_nonneg _) (Real.exp_nonneg _)).trans_eq (mul_comm _ _)
  have ha : |a|≤1 := by
    unfold a
    rw [abs_of_nonneg (by linarith only [hs'])]
    linarith only [hs]
  have hb : |b|≤1 := by
    unfold b
    rw [abs_of_nonneg (by linarith only [hs])]
    linarith only [hs']
  have hL : |a*(y 0+y (Fin.last m))|≤2*D := by
    rw [abs_mul]
    have h := (abs_add_le ..).trans (add_le_add (hy 0) (hy (Fin.last m)))
    exact (mul_le_mul ha h (abs_nonneg _) (by norm_num : (0 : ℝ)≤1)).trans_eq (by ring)
  have hQ : |b*((y (Fin.last m))^2-(y 0)^2)|≤2*D^2 := by
    rw [abs_mul]
    have hs0 (i : Fin (m+1)) : (y i)^2≤D^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hy i) _
    have h := (abs_sub ((y (Fin.last m))^2) ((y 0)^2)).trans (by
      rw [abs_of_nonneg (sq_nonneg _),abs_of_nonneg (sq_nonneg _)]
      linarith only [hs0 0,hs0 (Fin.last m)] : |(y (Fin.last m))^2|+|(y 0)^2|≤2*D^2)
    exact (mul_le_mul hb h (abs_nonneg _) (by norm_num : (0 : ℝ)≤1)).trans_eq (by ring)
  have hE : |∑ j : Fin m, E j|≤(8*pathTaylorConstant D)*∑ e, |y e|^3 := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun j _ ↦
      pathInteriorDirectionalDerivative_quadratic_on_cube s (y j.castSucc) (y j.succ) D hs hs'
        (hy j.castSucc) (hy j.succ)).trans ?_)
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (sum_path_pair_cube_le y) (pathTaylorConstant_nonneg D)).trans_eq (by ring)
  have hT : (∑ j : Fin m, P j) = 2*a*S-a*(y 0+y (Fin.last m))+b*((y (Fin.last m))^2-(y 0)^2) :=
    sum_path_pairTaylor y a b
  have hDecomp : (∑ e, openPathEdgeScore q y e) - (2*(1-s)/3)*S =
      (A-B)-a*(y 0+y (Fin.last m))+b*((y (Fin.last m))^2-(y 0)^2)+(∑ j : Fin m, E j) := by
    rw [sum_openPathEdgeScore_eq_interior q s y hInt]
    unfold E
    rw [Finset.sum_sub_distrib,hT]
    unfold A B a
    ring
  rw [hDecomp]
  have h1 := (abs_sub A B).trans (add_le_add hA hB)
  have h2 := (abs_sub (A-B) (a*(y 0+y (Fin.last m)))).trans (add_le_add h1 hL)
  have h3 := (abs_add_le ((A-B)-a*(y 0+y (Fin.last m))) (b*((y (Fin.last m))^2-(y 0)^2))).trans
    (add_le_add h2 hQ)
  exact (abs_add_le ..).trans ((add_le_add h3 hE).trans_eq (by ring))

end NHBandPoisson
