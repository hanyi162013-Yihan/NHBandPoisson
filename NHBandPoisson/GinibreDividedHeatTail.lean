module

public import NHBandPoisson.GinibreCauchyVandermonde
public import NHBandPoisson.GinibreDeterminantUniformDifference
public import NHBandPoisson.GinibreWrappedHermiteTail

/-! The error from the nonzero Gaussian lifts remains exponentially
small after factoring out the angular Vandermonde. -/

@[expose] public noncomputable section

open Matrix Metric
open scoped BigOperators

namespace NHBandPoisson

def ginibreHeatCauchyRadius (k : ℕ) : ℝ := 1/((k:ℝ)+2)

def ginibreHeatChartRadius (k : ℕ) : ℝ := ginibreHeatCauchyRadius k / 2

theorem ginibreHeatCauchyRadius_pos (k : ℕ) : 0<ginibreHeatCauchyRadius k := by
  unfold ginibreHeatCauchyRadius
  positivity

theorem ginibreHeatCauchyRadius_le_half (k : ℕ) : ginibreHeatCauchyRadius k≤1/2 := by
  unfold ginibreHeatCauchyRadius
  apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
  exact le_add_of_nonneg_left (by positivity)

theorem ginibreHeatChartRadius_pos (k : ℕ) : 0<ginibreHeatChartRadius k :=
  half_pos (ginibreHeatCauchyRadius_pos k)

theorem ginibreHeatChartRadius_lt (k : ℕ) : ginibreHeatChartRadius k < ginibreHeatCauchyRadius k :=
  half_lt_self (ginibreHeatCauchyRadius_pos k)

theorem ginibreHeatCauchyRadius_rank_sq_le (k : ℕ) :
    (k:ℝ)*(ginibreHeatCauchyRadius k)^2 ≤ 1 := by
  have h := ginibreHeatCauchyRadius_pos k
  have h₁ := ginibreHeatCauchyRadius_le_half k
  have h₂ : (k:ℝ)*ginibreHeatCauchyRadius k ≤ 1 := by
    unfold ginibreHeatCauchyRadius
    rw [← mul_div_assoc, mul_one]
    exact (div_le_one (by positivity)).mpr (by linarith)
  rw [pow_two,← mul_assoc]
  exact (mul_le_mul h₂ (show ginibreHeatCauchyRadius k≤1 by linarith) h.le (by norm_num)).trans_eq
    (one_mul 1)

def ginibreHeatHolomorphicHead (m : ℕ) (t c : ℝ) (z : ℂ) : ℂ :=
  (Real.sqrt t:ℂ)^m * ginibreWrappedHermiteLift m t c 0 z

def ginibreHeatHolomorphicTail (m : ℕ) (t c : ℝ) (z : ℂ) : ℂ :=
  (Real.sqrt t:ℂ)^m * ginibreWrappedHermiteTail m t c z

def ginibreHeatHolomorphicColumn (m : ℕ) (t c : ℝ) (z : ℂ) : ℂ :=
  ginibreHeatHolomorphicHead m t c z + ginibreHeatHolomorphicTail m t c z

theorem ginibreHeatHolomorphicColumn_eq_scaled (m : ℕ) (t c : ℝ) (z : ℂ) :
    ginibreHeatHolomorphicColumn m t c z =
      (Real.sqrt t:ℂ)^m * ginibreWrappedHermiteColumn m t c z := by
  simp [ginibreHeatHolomorphicColumn,ginibreHeatHolomorphicHead,ginibreHeatHolomorphicTail,
    ginibreWrappedHermiteColumn,mul_add]

theorem exists_ginibreHeatHolomorphic_bounds (m : ℕ) (c : ℝ) :
    ∃ C : ℝ, 0<C ∧
      (∀ (t R : ℝ) (z : ℂ), 0<t → t≤1 → R≤1 → ‖z‖≤R →
        ‖ginibreHeatHolomorphicHead m t c z‖ ≤ C*Real.exp (R^2/(2*t))) ∧
      (∀ (t : ℝ) (z : ℂ), 0<t → t≤1 → ‖z‖≤1 →
        ‖ginibreHeatHolomorphicTail m t c z‖ ≤ C*Real.exp (-2/t)) := by
  obtain ⟨C₀,h₀,H,_⟩ := exists_ginibreWrappedHermiteLift_bounds m c
  obtain ⟨C₁,h₁,T⟩ := exists_norm_ginibreWrappedHermiteTail_le m c
  have hPow (t : ℝ) (ht : 0<t) :
      (Real.sqrt t)^m*(Real.sqrt t)⁻¹^m=1 := by
    rw [← mul_pow,mul_inv_cancel₀ (Real.sqrt_pos.mpr ht).ne',one_pow]
  refine ⟨C₀+C₁,by positivity,?_,?_⟩
  · intro t R z ht ht1 hR hz
    unfold ginibreHeatHolomorphicHead
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ (Real.sqrt t)^m*(C₀*(Real.sqrt t)⁻¹^m*Real.exp (R^2/(2*t))) :=
        mul_le_mul_of_nonneg_left (H t R z ht ht1 hR hz) (by positivity)
      _ = C₀*Real.exp (R^2/(2*t)) := by
        rw [show (Real.sqrt t)^m*(C₀*(Real.sqrt t)⁻¹^m*Real.exp (R^2/(2*t))) =
            C₀*((Real.sqrt t)^m*(Real.sqrt t)⁻¹^m)*Real.exp (R^2/(2*t)) by ring,hPow t ht,mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
  · intro t z ht ht1 hz
    unfold ginibreHeatHolomorphicTail
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ (Real.sqrt t)^m*(C₁*(Real.sqrt t)⁻¹^m*Real.exp (-2/t)) :=
        mul_le_mul_of_nonneg_left (T t z ht ht1 hz) (by positivity)
      _ = C₁*Real.exp (-2/t) := by
        rw [show (Real.sqrt t)^m*(C₁*(Real.sqrt t)⁻¹^m*Real.exp (-2/t)) =
            C₁*((Real.sqrt t)^m*(Real.sqrt t)⁻¹^m)*Real.exp (-2/t) by ring,hPow t ht,mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)

set_option maxHeartbeats 700000 in
theorem exists_norm_ginibreDividedHeatTail_le (k : ℕ) (c : ℝ) :
    ∃ C : ℝ, 0<C ∧ ∀ (t : ℝ) (a : Fin k → ℂ), 0<t → t≤1 →
      (∀ i, ‖a i‖≤ginibreHeatChartRadius k) →
        ‖(Matrix.of fun i j : Fin k ↦ ginibreHeatHolomorphicColumn i.val t c (a j)).det -
          (Matrix.of fun i j : Fin k ↦ ginibreHeatHolomorphicHead i.val t c (a j)).det‖ ≤
          C*Real.exp (-1/t)*‖(Matrix.vandermonde a).det‖ := by
  let R := ginibreHeatCauchyRadius k
  let r := ginibreHeatChartRadius k
  have hR0 : 0<R := ginibreHeatCauchyRadius_pos k
  have hr0 : 0≤r := (ginibreHeatChartRadius_pos k).le
  have hrR : r<R := ginibreHeatChartRadius_lt k
  have hR1 : R<1 := lt_of_le_of_lt (ginibreHeatCauchyRadius_le_half k) (by norm_num)
  choose d hd hHead hTail using
    (fun i : Fin k ↦ exists_ginibreHeatHolomorphic_bounds i.val c)
  let e (j : Fin k) := R*(R-r)⁻¹^(j.val+1)
  have he (j : Fin k) : 0≤e j := by dsimp [e]; positivity
  let D := 1+(∑ i : Fin k,d i)
  let E := 1+(∑ j : Fin k,e j)
  have hD : 0<D := by
    have h := Finset.sum_nonneg (s:=Finset.univ) (fun i _ ↦ (hd i).le)
    dsimp [D]
    linarith
  have hE : 0<E := by
    have h := Finset.sum_nonneg (s:=Finset.univ) (fun i _ ↦ he i)
    dsimp [E]
    linarith
  have hdD (i : Fin k) : d i≤D := by
    have h := Finset.single_le_sum (s:=Finset.univ) (fun j _ ↦ (hd j).le) (Finset.mem_univ i)
    dsimp [D]
    linarith
  have heE (j : Fin k) : e j≤E := by
    have h := Finset.single_le_sum (s:=Finset.univ) (fun j _ ↦ he j) (Finset.mem_univ j)
    dsimp [E]
    linarith
  let M := D*E
  have hM : 0<M := mul_pos hD hE
  let P := 1+2*M
  have hP : 1≤P := by dsimp [P]; linarith
  refine ⟨1+(k.factorial:ℝ)*(k:ℝ)*M*P^k,by positivity,?_⟩
  intro t a ht ht1 ha
  let f (i : Fin k) := ginibreHeatHolomorphicHead i.val t c
  let g (i : Fin k) := ginibreHeatHolomorphicTail i.val t c
  let A := ginibreCauchyVandermondeCoefficients R a (fun i z ↦ f i z+g i z)
  let B := ginibreCauchyVandermondeCoefficients R a f
  let T := ginibreCauchyVandermondeCoefficients R a g
  let u := Real.exp (R^2/(2*t))
  let v := Real.exp (-2/t)
  have hu : 1≤u := Real.one_le_exp (by positivity)
  have hv : 0≤v := Real.exp_nonneg _
  have hvu : v≤u := (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) ht.le)).trans hu
  have hConst (i : Fin k) : DifferentiableOn ℂ
      (fun _ : ℂ ↦ (Real.sqrt t:ℂ)^i.val) (closedBall 0 R) := by fun_prop
  have hf (i : Fin k) : DifferentiableOn ℂ (f i) (closedBall 0 R) :=
    (hConst i).mul (differentiable_ginibreWrappedHermiteLift i.val t c 0).differentiableOn
  have hg (i : Fin k) : DifferentiableOn ℂ (g i) (closedBall 0 R) :=
    (hConst i).mul ((differentiableOn_ginibreWrappedHermiteTail i.val t c ht ht1).mono
      (closedBall_subset_ball hR1))
  have hB (i j : Fin k) : ‖B i j‖≤M*u := by
    have h := norm_ginibreCauchyVandermondeCoefficients_entry_le R r (d i*u) a f i j
      hr0 hrR ha (fun z hz ↦ hHead i t R z ht ht1 hR1.le (mem_sphere_zero_iff_norm.mp hz).le)
    calc
      _ ≤ e j*(d i*u) := by simpa only [e,mul_assoc] using h
      _ ≤ E*(D*u) := mul_le_mul (heE j)
        (mul_le_mul_of_nonneg_right (hdD i) (Real.exp_nonneg _)) (mul_nonneg (hd i).le (Real.exp_nonneg _)) hE.le
      _ = _ := by dsimp [M]; ring
  have hT (i j : Fin k) : ‖T i j‖≤M*v := by
    have h := norm_ginibreCauchyVandermondeCoefficients_entry_le R r (d i*v) a g i j
      hr0 hrR ha (fun z hz ↦ hTail i t z ht ht1
        ((mem_sphere_zero_iff_norm.mp hz).le.trans hR1.le))
    calc
      _ ≤ e j*(d i*v) := by simpa only [e,mul_assoc] using h
      _ ≤ E*(D*v) := mul_le_mul (heE j)
        (mul_le_mul_of_nonneg_right (hdD i) hv) (mul_nonneg (hd i).le hv) hE.le
      _ = _ := by dsimp [M]; ring
  have hAT : A=B+T := ginibreCauchyVandermondeCoefficients_add R r a f g hr0 hrR ha
    (fun i ↦ (hf i).continuousOn.mono sphere_subset_closedBall)
    (fun i ↦ (hg i).continuousOn.mono sphere_subset_closedBall)
  have hA (i j : Fin k) : ‖A i j‖≤P*u := by
    rw [hAT,Matrix.add_apply]
    refine (norm_add_le _ _).trans ((add_le_add (hB i j) (hT i j)).trans ?_)
    have h := mul_le_mul_of_nonneg_left hvu hM.le
    dsimp [P]
    nlinarith [mul_nonneg (show 0≤u by linarith) (show 0≤M by linarith)]
  have hB' (i j : Fin k) : ‖B i j‖≤P*u :=
    (hB i j).trans (mul_le_mul_of_nonneg_right (by dsimp [P]; linarith) (Real.exp_nonneg _))
  have hDiff (i j : Fin k) : ‖A i j-B i j‖≤M*v := by
    rw [hAT,Matrix.add_apply,add_sub_cancel_left]
    exact hT i j
  have hDet := norm_det_sub_det_le_of_entries A B (P*u) (M*v)
    (one_le_mul_of_one_le_of_one_le hP hu) (mul_nonneg hM.le hv) hA hB' hDiff
  simp only [Fintype.card_fin] at hDet
  have hc : v*u^k≤Real.exp (-1/t) := by
    dsimp [u,v]
    rw [← Real.exp_nat_mul,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hRk : (k:ℝ)*R^2≤1 := ginibreHeatCauchyRadius_rank_sq_le k
    apply (le_div_iff₀ ht).mpr
    field_simp
    nlinarith
  have hDet' : ‖A.det-B.det‖≤(1+(k.factorial:ℝ)*(k:ℝ)*M*P^k)*Real.exp (-1/t) := by
    refine hDet.trans ?_
    rw [mul_pow]
    have hC : 0≤(k.factorial:ℝ)*(k:ℝ)*M*P^k := by positivity
    calc
      _ = ((k.factorial:ℝ)*(k:ℝ)*M*P^k)*(v*u^k) := by ring
      _ ≤ _ := mul_le_mul (by linarith) hc (by positivity) (by positivity)
  rw [show (Matrix.of fun i j : Fin k ↦ ginibreHeatHolomorphicColumn i.val t c (a j)).det =
      A.det*(Matrix.vandermonde a).det from
    ginibreCauchyVandermondeCoefficients_det R r a (fun i z ↦ f i z+g i z) hr0 hrR ha
      (fun i ↦ (hf i).add (hg i)),
    ginibreCauchyVandermondeCoefficients_det R r a f hr0 hrR ha hf,
    ← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right hDet' (norm_nonneg _)

end NHBandPoisson
