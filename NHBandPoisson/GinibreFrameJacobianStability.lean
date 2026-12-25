module

public import NHBandPoisson.GinibreFramePrefixWeightDiagonal
public import NHBandPoisson.CenteredExponentialFifthMoment

/-! Size and centered linear variation of the row closure Jacobian. -/

@[expose] public noncomputable section

namespace NHBandPoisson

variable {k n : ℕ}
local notation "I" => Fin k
local notation "J" => Fin (n+1)

def ginibreFrameSiteMean (x : J → ℝ) : ℝ := (∑ i, x i)/(n+1:ℝ)

private theorem ginibreFrameSiteMean_const (x : ℝ) : ginibreFrameSiteMean (n:=n) (fun _ ↦ x)=x := by
  unfold ginibreFrameSiteMean
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  exact mul_div_cancel_left₀ _ (by positivity)

private theorem ginibreFrameSiteMean_mono {x y : J → ℝ} (h : ∀ i, x i≤y i) :
    ginibreFrameSiteMean x≤ginibreFrameSiteMean y :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ h i) (by positivity)

private theorem abs_ginibreFrameSiteMean_le {x : J → ℝ} {b : ℝ} (h : ∀ i, |x i|≤b) :
    |ginibreFrameSiteMean x|≤b := by
  rw [ginibreFrameSiteMean,abs_div,abs_of_pos (by positivity : 0<(n+1:ℝ))]
  refine (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [← ginibreFrameSiteMean_const (n:=n) b]
  exact ginibreFrameSiteMean_mono h

private theorem ginibreFrameSiteMean_add (x y : J → ℝ) :
    ginibreFrameSiteMean (fun i ↦ x i+y i)=ginibreFrameSiteMean x+ginibreFrameSiteMean y := by
  rw [ginibreFrameSiteMean,Finset.sum_add_distrib,add_div]
  rfl

private theorem ginibreFrameSiteMean_sub (x y : J → ℝ) :
    ginibreFrameSiteMean (fun i ↦ x i-y i)=ginibreFrameSiteMean x-ginibreFrameSiteMean y := by
  rw [ginibreFrameSiteMean,Finset.sum_sub_distrib,sub_div]
  rfl

private theorem abs_log_ginibreFrameSiteMean_exp_le {u : J → ℝ} {a : ℝ} (hu : ∀ i, |u i|≤a) :
    |Real.log (ginibreFrameSiteMean (fun i ↦ Real.exp (u i)))|≤a := by
  let m := ginibreFrameSiteMean (fun i ↦ Real.exp (u i))
  have lower : Real.exp (-a)≤m := by
    rw [← ginibreFrameSiteMean_const (n:=n) (Real.exp (-a))]
    exact ginibreFrameSiteMean_mono fun i ↦ Real.exp_le_exp.mpr (abs_le.mp (hu i)).1
  have upper : m≤Real.exp a := by
    rw [← ginibreFrameSiteMean_const (n:=n) (Real.exp a)]
    exact ginibreFrameSiteMean_mono fun i ↦ Real.exp_le_exp.mpr (abs_le.mp (hu i)).2
  apply abs_le.mpr
  constructor
  · simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (-a)) lower
  · simpa only [Real.log_exp] using Real.log_le_log ((Real.exp_pos (-a)).trans_le lower) upper

private theorem abs_log_ginibreFrameSiteMean_exp_sub_mean_le {u : J → ℝ} {a : ℝ}
    (ha : 0≤a) (ha' : a≤1/4) (hu : ∀ i, |u i|≤a) :
    |Real.log (ginibreFrameSiteMean (fun i ↦ Real.exp (u i)))-ginibreFrameSiteMean u|≤5*a^2 := by
  let m := ginibreFrameSiteMean (fun i ↦ Real.exp (u i))
  let b := ginibreFrameSiteMean u
  have hE : |m-1-b|≤a^2 := by
    change |ginibreFrameSiteMean (fun i ↦ Real.exp (u i))-1-ginibreFrameSiteMean u|≤_
    rw [← ginibreFrameSiteMean_const (n:=n) (1:ℝ),← ginibreFrameSiteMean_sub,← ginibreFrameSiteMean_sub]
    apply abs_ginibreFrameSiteMean_le
    intro i
    exact (Real.abs_exp_sub_one_sub_id_le ((hu i).trans (ha'.trans (by norm_num)))).trans
      (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu i) 2)
  have hb : |b|≤a := abs_ginibreFrameSiteMean_le hu
  have hx : |m-1|≤(5/4)*a := by
    rw [show m-1=(m-1-b)+b by ring]
    refine (abs_add_le _ _).trans ((add_le_add hE hb).trans ?_)
    nlinarith [mul_nonneg ha (show 0≤(1/4:ℝ)-a by linarith)]
  have hx' : |1-m|≤1/2 := by
    rw [abs_sub_comm]
    exact hx.trans (by linarith)
  have hL := abs_log_one_sub_add_le_two_sq hx'
  rw [show 1-(1-m)=m by ring,show Real.log m+(1-m)=Real.log m-(m-1) by ring] at hL
  change |Real.log m-b|≤_
  rw [show Real.log m-b=(Real.log m-(m-1))+(m-1-b) by ring]
  refine (abs_add_le _ _).trans ((add_le_add hL hE).trans ?_)
  have hs := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hs
  nlinarith only [hs]

def ginibreFrameRowJacobian (u : J → I → ℝ) : ℝ :=
  (∏ j, (ginibreFrameSiteMean (fun i ↦ Real.exp (u i j)))^2)⁻¹

theorem log_ginibreFrameRowJacobian (u : J → I → ℝ) :
    Real.log (ginibreFrameRowJacobian u) =
      -2*∑ j, Real.log (ginibreFrameSiteMean (fun i ↦ Real.exp (u i j))) := by
  have hPos (j : I) : 0< ginibreFrameSiteMean (fun i ↦ Real.exp (u i j)) :=
    div_pos (Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty) (by positivity)
  rw [ginibreFrameRowJacobian,Real.log_inv,Real.log_prod (fun j _ ↦ (pow_pos (hPos j) _).ne')]
  simp_rw [Real.log_pow,Nat.cast_ofNat,← Finset.mul_sum,neg_mul]

theorem abs_log_ginibreFrameRowJacobian_le (u : J → I → ℝ) {a : ℝ}
    (hu : ∀ i j, |u i j|≤a) :
    |Real.log (ginibreFrameRowJacobian u)|≤2*(k:ℝ)*a := by
  rw [log_ginibreFrameRowJacobian,abs_mul,show |(-2:ℝ)|=2 by norm_num,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ∑ j, |Real.log (ginibreFrameSiteMean (fun i ↦ Real.exp (u i j)))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : I, a := Finset.sum_le_sum fun j _ ↦
      abs_log_ginibreFrameSiteMean_exp_le (fun i ↦ hu i j)
    _ = _ := by simp [nsmul_eq_mul]

theorem abs_log_ginibreFrameRowJacobian_sub_linear_le (u : J → I → ℝ) {a : ℝ}
    (ha : 0≤a) (ha' : a≤1/4) (hu : ∀ i j, |u i j|≤a) :
    |Real.log (ginibreFrameRowJacobian u) - (-2*(∑ j, ginibreFrameSiteMean (fun i ↦ u i j)))|≤
      10*(k:ℝ)*a^2 := by
  rw [log_ginibreFrameRowJacobian,← mul_sub,← Finset.sum_sub_distrib,abs_mul,show |(-2:ℝ)|=2 by norm_num]
  have h :
      |∑ j, (Real.log (ginibreFrameSiteMean (fun i ↦ Real.exp (u i j)))-
        ginibreFrameSiteMean (fun i ↦ u i j))| ≤ ∑ _j : I, 5*a^2 :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
      abs_log_ginibreFrameSiteMean_exp_sub_mean_le ha ha' (fun i ↦ hu i j))
  calc
    _ ≤ 2*(∑ _j : I, 5*a^2) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by simp [nsmul_eq_mul]; ring

open MeasureTheory Matrix

theorem volume_map_ginibreFrameMeanLinear_exp (E : J → Matrix I I ℂ) (u : J → I → ℝ)
    (hTri : ∀ i, (E i).IsLowerTriangular)
    (hDiag : ∀ i j, E i j j=Complex.ofReal (Real.exp (u i j))) :
    (volume : Measure (I → ℂ)).map (ginibreFrameMeanLinear E) =
      ENNReal.ofReal (ginibreFrameRowJacobian u) • volume := by
  rw [volume_map_ginibreFrameMeanLinear E (fun i j ↦ Real.exp (u i j)) hTri hDiag
    (fun _ _ ↦ Real.exp_pos _)]
  rfl

end NHBandPoisson
