module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The source energy estimates for recentering the higher-rank flag
and comparing the pin and the test energy at rank one. -/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

namespace NHBandPoisson

private theorem sq_norm_add_complex (a z : ℂ) :
    ‖a+z‖^2=‖a‖^2+2*(conj a*z).re+‖z‖^2 := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.mul_re,Complex.add_re,
    Complex.add_im,Complex.conj_re,Complex.conj_im]
  ring

/-- The separated pin and test energies leave the microscopic
offset square after the linear term is removed. -/
theorem crossover_mixedPinTestEnergy (N : ℝ) (hN : 0<N) (a u : ℂ) :
    N*(‖a+((Real.sqrt N)⁻¹:ℝ)*u‖^2-‖a‖^2)-
        2*Real.sqrt N*(conj a*u).re=‖u‖^2 := by
  have hs : 0<Real.sqrt N := Real.sqrt_pos.mpr hN
  rw [sq_norm_add_complex,norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
  rw [show conj a*(((Real.sqrt N)⁻¹:ℝ)*u)=
      ((Real.sqrt N)⁻¹:ℝ)*(conj a*u) by ring,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  set s := Real.sqrt N
  have hSq : s^2=N := Real.sq_sqrt hN.le
  rw [← hSq]
  field_simp [hs.ne']
  ring

theorem abs_crossover_mixedPinTestEnergy_sub_le (N L S : ℝ) (hN : 0<N) (hL : 0≤L)
    (hScale : L/Real.sqrt N≤S) (a u : ℂ) (hu : ‖u‖≤Real.sqrt N) :
    L*|‖a+((Real.sqrt N)⁻¹:ℝ)*u‖^2-‖a‖^2|≤(2*‖a‖+1)*S*‖u‖ := by
  let s := Real.sqrt N
  have hs : 0<s := Real.sqrt_pos.mpr hN
  have hSq : s^2=N := Real.sq_sqrt hN.le
  let x := ‖a+(s⁻¹:ℝ)*u‖^2-‖a‖^2
  have hE : x=2*s⁻¹*(conj a*u).re+s⁻¹*(s⁻¹*‖u‖)*‖u‖ := by
    have h := crossover_mixedPinTestEnergy N hN a u
    change N*x-2*s*(conj a*u).re=‖u‖^2 at h
    rw [← hSq] at h
    field_simp [hs.ne']
    nlinarith only [h]
  have hRe : |(conj a*u).re|≤‖a‖*‖u‖ := by
    simpa only [norm_mul,Complex.norm_conj] using Complex.abs_re_le_norm (conj a*u)
  have hs₀ : 0≤s⁻¹ := inv_nonneg.mpr hs.le
  have hu₁ : s⁻¹*‖u‖≤1 := by
    exact (mul_le_mul_of_nonneg_left (show ‖u‖≤s from hu) hs₀).trans_eq (inv_mul_cancel₀ hs.ne')
  have hx : |x|≤(2*‖a‖+1)*s⁻¹*‖u‖ := by
    rw [hE]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (2*s⁻¹),abs_of_nonneg (by positivity : 0≤2*s⁻¹),
      abs_of_nonneg (by positivity : 0≤s⁻¹*(s⁻¹*‖u‖)*‖u‖)]
    calc
      _ ≤ (2*s⁻¹)*(‖a‖*‖u‖)+s⁻¹*1*‖u‖ := by
        exact add_le_add (mul_le_mul_of_nonneg_left hRe (by positivity))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu₁ hs₀) (norm_nonneg _))
      _ = _ := by ring
  change L*|x|≤_
  calc
    _ ≤ L*((2*‖a‖+1)*s⁻¹*‖u‖) := mul_le_mul_of_nonneg_left hx hL
    _ = (2*‖a‖+1)*(L/s)*‖u‖ := by rw [div_eq_mul_inv]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hScale (by positivity)) (norm_nonneg _)

def crossoverTraceZeroSourceEnergy {k : ℕ} (a : ℂ) (ε : ℝ) (d : Fin k → ℂ) : ℝ :=
  ∏ i, (‖a+(ε:ℂ)*d i‖^2)^((k:ℝ)⁻¹)

private theorem mean_sq_norm_shift_eq {k : ℕ} (hk : 0<k) (a : ℂ) (ε : ℝ)
    (d : Fin k → ℂ) (hd : (∑ i,d i)=0) :
    ((k:ℝ)⁻¹*∑ i,‖a+(ε:ℂ)*d i‖^2)=
      ‖a‖^2+ε^2*((k:ℝ)⁻¹*∑ i,‖d i‖^2) := by
  simp_rw [sq_norm_add_complex,norm_mul,Complex.norm_real,mul_pow,Real.norm_eq_abs,sq_abs,
    ← mul_assoc (conj a),Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hZ : (∑ i,(conj a*(ε:ℂ)*d i).re)=0 := by
    change (∑ i,Complex.reCLM (conj a*(ε:ℂ)*d i))=0
    rw [← map_sum,← Finset.mul_sum,hd,mul_zero,map_zero]
  rw [hZ,mul_zero,add_zero]
  have hk₀ : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  field_simp [hk₀]

theorem crossoverTraceZeroSourceEnergy_le {k : ℕ} (hk : 0<k) (a : ℂ) (ε : ℝ)
    (d : Fin k → ℂ) (hd : (∑ i,d i)=0) {R : ℝ} (hBd : ∀ i,‖d i‖≤R) :
    crossoverTraceZeroSourceEnergy a ε d ≤ ‖a‖^2+ε^2*R^2 := by
  have hk₀ : 0<(k:ℝ) := Nat.cast_pos.mpr hk
  have hWeights : (∑ _ : Fin k, (k:ℝ)⁻¹)=1 := by simp [nsmul_eq_mul,hk₀.ne']
  have hGM := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin k ↦ (k:ℝ)⁻¹) (fun i ↦ ‖a+(ε:ℂ)*d i‖^2)
    (fun _ _ ↦ inv_nonneg.mpr hk₀.le) hWeights (fun _ _ ↦ sq_nonneg _)
  have hMean : ((k:ℝ)⁻¹*∑ i,‖d i‖^2)≤R^2 := by
    calc
      _ ≤ (k:ℝ)⁻¹*∑ _ : Fin k,R^2 := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (hBd i) _) (inv_nonneg.mpr hk₀.le)
      _=R^2 := by simp [nsmul_eq_mul,hk₀.ne']
  unfold crossoverTraceZeroSourceEnergy
  refine hGM.trans ?_
  rw [← Finset.mul_sum,mean_sq_norm_shift_eq hk a ε d hd]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hMean (sq_nonneg _))

private theorem log_one_add_ge_sub_two_sq {t : ℝ} (ht : -(1/2:ℝ)≤t) :
    t-2*t^2≤Real.log (1+t) := by
  have hc : 0<1+t := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hc)
  rw [Real.log_inv] at h
  have h₀ : t-2*t^2≤1-(1+t)⁻¹ := by
    have hEq : 1-(1+t)⁻¹=t/(1+t) := by field_simp [hc.ne']; ring
    rw [hEq]
    apply (le_div_iff₀ hc).mpr
    nlinarith only [mul_nonneg (sq_nonneg t) (show 0≤1+2*t by linarith)]
  linarith only [h,h₀]

private theorem crossoverTraceZeroSourceEnergy_atOne_ge {k : ℕ} (hk : 0<k)
    {r : ℝ} (hr : 0≤r) (hr₀ : r≤1/8) (v : Fin k→ℂ) (hv : (∑ i,v i)=0)
    (hvNorm : ∀ i,‖v i‖≤r) :
    1-18*r^2≤crossoverTraceZeroSourceEnergy 1 1 v := by
  let t (i : Fin k) := 2*(v i).re+‖v i‖^2
  let w := (k:ℝ)⁻¹
  have hk₀ : 0<(k:ℝ) := Nat.cast_pos.mpr hk
  have hT (i : Fin k) : |t i|≤3*r := by
    unfold t
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg ‖v i‖),abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
    have hRe := (Complex.abs_re_le_norm _).trans (hvNorm i)
    have hSq := pow_le_pow_left₀ (norm_nonneg _) (hvNorm i) 2
    nlinarith only [hRe,hSq,mul_nonneg hr (show 0≤1-r by linarith)]
  have hPos (i : Fin k) : 0<1+t i := by
    have h := (abs_le.mp (hT i)).1
    linarith only [hr₀,h]
  have hEnergy : crossoverTraceZeroSourceEnergy 1 1 v =
      Real.exp (w*∑ i,Real.log (1+t i)) := by
    have hVal (i : Fin k) : ‖(1:ℂ)+(1:ℝ)*v i‖^2=1+t i := by
      simp only [Complex.ofReal_one,one_mul,sq_norm_add_complex,norm_one,one_pow,map_one,t,add_assoc]
    unfold crossoverTraceZeroSourceEnergy
    simp_rw [hVal,Real.rpow_def_of_pos (hPos _),Finset.mul_sum,Real.exp_sum,mul_comm w]
    rfl
  have ht (i : Fin k) : t i-18*r^2≤Real.log (1+t i) := by
    have hL : -(1/2:ℝ)≤t i := by linarith only [hr₀,(abs_le.mp (hT i)).1]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hT i) 2
    rw [sq_abs] at hsq
    linarith only [log_one_add_ge_sub_two_sq hL,hsq]
  have hSum : 0≤∑ i,t i := by
    unfold t
    rw [Finset.sum_add_distrib,← Finset.mul_sum]
    have hZ : (∑ i,(v i).re)=0 := by
      change (∑ i,Complex.reCLM (v i))=0
      rw [← map_sum,hv,map_zero]
    rw [hZ,mul_zero,zero_add]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hAvg : -18*r^2≤w*∑ i,Real.log (1+t i) := by
    have h := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin k))) (fun i _ ↦ ht i)
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    have hS := mul_le_mul_of_nonneg_left h (show 0≤w from inv_nonneg.mpr hk₀.le)
    rw [mul_sub,← mul_assoc,show w*(k:ℝ)=1 from inv_mul_cancel₀ hk₀.ne',one_mul] at hS
    linarith only [hS,mul_nonneg (show 0≤w from inv_nonneg.mpr hk₀.le) hSum]
  rw [hEnergy]
  exact (by linarith only [Real.add_one_le_exp (-18*r^2)] :
    1-18*r^2≤Real.exp (-18*r^2)).trans (Real.exp_le_exp.mpr hAvg)

set_option maxHeartbeats 1300000 in
theorem abs_crossoverTraceZeroSourceEnergy_sub_le {k : ℕ} (hk : 0<k) (a : ℂ)
    {ε R : ℝ} (hε : 0≤ε) (hR : 0≤R) (d : Fin k→ℂ)
    (hd : (∑ i,d i)=0) (hBd : ∀ i,‖d i‖≤R) :
    |crossoverTraceZeroSourceEnergy a ε d-‖a‖^2|≤64*(ε*R)^2 := by
  have hUpper := crossoverTraceZeroSourceEnergy_le hk a ε d hd hBd
  apply abs_le.mpr
  refine ⟨?_,by nlinarith only [hUpper,sq_nonneg (ε*R)]⟩
  by_cases hsmall : ‖a‖≤8*(ε*R)
  · have hQ := pow_le_pow_left₀ (norm_nonneg _) hsmall 2
    have hG : 0≤crossoverTraceZeroSourceEnergy a ε d :=
      Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (sq_nonneg _) _
    nlinarith only [hQ,hG]
  have hlarge : 8*(ε*R)<‖a‖ := lt_of_not_ge hsmall
  have ha : 0<‖a‖ := (by positivity : 0≤8*(ε*R)).trans_lt hlarge
  have ha₀ : a≠0 := norm_pos_iff.mp ha
  let r := ε*R/‖a‖
  let v (i : Fin k) := (ε:ℂ)/a*d i
  have hr : 0≤r := div_nonneg (mul_nonneg hε hR) ha.le
  have hr₀ : r≤1/8 := (div_le_iff₀ ha).mpr (by linarith only [hlarge])
  have hv : (∑ i,v i)=0 := by unfold v; rw [← Finset.mul_sum,hd,mul_zero]
  have hNorm (i : Fin k) : ‖v i‖≤r := by
    unfold v r
    rw [norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg hε,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hBd _) hε) ha.le
  have hMul (i : Fin k) : a+(ε:ℂ)*d i=a*(1+v i) := by
    unfold v
    field_simp [ha₀]
  have hRescale : crossoverTraceZeroSourceEnergy a ε d=
      ‖a‖^2*crossoverTraceZeroSourceEnergy 1 1 v := by
    simp only [crossoverTraceZeroSourceEnergy,hMul,norm_mul,mul_pow,Complex.ofReal_one,one_mul]
    simp_rw [Real.mul_rpow (sq_nonneg _) (sq_nonneg _)]
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      ← Real.rpow_mul_natCast (sq_nonneg _),inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'),Real.rpow_one]
  have hLow := mul_le_mul_of_nonneg_left (crossoverTraceZeroSourceEnergy_atOne_ge hk hr hr₀ v hv hNorm)
    (sq_nonneg ‖a‖)
  rw [← hRescale] at hLow
  have hMulSq : ‖a‖^2*r^2=(ε*R)^2 := by unfold r; field_simp [ha.ne']
  nlinarith only [hLow,hMulSq,sq_nonneg (ε*R)]

/-- For diagonal offsets the geometric energy is the rank-normalized
determinant modulus used in the higher-rank radial estimates. -/
theorem crossoverTraceZeroSourceEnergy_eq_det {k : ℕ} (a : ℂ) (ε : ℝ) (d : Fin k→ℂ) :
    crossoverTraceZeroSourceEnergy a ε d =
      ‖(Matrix.diagonal (fun i ↦ a+(ε:ℂ)*d i)).det‖^((2:ℝ)/(k:ℝ)) := by
  unfold crossoverTraceZeroSourceEnergy
  rw [Matrix.det_diagonal,norm_prod,div_eq_mul_inv]
  simp_rw [← Real.rpow_natCast_mul (norm_nonneg _) 2,Nat.cast_ofNat]
  exact Real.finsetProd_rpow _ _ (fun _ _ ↦ norm_nonneg _) _

end NHBandPoisson
