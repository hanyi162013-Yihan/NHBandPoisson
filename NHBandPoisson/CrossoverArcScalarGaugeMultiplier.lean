module

public import NHBandPoisson.CrossoverArcSpatialGauge
public import NHBandPoisson.CrossoverArcOrdinarySourceMultiplier

/-! The scalar ordinary determinant logarithm and the spatial pin
produce the short-arc gauge and its quadratic remainder. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "K" => Matrix (Fin 1) (Fin 1) ℂ

def crossoverArcScalarOrdinarySource (κ a : J→ℂ) (i : J) : K :=
  crossoverRankOneScalarMatrix (κ i*(‖a i‖^2:ℝ))

def crossoverArcScalarOrdinaryLog (n : ℕ) (t : ℝ) (κ a : J→ℂ) : ℂ :=
  (n:ℂ)*∑ i : J,ginibreAffineDetLog ((t:ℂ) • crossoverArcScalarOrdinarySource κ a i)

def crossoverArcScalarOrdinaryLogError (n : ℕ) (t : ℝ) (κ a : J→ℂ) : ℝ :=
  2*(n:ℝ)*∑ i : J,ginibreComplexFrobeniusSq ((t:ℂ) • crossoverArcScalarOrdinarySource κ a i) +
    (n:ℝ)*t*(∑ i : J,‖κ i-1‖*‖a i‖^2)+
    |(n:ℝ)*t-(l+1:ℝ)⁻¹| * (∑ i : J,‖a i‖^2)

theorem exp_crossoverArcScalarOrdinaryLog (n : ℕ) (t : ℝ) (κ a : J→ℂ)
    (hQ : ∀ i,‖(t:ℂ) • crossoverArcScalarOrdinarySource κ a i‖≤1/2) :
    Complex.exp (crossoverArcScalarOrdinaryLog n t κ a)=
      ∏ i : J,(1+(t:ℂ)*κ i*(‖a i‖^2:ℝ))^n := by
  unfold crossoverArcScalarOrdinaryLog
  rw [Finset.mul_sum,Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [Complex.exp_nat_mul,(exp_and_norm_ginibreAffineDetLog _ (hQ i)).1,Matrix.det_fin_one]
  simp [crossoverArcScalarOrdinarySource,crossoverRankOneScalarMatrix,Matrix.smul_apply,mul_assoc]

theorem norm_crossoverArcScalarOrdinaryLog_sub_mean_le (n : ℕ) {t : ℝ} (ht : 0≤t)
    (κ a : J→ℂ) (hQ : ∀ i,‖(t:ℂ) • crossoverArcScalarOrdinarySource κ a i‖≤1/2) :
    ‖crossoverArcScalarOrdinaryLog n t κ a-(((∑ i : J,‖a i‖^2)/(l+1:ℝ):ℝ):ℂ)‖≤
      crossoverArcScalarOrdinaryLogError n t κ a := by
  let Q := crossoverArcScalarOrdinarySource κ a
  let U (i : J) := ‖a i‖^2
  let r : ℝ := (l+1:ℝ)⁻¹
  have hTrace (i : J) : (Q i).trace=κ i*(U i:ℂ) := by
    simp [Q,U,crossoverArcScalarOrdinarySource,crossoverRankOneScalarMatrix,Matrix.trace_smul,
      Matrix.trace_one]
  have hLog := norm_crossoverArcOrdinarySourceLog_sub_trace_le n n ht Q (fun _ ↦ 0) hQ
  simp only [sub_self,sub_zero,abs_zero,zero_mul,add_zero] at hLog
  unfold crossoverArcOrdinarySourceLog at hLog
  simp only [Finset.sum_const_zero,mul_zero,sub_zero] at hLog
  change ‖crossoverArcScalarOrdinaryLog n t κ a-(n:ℂ)*(t:ℂ)*∑ i : J,(Q i).trace‖≤_ at hLog
  have hEq : (n:ℂ)*(t:ℂ)*(∑ i : J,(Q i).trace)-(((∑ i : J,‖a i‖^2)/(l+1:ℝ):ℝ):ℂ)=
      (n:ℂ)*(t:ℂ)*(∑ i : J,(κ i-1)*(U i:ℂ))+
        (((n:ℝ)*t-r:ℝ):ℂ)*∑ i : J,(U i:ℂ) := by
    simp only [hTrace,sub_mul,one_mul,Finset.sum_sub_distrib,Complex.ofReal_sub,Complex.ofReal_mul,
      Complex.ofReal_natCast,Complex.ofReal_div,Complex.ofReal_sum]
    rw [div_eq_mul_inv]
    unfold r U
    rw [Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one]
    ring
  have hTraceBound : ‖(n:ℂ)*(t:ℂ)*(∑ i : J,(Q i).trace)-
      (((∑ i : J,‖a i‖^2)/(l+1:ℝ):ℝ):ℂ)‖≤
      (n:ℝ)*t*(∑ i : J,‖κ i-1‖*‖a i‖^2)+
        |(n:ℝ)*t-r| * (∑ i : J,‖a i‖^2) := by
    rw [hEq]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg ht]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) (by positivity)
      simp [U]
    · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) (abs_nonneg _)
      simp [U]
  rw [show crossoverArcScalarOrdinaryLog n t κ a-(((∑ i : J,‖a i‖^2)/(l+1:ℝ):ℝ):ℂ)=
    (crossoverArcScalarOrdinaryLog n t κ a-(n:ℂ)*(t:ℂ)*∑ i : J,(Q i).trace)+
      (((n:ℂ)*(t:ℂ)*∑ i : J,(Q i).trace)-(((∑ i : J,‖a i‖^2)/(l+1:ℝ):ℝ):ℂ)) by ring]
  refine (norm_add_le _ _).trans ((add_le_add hLog hTraceBound).trans_eq ?_)
  unfold crossoverArcScalarOrdinaryLogError r
  ring

theorem crossoverArcScalarOrdinaryLogError_le
    (n W : ℕ) (hn : n≤W) {t : ℝ} (ht : 0≤t) (htW : (W:ℝ)*t*(l+1:ℝ)=1)
    (κ a : J→ℂ) {χ B : ℝ} (hχ : ∀ i,‖κ i-1‖≤χ) (hB : ∀ i,‖a i‖≤B) :
    crossoverArcScalarOrdinaryLogError n t κ a≤
      2*t*((1+χ)*B^2)^2+χ*B^2+((W:ℝ)-(n:ℝ))*t*(l+1:ℝ)*B^2 := by
  let L := (l+1:ℝ)
  have hL : 0<L := by dsimp only [L]; positivity
  have hχ₀ : 0≤χ := (norm_nonneg _).trans (hχ 0)
  have hB₂ (i : J) : ‖a i‖^2≤B^2 := pow_le_pow_left₀ (norm_nonneg _) (hB i) 2
  have hκ (i : J) : ‖κ i‖≤1+χ := by
    calc
      _ = ‖(κ i-1)+1‖ := by rw [sub_add_cancel]
      _ ≤ ‖κ i-1‖+‖(1:ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by simpa only [norm_one,add_comm χ] using add_le_add_left (hχ i) 1
  have hF (i : J) :
      ginibreComplexFrobeniusSq ((t:ℂ) • crossoverArcScalarOrdinarySource κ a i)≤
        (t*((1+χ)*B^2))^2 := by
    simp only [ginibreComplexFrobeniusSq,Fin.sum_univ_one,crossoverArcScalarOrdinarySource,
      crossoverRankOneScalarMatrix,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,
      norm_mul,norm_one,Complex.norm_real,Real.norm_of_nonneg ht,Real.norm_of_nonneg (sq_nonneg _)]
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul (hκ i) (hB₂ i) (sq_nonneg _) (by linarith : 0≤1+χ)) ht
    exact pow_le_pow_left₀ (by positivity) h 2
  have hSum (f : J→ℝ) (v : ℝ) (hf : ∀ i,f i≤v) : (∑ i : J,f i)≤L*v := by
    refine (Finset.sum_le_sum (fun i _ ↦ hf i)).trans_eq ?_
    simp [L,nsmul_eq_mul,Nat.cast_succ]
  have hnW : (n:ℝ)*t*L≤1 := by
    change (W:ℝ)*t*L=1 at htW
    rw [← htW]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) ht) hL.le
  have htW' : ((W:ℝ)*t)=L⁻¹ := by
    rw [← one_div]
    exact (eq_div_iff hL.ne').mpr htW
  have hN : |(n:ℝ)*t-L⁻¹|=((W:ℝ)-(n:ℝ))*t := by
    rw [← htW',← sub_mul,abs_mul,abs_of_nonneg ht,
      abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hn)),neg_sub]
  unfold crossoverArcScalarOrdinaryLogError
  change 2*(n:ℝ)*_ + (n:ℝ)*t*_ + |(n:ℝ)*t-L⁻¹| * _ ≤ _
  rw [hN]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine (mul_le_mul_of_nonneg_left (hSum _ _ hF) (by positivity)).trans ?_
    calc
      2*(n:ℝ)*(L*(t*((1+χ)*B^2))^2)=
          ((n:ℝ)*t*L)*(2*t*((1+χ)*B^2)^2) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hnW
  · have hχB (i : J) : ‖κ i-1‖*‖a i‖^2≤χ*B^2 :=
      mul_le_mul (hχ i) (hB₂ i) (sq_nonneg _) hχ₀
    refine (mul_le_mul_of_nonneg_left (hSum _ _ hχB) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) hnW
  · refine (mul_le_mul_of_nonneg_left (hSum _ _ hB₂)
      (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hn)) ht)).trans_eq ?_
    unfold L
    ring

theorem norm_crossoverArcScalar_gaugedLog_sub_quadratic_le
    (n W : ℕ) (A : Finset J) (a κ : J→ℂ) (w ε : ℂ) (s : J→ℝ) (hs : ∀ i,0<s i)
    {B δ : ℝ} (hε : (W:ℝ)*(l+1:ℝ)*‖ε‖^2=1) (hB : ∀ i,‖a i‖≤B)
    (hb : ∀ i,|logMassIncrements (Real.log ∘ s) i|≤δ) :
    let c (i : J) := a i+(if i∈A then w else 0)
    (∀ i,‖((‖ε‖^2:ℝ):ℂ) • crossoverArcScalarOrdinarySource κ c i‖≤1/2) →
    ‖crossoverArcScalarOrdinaryLog n (‖ε‖^2) κ c-
      (crossoverArcSpatialBlockPinAction W (fun i ↦ ε*a i) s:ℂ)-
      ((2*(w*conj ((∑ i∈A,a i)/(l+1:ℂ))).re:ℝ):ℂ)-
        ((((A.card:ℝ)/(l+1:ℝ))*‖w‖^2:ℝ):ℂ)‖≤
      crossoverArcScalarOrdinaryLogError n (‖ε‖^2) κ c+
        (Real.exp δ-Real.exp (-δ))*B^2 := by
  intro c hQ
  let x := crossoverArcScalarOrdinaryLog n (‖ε‖^2) κ c
  let y := (∑ i : J,‖c i‖^2)/(l+1:ℝ)
  let z := (∑ i : J,‖a i‖^2)/(l+1:ℝ)
  let p := crossoverArcSpatialBlockPinAction W (fun i ↦ ε*a i) s
  have he := crossoverArcSpatialMeanEnergy_add_indicator A a w
  change y-z=_ at he
  have hE := congrArg (fun r : ℝ ↦ (r:ℂ)) he
  simp only [Complex.ofReal_sub,Complex.ofReal_add] at hE
  have hA := abs_crossoverArcSpatialBlockPinAction_sub_mean_le_of_logIncrements W a ε s hs hε hB hb
  have hOrd := norm_crossoverArcScalarOrdinaryLog_sub_mean_le n (sq_nonneg _) κ c hQ
  have hP : ‖(p:ℂ)-(z:ℂ)‖≤(Real.exp δ-Real.exp (-δ))*B^2 := by
    simpa only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hA
  change ‖x-(p:ℂ)-_-_‖≤_
  have hRearrange : x-(p:ℂ)-
      ((2*(w*conj ((∑ i∈A,a i)/(l+1:ℂ))).re:ℝ):ℂ)-
        ((((A.card:ℝ)/(l+1:ℝ))*‖w‖^2:ℝ):ℂ)=
        (x-(y:ℂ))-((p:ℂ)-(z:ℂ)) := by
    linear_combination hE
  rw [hRearrange]
  exact (norm_sub_le _ _).trans (add_le_add hOrd hP)

end NHBandPoisson
