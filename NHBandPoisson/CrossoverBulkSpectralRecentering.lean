module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Trace-free recentering at a moving bulk pin changes the geometric
spectral parameter by only the square of the microscopic scale. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

private theorem norm_prod_one_add_sub_one_sub_sum_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (x : ι→ℂ) {t : ℝ} (ht : 0≤t) (ht₁ : t≤1) (hx : ∀ i∈s,‖x i‖≤t) :
    ‖(∏ i∈s, (1+x i))-1-(∑ i∈s,x i)‖≤(3:ℝ)^s.card*t^2 := by
  induction s using Finset.induction_on with
  | empty => simp [sq_nonneg]
  | insert a s ha ih =>
    let P := ∏ i∈s,(1+x i)
    let S := ∑ i∈s,x i
    have hxa : ‖x a‖≤t := hx a (Finset.mem_insert_self _ _)
    have hxs : ∀ i∈s,‖x i‖≤t := fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)
    have hsum : ‖S‖≤s.card*t := by
      calc
        _ ≤ ∑ i∈s,‖x i‖ := norm_sum_le _ _
        _ ≤ ∑ _∈s,t := Finset.sum_le_sum hxs
        _ = _ := by simp
    have hA : ‖1+x a‖≤2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    have hCard : (s.card:ℝ)≤3^s.card := by
      have h (n : ℕ) : n≤3^n := by
        induction n with
        | zero => simp
        | succ n ih =>
          have hp : 0<3^n := by positivity
          rw [pow_succ]
          omega
      exact_mod_cast h s.card
    rw [Finset.prod_insert ha,Finset.sum_insert ha,Finset.card_insert_of_notMem ha,pow_succ]
    change ‖(1+x a)*P-1-(x a+S)‖≤_
    rw [show (1+x a)*P-1-(x a+S)=(1+x a)*(P-1-S)+x a*S by ring]
    calc
      _ ≤ ‖(1+x a)*(P-1-S)‖+‖x a*S‖ := norm_add_le _ _
      _ ≤ 2*(3^s.card*t^2)+t*(s.card*t) := by
        rw [norm_mul,norm_mul]
        exact add_le_add (mul_le_mul hA (ih hxs) (norm_nonneg _) (by norm_num))
          (mul_le_mul hxa hsum (norm_nonneg _) ht)
      _ = 2*(3^s.card*t^2)+(s.card:ℝ)*t^2 := by ring
      _ ≤ 3^s.card*3*t^2 := by
        have h := mul_le_mul_of_nonneg_right hCard (sq_nonneg t)
        linarith only [h]

private theorem abs_sub_one_le_abs_pow_sub_one {q : ℝ} (hq : 0≤q) {k : ℕ} (hk : 0<k) :
    |q-1|≤|q^k-1| := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rcases le_total q 1 with h | h
  · have hp : q^k≤1 := pow_le_one₀ hq h
    have hpow : q^(k+1)≤q := by
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right hp hq).trans_eq (one_mul _)
    rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr (hpow.trans h))]
    linarith
  · have hp : 1≤q^k := one_le_pow₀ h
    have hpow : q≤q^(k+1) := by
      rw [pow_succ]
      exact (one_mul q).symm.trans_le (mul_le_mul_of_nonneg_right hp hq)
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr (h.trans hpow))]
    linarith

/-- The geometric mean of the squared moduli of the pinned eigenvalues. -/
def crossoverBulkGeometricPinParameter {k : ℕ} (a : ℂ) (ε : ℝ) (x : Fin k→ℂ) : ℝ :=
  (‖∏ i, (a+(ε:ℂ)*x i)‖^2)^((k:ℝ)⁻¹)

theorem crossoverBulkGeometricPinParameter_pow {k : ℕ} (hk : 0<k)
    (a : ℂ) (ε : ℝ) (x : Fin k→ℂ) :
    crossoverBulkGeometricPinParameter a ε x ^ k =
      ‖∏ i, (a+(ε:ℂ)*x i)‖^2 := by
  unfold crossoverBulkGeometricPinParameter
  rw [← Real.rpow_natCast,Real.rpow_inv_rpow (sq_nonneg _) (Nat.cast_ne_zero.mpr hk.ne')]

set_option maxHeartbeats 4500000 in
theorem abs_crossoverBulkGeometricPinParameter_sub_le {k : ℕ} (hk : 0<k)
    (a : ℂ) {ε R : ℝ} (hε : 0≤ε) (hR : 0≤R) (x : Fin k→ℂ)
    (hx : ∀ i,‖x i‖≤R) (hTrace : ∑ i,x i=0) :
    |crossoverBulkGeometricPinParameter a ε x-‖a‖^2| ≤
      (((2:ℝ)^k+1)*3^k+5)*((ε*R)^2) := by
  classical
  let q := crossoverBulkGeometricPinParameter a ε x
  let r := ‖a‖
  let b := ε*R
  have hb : 0≤b := mul_nonneg hε hR
  have hr : 0≤r := norm_nonneg _
  have hq : 0≤q := Real.rpow_nonneg (sq_nonneg _) _
  have hqpow := crossoverBulkGeometricPinParameter_pow hk a ε x
  change |q-r^2|≤_
  by_cases hClose : r≤b
  · have hProd : ‖∏ i, (a+(ε:ℂ)*x i)‖≤(2*b)^k := by
      rw [norm_prod]
      calc
        _ ≤ ∏ _ : Fin k, 2*b := by
          apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          intro i _
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hε]
          exact (add_le_add hClose (mul_le_mul_of_nonneg_left (hx i) hε)).trans_eq (by unfold b; ring)
        _ = _ := by simp
    have hqB : q≤(2*b)^2 := by
      apply (pow_le_pow_iff_left₀ hq (sq_nonneg _) hk.ne').1
      change q^k≤_
      rw [hqpow,← pow_mul,pow_mul',← pow_mul,pow_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) hProd 2
    have hra : r^2≤b^2 := pow_le_pow_left₀ hr hClose 2
    have h := (abs_sub q (r^2)).trans (add_le_add (by rw [abs_of_nonneg hq])
      (by rw [abs_of_nonneg (sq_nonneg r)]))
    have h' := h.trans (add_le_add hqB hra)
    have hc : 0≤(((2:ℝ)^k+1)*3^k) := by positivity
    nlinarith only [h',mul_nonneg hc (sq_nonneg b)]
  · have hr₀ : 0<r := hb.trans_lt (lt_of_not_ge hClose)
    have ha₀ : a≠0 := norm_pos_iff.mp hr₀
    let t := b/r
    let y (i : Fin k) := (ε:ℂ)*x i/a
    let P := ∏ i,(1+y i)
    have ht : 0≤t := div_nonneg hb hr
    have ht₁ : t≤1 := (div_le_one hr₀).mpr (le_of_lt (lt_of_not_ge hClose))
    have hy (i : Fin k) : ‖y i‖≤t := by
      unfold y t b r
      rw [norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg hε]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hx i) hε) hr
    have hSum : ∑ i,y i=0 := by
      simp only [y,div_eq_mul_inv,← Finset.sum_mul,← Finset.mul_sum,hTrace,mul_zero,zero_mul]
    have hP : ‖P-1‖≤(3:ℝ)^k*t^2 := by
      have h := norm_prod_one_add_sub_one_sub_sum_le (Finset.univ : Finset (Fin k)) y ht ht₁ (fun i _ ↦ hy i)
      simpa only [P,hSum,sub_zero,Finset.card_univ,Fintype.card_fin] using h
    have hPN : ‖P‖≤(2:ℝ)^k := by
      unfold P
      rw [norm_prod]
      calc
        _ ≤ ∏ _ : Fin k, (2:ℝ) := by
          apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          intro i _
          refine (norm_add_le _ _).trans ?_
          rw [norm_one]
          linarith only [hy i,ht₁]
        _ = _ := by simp
    have hFact : (∏ i,(a+(ε:ℂ)*x i))=a^k*P := by
      unfold P
      rw [show a^k=(∏ _ : Fin k,a) by simp,← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      unfold y
      field_simp
    have hPower : (q/r^2)^k=‖P‖^2 := by
      rw [div_pow,hqpow,hFact,norm_mul,norm_pow,mul_pow,pow_right_comm]
      exact (mul_div_cancel_left₀ _ (pow_ne_zero _ (pow_ne_zero _ hr₀.ne')))
    have hA := abs_sub_one_le_abs_pow_sub_one (div_nonneg hq (sq_nonneg r)) hk
    rw [hPower] at hA
    have hNorm : |‖P‖^2-1|≤((2:ℝ)^k+1)*((3:ℝ)^k*t^2) := by
      rw [show ‖P‖^2-1=(‖P‖+1)*(‖P‖-1) by ring,abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg _) zero_le_one)]
      apply mul_le_mul (add_le_add_left hPN _) _ (abs_nonneg _) (by positivity)
      have h := abs_norm_sub_norm_le P (1:ℂ)
      rw [norm_one] at h
      exact h.trans hP
    have hRes := mul_le_mul_of_nonneg_left (hA.trans hNorm) (sq_nonneg r)
    have hScale : r^2*|q/r^2-1|=|q-r^2| := by
      calc
        _ = |r^2*(q/r^2-1)| := by rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
        _ = _ := by congr 1; field_simp
    have hBudget : r^2*(((2:ℝ)^k+1)*((3:ℝ)^k*t^2))=(((2:ℝ)^k+1)*(3:ℝ)^k)*b^2 := by
      unfold t
      field_simp
    rw [hScale,hBudget] at hRes
    exact hRes.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) (sq_nonneg b))

/-- The mean of the microscopic offsets absorbed into the bulk pin. -/
def crossoverMicroscopicOffsetMean {k : ℕ} (x : Fin k→ℂ) : ℂ :=
  (∑ i,x i)/(k:ℂ)

theorem sum_sub_crossoverMicroscopicOffsetMean {k : ℕ} (hk : 0<k) (x : Fin k→ℂ) :
    ∑ i,(x i-crossoverMicroscopicOffsetMean x)=0 := by
  have hk₀ : (k:ℂ)≠0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    crossoverMicroscopicOffsetMean]
  field_simp [hk₀]
  ring

theorem norm_crossoverMicroscopicOffsetMean_le {k : ℕ} (hk : 0<k) (x : Fin k→ℂ)
    {R : ℝ} (hx : ∀ i,‖x i‖≤R) :
    ‖crossoverMicroscopicOffsetMean x‖≤R := by
  have hk₀ : 0<(k:ℝ) := Nat.cast_pos.mpr hk
  rw [crossoverMicroscopicOffsetMean,norm_div,Complex.norm_natCast,(div_le_iff₀ hk₀)]
  calc
    _ ≤ ∑ i,‖x i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin k,R := Finset.sum_le_sum (fun i _ ↦ hx i)
    _ = _ := by simp [mul_comm]

theorem crossoverBulkGeometricPinParameter_recenter {k : ℕ} (a : ℂ) (ε : ℝ) (x : Fin k→ℂ) :
    crossoverBulkGeometricPinParameter a ε x =
      crossoverBulkGeometricPinParameter (a+(ε:ℂ)*crossoverMicroscopicOffsetMean x) ε
        (fun i ↦ x i-crossoverMicroscopicOffsetMean x) := by
  have h (i : Fin k) : a+(ε:ℂ)*x i =
      (a+(ε:ℂ)*crossoverMicroscopicOffsetMean x)+(ε:ℂ)*(x i-crossoverMicroscopicOffsetMean x) := by ring
  unfold crossoverBulkGeometricPinParameter
  exact congrArg (fun z : ℂ ↦ (‖z‖^2)^((k:ℝ)⁻¹)) (Finset.prod_congr rfl fun i _ ↦ h i)

/-- The uniform bound in the physical normalization `ε = N⁻¹ᐟ²`.
The pin is moved by the mean offset before taking squared modulus. -/
theorem abs_crossoverBulkGeometricPinParameter_recenter_mul_le {k : ℕ} (hk : 0<k)
    {N R : ℝ} (hN : 0<N) (hR : 0≤R) (a : ℂ) (x : Fin k→ℂ) (hx : ∀ i,‖x i‖≤R) :
    let ε := (Real.sqrt N)⁻¹
    N*|crossoverBulkGeometricPinParameter a ε x-‖a+(ε:ℂ)*crossoverMicroscopicOffsetMean x‖^2| ≤
      (((2:ℝ)^k+1)*3^k+5)*(2*R)^2 := by
  intro ε
  let b := a+(ε:ℂ)*crossoverMicroscopicOffsetMean x
  let y (i : Fin k) := x i-crossoverMicroscopicOffsetMean x
  have hY (i : Fin k) : ‖y i‖≤2*R := by
    calc
      _ ≤ ‖x i‖+‖crossoverMicroscopicOffsetMean x‖ := norm_sub_le _ _
      _ ≤ _ := (add_le_add (hx i) (norm_crossoverMicroscopicOffsetMean_le hk x hx)).trans_eq (by ring)
  have h := abs_crossoverBulkGeometricPinParameter_sub_le hk b (ε:=ε) (R:=2*R)
    (by unfold ε; positivity) (by positivity) y hY (sum_sub_crossoverMicroscopicOffsetMean hk x)
  have hMul := mul_le_mul_of_nonneg_left h hN.le
  have hε : N*ε^2=1 := by
    unfold ε
    rw [inv_pow,Real.sq_sqrt hN.le,mul_inv_cancel₀ hN.ne']
  rw [crossoverBulkGeometricPinParameter_recenter a ε x]
  refine hMul.trans_eq ?_
  calc
    _ = (N*ε^2)*((((2:ℝ)^k+1)*3^k+5)*(2*R)^2) := by ring
    _ = _ := by rw [hε,one_mul]

end NHBandPoisson
