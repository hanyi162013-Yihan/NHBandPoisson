module

public import NHBandPoisson.GinibreFlatNormalizationStirling

/-! The missing dense Gaussian factors cost (O_k(L/W)) in the logarithm. -/

@[expose] public noncomputable section

namespace NHBandPoisson

def ginibreDenseMoment (s k N : ℕ) : ℝ :=
  ((N:ℝ)⁻¹)^(k*s)*ginibreFlatFactorialMoment s k

theorem ginibreDenseMoment_pos (s k : ℕ) {N : ℕ} (hN : 0<N) :
    0<ginibreDenseMoment s k N := by
  exact mul_pos (pow_pos (inv_pos.mpr (Nat.cast_pos.mpr hN)) _) (ginibreFlatFactorialMoment_pos s k)

theorem ginibreDenseMoment_succ_ratio (s k : ℕ) {N : ℕ} (hN : 0<N) :
    ginibreDenseMoment (s+1) k N / ginibreDenseMoment s k N =
      ∏ j ∈ Finset.range k, (((s+j+1:ℕ):ℝ)/(N:ℝ)) := by
  have hN₀ : (N:ℝ)≠0 := Nat.cast_ne_zero.mpr hN.ne'
  unfold ginibreDenseMoment ginibreFlatFactorialMoment
  rw [mul_div_mul_comm]
  have hp : (N:ℝ)⁻¹^(k*(s+1))/((N:ℝ)⁻¹^(k*s))=((N:ℝ)⁻¹)^k := by
    rw [Nat.mul_add,Nat.mul_one,pow_add,mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ (inv_ne_zero hN₀))]
  have hConst : (∏ _ ∈ Finset.range k, (N:ℝ)⁻¹)=((N:ℝ)⁻¹)^k := by simp
  rw [hp,← Finset.prod_div_distrib,← hConst,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [show s+1+j=s+j+1 by omega,Nat.factorial_succ,Nat.cast_mul]
  have ha : ((s+j).factorial:ℝ)≠0 := by positivity
  have hb : (j.factorial:ℝ)≠0 := by positivity
  field_simp

theorem log_ginibreDenseMoment_succ_sub (s k : ℕ) {N : ℕ} (hN : 0<N) :
    Real.log (ginibreDenseMoment (s+1) k N)-Real.log (ginibreDenseMoment s k N) =
      ∑ j ∈ Finset.range k, Real.log ((((s+j+1:ℕ):ℝ))/(N:ℝ)) := by
  rw [← Real.log_div (ginibreDenseMoment_pos _ _ hN).ne' (ginibreDenseMoment_pos _ _ hN).ne',
    ginibreDenseMoment_succ_ratio s k hN,Real.log_prod]
  exact fun j _ ↦ div_ne_zero (by positivity) (Nat.cast_ne_zero.mpr hN.ne')

theorem log_ginibreDenseMoment_ratio (s r k : ℕ) {N : ℕ} (hN : 0<N) :
    Real.log (ginibreDenseMoment (s+r) k N / ginibreDenseMoment s k N) =
      ∑ t ∈ Finset.range r, ∑ j ∈ Finset.range k,
        Real.log ((((s+t+j+1:ℕ):ℝ))/(N:ℝ)) := by
  rw [Real.log_div (ginibreDenseMoment_pos _ _ hN).ne' (ginibreDenseMoment_pos _ _ hN).ne']
  induction r with
  | zero => simp
  | succ r hr =>
    rw [Nat.add_succ,Finset.sum_range_succ,← log_ginibreDenseMoment_succ_sub (s+r) k hN,← hr]
    ring

private theorem ginibreDenseCalibration_one_term {W k : ℕ} (hW : 0<W) (hk : 2*k≤W)
    {x : ℝ} (hx : 1-(k:ℝ)/(W:ℝ)≤x) (hx₁ : x≤1) :
    -2*((k:ℝ)/(W:ℝ))≤Real.log x ∧ Real.log x≤0 := by
  have hW₀ : (0:ℝ)<W := Nat.cast_pos.mpr hW
  have hk₀ : (0:ℝ)≤k := Nat.cast_nonneg _
  have hk' : (2:ℝ)*(k:ℝ)≤W := by exact_mod_cast hk
  have hhalf : (k:ℝ)/(W:ℝ)≤1/2 := (div_le_iff₀ hW₀).mpr (by linarith)
  have hx₀ : 0<x := by linarith
  have hLp := Real.log_le_sub_one_of_pos (inv_pos.mpr hx₀)
  rw [Real.log_inv] at hLp
  have hInv : x⁻¹-1≤2*((k:ℝ)/(W:ℝ)) := by
    have hfactor : x⁻¹-1=(1-x)/x := by field_simp
    rw [hfactor,div_le_iff₀ hx₀]
    have hc : (k:ℝ)/(W:ℝ)≤(2*((k:ℝ)/(W:ℝ)))*x := by
      have h := mul_le_mul_of_nonneg_left (show (1/2:ℝ)≤x by linarith) (by positivity : 0≤2*((k:ℝ)/(W:ℝ)))
      linarith
    linarith
  exact ⟨by linarith,Real.log_nonpos hx₀.le hx₁⟩

theorem abs_log_ginibreDenseMoment_ring_calibration
    {W L k : ℕ} (hW : 0<W) (hL : 0<L) (hk : 2*k≤W) :
    |Real.log (ginibreDenseMoment (W*L-k) k (W*L) /
      ginibreDenseMoment ((W-k)*L) k (W*L))|≤2*(k:ℝ)^3*(L:ℝ)/(W:ℝ) := by
  let s := (W-k)*L
  let r := k*(L-1)
  have hN : 0<W*L := Nat.mul_pos hW hL
  have hkW : k≤W := by omega
  have hkN : k≤W*L := hkW.trans (Nat.le_mul_of_pos_right _ hL)
  have hEq : s+r=W*L-k := by
    unfold s r
    rw [Nat.mul_sub_left_distrib,Nat.mul_sub_right_distrib,mul_one]
    have hkl : k*L≤W*L := Nat.mul_le_mul_right _ hkW
    have hkm : k≤k*L := Nat.le_mul_of_pos_right _ hL
    omega
  have hW₀ : (0:ℝ)<W := Nat.cast_pos.mpr hW
  have hL₀ : (0:ℝ)<L := Nat.cast_pos.mpr hL
  have hN₀ : (0:ℝ)<((W*L:ℕ):ℝ) := Nat.cast_pos.mpr hN
  have hTerm (t j : ℕ) (ht : t<r) (hj : j<k) :
      |Real.log ((((s+t+j+1:ℕ):ℝ))/((W*L:ℕ):ℝ))|≤2*(k:ℝ)/(W:ℝ) := by
    have hxL : 1-(k:ℝ)/(W:ℝ)≤(((s+t+j+1:ℕ):ℝ))/((W*L:ℕ):ℝ) := by
      apply (le_div_iff₀ hN₀).mpr
      have hh : (s:ℝ)≤((s+t+j+1:ℕ):ℝ) := by exact_mod_cast (show s≤s+t+j+1 by omega)
      refine hh.trans' ?_
      have he : (s:ℝ)=((W:ℝ)-(k:ℝ))*(L:ℝ) := by
        unfold s
        rw [Nat.cast_mul,Nat.cast_sub hkW]
      rw [he,Nat.cast_mul]
      exact le_of_eq (by field_simp)
    have hxR : (((s+t+j+1:ℕ):ℝ))/((W*L:ℕ):ℝ)≤1 := by
      apply (div_le_one hN₀).mpr
      exact_mod_cast (show s+t+j+1≤W*L by omega)
    obtain ⟨hlo,hup⟩ := ginibreDenseCalibration_one_term hW hk hxL hxR
    rw [abs_of_nonpos hup]
    linarith [show 2*((k:ℝ)/(W:ℝ))=2*(k:ℝ)/(W:ℝ) by ring]
  change |Real.log (ginibreDenseMoment (W*L-k) k (W*L) /
    ginibreDenseMoment s k (W*L))|≤_
  rw [← hEq,log_ginibreDenseMoment_ratio s r k hN]
  calc
    _ ≤ ∑ t ∈ Finset.range r, ∑ j ∈ Finset.range k,
          |Real.log ((((s+t+j+1:ℕ):ℝ))/((W*L:ℕ):ℝ))| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _t ∈ Finset.range r, ∑ _j ∈ Finset.range k, 2*(k:ℝ)/(W:ℝ) :=
      Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun j hj ↦
        hTerm t j (Finset.mem_range.mp ht) (Finset.mem_range.mp hj)
    _ ≤ _ := by
      have hr : (r:ℝ)≤(k:ℝ)*(L:ℝ) := by
        exact_mod_cast (Nat.mul_le_mul_left k (Nat.sub_le L 1))
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hr (by positivity)).trans_eq ?_
      ring

theorem abs_ginibreDenseMoment_ring_calibration_sub_one
    {W L k : ℕ} (hW : 0<W) (hL : 0<L) (hk : 2*k≤W)
    (hSmall : 2*(k:ℝ)^3*(L:ℝ)/(W:ℝ)≤1) :
    |ginibreDenseMoment (W*L-k) k (W*L) /
      ginibreDenseMoment ((W-k)*L) k (W*L)-1|≤4*(k:ℝ)^3*(L:ℝ)/(W:ℝ) := by
  let r := ginibreDenseMoment (W*L-k) k (W*L) /
    ginibreDenseMoment ((W-k)*L) k (W*L)
  have hN : 0<W*L := Nat.mul_pos hW hL
  have hr : 0<r := div_pos (ginibreDenseMoment_pos _ _ hN) (ginibreDenseMoment_pos _ _ hN)
  have hlog := abs_log_ginibreDenseMoment_ring_calibration hW hL hk
  change |Real.log r|≤2*(k:ℝ)^3*(L:ℝ)/(W:ℝ) at hlog
  have h := Real.abs_exp_sub_one_le (hlog.trans hSmall)
  rw [Real.exp_log hr] at h
  change |r-1|≤_
  exact h.trans ((mul_le_mul_of_nonneg_left hlog (by norm_num)).trans_eq (by ring))

end NHBandPoisson
