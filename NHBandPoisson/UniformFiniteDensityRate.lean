module

public import NHBandPoisson.BulkMeanDensityLimit

/-! The bulk density rate is uniformly small beyond the logarithmic length threshold. -/

@[expose] public section

namespace NHBandPoisson

theorem exists_uniform_finiteRingDensity_rate_at_logScale {δ ε : ℝ}
    (hδ : 0<δ) (hδ' : δ<1) (hε : 0<ε) :
    ∃ A>0, ∀ W ℓ : ℕ, 0<W →
      A*(W:ℝ)^2*Real.log (2*(W:ℝ))≤((W*ℓ:ℕ):ℝ) →
      ∀ z∈bulk δ, |(finiteRingDensity W ℓ z).toReal-bulkMeanDensityLimit W z|≤ε := by
  obtain ⟨C,hC,c,hc,hRate⟩ := exists_bulkMeanDensityLimit_rate hδ hδ'
  let q := max 1 (Real.log (C/ε)/Real.log 2)
  let A := (636+q)/c + 6/Real.log 2
  have hLog₂ : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hq : 0<q := zero_lt_one.trans_le (le_max_left _ _)
  have hA : 0<A := by dsimp only [A]; positivity
  have hqTail : C*Real.exp (-q*Real.log 2)≤ε := by
    have hLog : Real.log (C/ε)≤q*Real.log 2 :=
      (div_le_iff₀ hLog₂).mp (le_max_right _ _)
    have hArg : -q*Real.log 2≤Real.log (ε/C) := by
      rw [Real.log_div hC.ne' hε.ne'] at hLog
      rw [Real.log_div hε.ne' hC.ne']
      linarith
    calc
      _ ≤ C*Real.exp (Real.log (ε/C)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hArg) hC.le
      _ = ε := by rw [Real.exp_log (by positivity)]; field_simp
  refine ⟨A,hA,?_⟩
  intro W ℓ hW hL z hz
  let u := Real.log (2*(W:ℝ))
  have hW' : 0<(W:ℝ) := by exact_mod_cast hW
  have hW₁ : 1≤(W:ℝ) := by exact_mod_cast hW
  have hLog : Real.log 2≤u := Real.log_le_log (by norm_num) (by linarith)
  have hu := hLog₂.trans_le hLog
  have hℓ : A*(W:ℝ)*u≤(ℓ:ℝ) := by
    apply (mul_le_mul_iff_left₀ hW').mp
    push_cast at hL
    dsimp only [u]
    convert hL using 1 <;> ring
  have huW : Real.log 2≤(W:ℝ)*u :=
    hLog.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hW₁ hu.le)
  have hSix : 6≤ℓ := by
    have h : 6≤A*(W:ℝ)*u := calc
      _ = (6/Real.log 2)*Real.log 2 := (div_mul_cancel₀ _ hLog₂.ne').symm
      _ ≤ (6/Real.log 2)*((W:ℝ)*u) := mul_le_mul_of_nonneg_left huW (by positivity)
      _ ≤ _ := by
        rw [mul_assoc A]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp only [A]
        exact le_add_of_nonneg_left (by positivity)
    exact_mod_cast h.trans hℓ
  have hArg : -c*(ℓ:ℝ)/(W:ℝ)≤ -(c*A)*u := by
    apply (div_le_iff₀ hW').mpr
    nlinarith only [mul_le_mul_of_nonneg_left hℓ hc.le]
  have hqa : q≤c*A-636 := by
    dsimp only [A]
    rw [mul_add,mul_div_cancel₀ _ hc.ne']
    linarith only [mul_nonneg hc.le (show 0≤6/Real.log 2 by positivity)]
  have hTail : (636-c*A)*u≤ -q*Real.log 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hqa hu.le,mul_le_mul_of_nonneg_left hLog hq.le]
  calc
    _ ≤ C*(W:ℝ)^636*Real.exp (-c*(ℓ:ℝ)/W) := hRate W hW ℓ hSix z hz
    _ ≤ C*(W:ℝ)^636*Real.exp (-(c*A)*u) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hArg) (by positivity)
    _ ≤ C*(2*(W:ℝ))^636*Real.exp (-(c*A)*u) := by
      gcongr
      linarith only [hW'.le]
    _ = C*Real.exp ((636-c*A)*u) := by
      have hPow : (2*(W:ℝ))^636=Real.exp (636*u) := by
        rw [show (636:ℝ) = ((636:ℕ):ℝ) by norm_num,Real.exp_nat_mul,show Real.exp u=2*(W:ℝ) from Real.exp_log (by positivity)]
      rw [hPow,mul_assoc,← Real.exp_add]
      congr 2
      ring
    _ ≤ C*Real.exp (-q*Real.log 2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hTail) hC.le
    _ ≤ ε := hqTail

end NHBandPoisson
