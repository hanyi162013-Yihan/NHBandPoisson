module

public import NHBandPoisson.BulkMeanDensityLimit

/-! Choose a periodic reference length of order W log W in blocks so that
the limiting density is uniformly approximated at every width. -/

@[expose] public section

namespace NHBandPoisson

noncomputable def bulkReferenceBlocks (a : ℝ) (W : ℕ) : ℕ :=
  ⌈a*(W:ℝ)*Real.log (2*(W:ℝ))⌉₊+6

set_option maxHeartbeats 900000 in
theorem exists_bulkReferenceBlocks_uniform_density_rate {δ ε B : ℝ}
    (hδ : 0<δ) (hδ' : δ<1) (hε : 0<ε) (hB : 0≤B) :
    ∃ a>0, ∃ A>0, ∀ W : ℕ, 0<W →
      let L := bulkReferenceBlocks a W
      6≤L ∧ B*(W:ℝ)*Real.log (2*(W:ℝ)) ≤ (L:ℝ) ∧
        (L:ℝ) ≤ A*(W:ℝ)*Real.log (2*(W:ℝ)) ∧
        ∀ z∈bulk δ, |(finiteRingDensity W L z).toReal-bulkMeanDensityLimit W z|≤ε := by
  obtain ⟨C,hC,c,hc,hRate⟩ := exists_bulkMeanDensityLimit_rate hδ hδ'
  let q := max 1 (Real.log (C/ε)/Real.log 2)
  let a := B+(636+q)/c
  let A := a + 7/Real.log 2
  have hLog₂ : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hq : 0<q := zero_lt_one.trans_le (le_max_left _ _)
  have ha : 0<a := by unfold a; positivity
  have hA : 0<A := by unfold A; positivity
  have hTail : C*Real.exp (-q*Real.log 2)≤ε := by
    have hLog : Real.log (C/ε) ≤ q*Real.log 2 :=
      (div_le_iff₀ hLog₂).mp (le_max_right _ _)
    have hs : -q*Real.log 2 ≤ Real.log (ε/C) := by
      rw [Real.log_div hC.ne' hε.ne'] at hLog
      rw [Real.log_div hε.ne' hC.ne']
      linarith
    calc
      _ ≤ C*Real.exp (Real.log (ε/C)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs) hC.le
      _ = ε := by rw [Real.exp_log (by positivity)]; field_simp
  refine ⟨a,ha,A,hA,?_⟩
  intro W hW L
  let l := Real.log (2*(W:ℝ))
  let t := (W:ℝ)*l
  have hW₁ : (1:ℝ)≤W := by exact_mod_cast (Nat.succ_le_iff.mpr hW)
  have hW₀ : 0<(W:ℝ) := by positivity
  have hLog : Real.log 2≤l := Real.log_le_log (by norm_num) (by linarith)
  have hLog₀ : 0<l := hLog₂.trans_le hLog
  have ht : 0<t := mul_pos hW₀ hLog₀
  have hL₆ : 6≤L := by unfold L bulkReferenceBlocks; omega
  have hNat : a*t≤(L:ℝ) := by
    change a*((W:ℝ)*l)≤((⌈a*(W:ℝ)*l⌉₊+6:ℕ):ℝ)
    rw [← mul_assoc]
    exact (Nat.le_ceil _).trans (by push_cast; linarith)
  have hAB : B≤a := by unfold a; exact le_add_of_nonneg_right (by positivity)
  rw [mul_assoc B, mul_assoc A]
  refine ⟨hL₆,(mul_le_mul_of_nonneg_right hAB ht.le).trans hNat,?_,?_⟩
  · have hUp : (L:ℝ)≤a*t+7 := by
      change ((⌈a*(W:ℝ)*l⌉₊+6:ℕ):ℝ)≤a*t+7
      push_cast
      have hceil := (Nat.ceil_lt_add_one (show 0≤a*(W:ℝ)*l by positivity)).le
      unfold t
      nlinarith
    have htLog : Real.log 2≤t := hLog.trans (by
      unfold t
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hW₁ hLog₀.le)
    have hSeven : 7≤(7/Real.log 2)*t := by
      have h := mul_le_mul_of_nonneg_left htLog (show 0≤7/Real.log 2 by positivity)
      rw [div_mul_cancel₀ _ hLog₂.ne'] at h
      exact h
    calc
      _ ≤ a*t+7 := hUp
      _ ≤ _ := by
        change _≤A*t
        have hA' : A*t = a*t + (7/Real.log 2)*t := by
          change (a+7/Real.log 2)*t = _
          rw [add_mul]
        rw [hA']
        exact add_le_add le_rfl hSeven
  · intro z hz
    have hExp : Real.exp (-c*(L:ℝ)/(W:ℝ))≤Real.exp (-(c*a)*l) := by
      apply Real.exp_le_exp.mpr
      apply (div_le_iff₀ hW₀).mpr
      have hh := mul_le_mul_of_nonneg_left hNat hc.le
      unfold t at hh
      nlinarith
    have hcq : q≤c*a-636 := by
      unfold a
      rw [mul_add, mul_div_cancel₀ _ hc.ne']
      linarith [mul_nonneg hc.le hB]
    have hExpTail : Real.exp ((636-c*a)*l)≤Real.exp (-q*Real.log 2) := by
      apply Real.exp_le_exp.mpr
      have h₁ := mul_le_mul_of_nonneg_right hcq hLog₀.le
      have h₂ := mul_le_mul_of_nonneg_left hLog hq.le
      linarith
    calc
      _ ≤ C*(W:ℝ)^636*Real.exp (-c*(L:ℝ)/(W:ℝ)) :=
        hRate W hW L hL₆ z hz
      _ ≤ C*(2*(W:ℝ))^636*Real.exp (-(c*a)*l) := by
        apply mul_le_mul _ hExp (Real.exp_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW₀.le (by linarith) _) hC.le
      _ = C*Real.exp ((636-c*a)*l) := by
        have he : (2*(W:ℝ))^636 = Real.exp (636*l) := by
          rw [show (636:ℝ) = ((636:ℕ):ℝ) by norm_num,Real.exp_nat_mul]
          unfold l
          rw [Real.exp_log (by positivity)]
        rw [he,mul_assoc,← Real.exp_add]
        congr 2
        ring
      _ ≤ C*Real.exp (-q*Real.log 2) := mul_le_mul_of_nonneg_left hExpTail hC.le
      _ ≤ _ := hTail

end NHBandPoisson
