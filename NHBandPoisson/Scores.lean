module

public import NHBandPoisson.EnergyBounds

/-! The ambient energy scores and the dominant-bond argument on a ring
from Lemma 6.1 and Appendix A.2. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

noncomputable def bondResponse (q a b : ℝ) : ℝ :=
  a / (1 + a + b) * (1 - 3 * q / (1 + a + b))

noncomputable def localScore (q u v w : ℝ) : ℝ :=
  bondResponse q (Real.exp v) (Real.exp (-u)) -
    bondResponse q (Real.exp (-v)) (Real.exp w)

noncomputable def periodicScore (q : ℝ) {ℓ : ℕ} (y : Fin ℓ → ℝ) (i : Fin ℓ) : ℝ :=
  localScore q (y ((finRotate ℓ).symm i)) (y i) (y (finRotate ℓ i))

theorem localScore_reverse (q u v w : ℝ) :
    localScore q (-w) (-v) (-u) = -localScore q u v w := by
  simp only [localScore, neg_neg]
  ring

private theorem dominant_share_left {r a : ℝ} (hr : 0 < r) (ha₀ : 0 ≤ a) (ha₁ : a ≤ r) :
    r / (1 + 2 * r) ≤ r / (1 + r + a) :=
  div_le_div_of_nonneg_left hr.le (by positivity) (by linarith)

theorem large_ratio_bondResponse_sub_lower {q p r a b : ℝ} (hp₀ : 0 ≤ p) (hq₁ : q ≤ 1)
    (hr : 20 ≤ r) (ha₀ : 0 ≤ a) (ha₁ : a ≤ r) (hb₀ : 0 ≤ b) :
    1 / 4 < bondResponse q r a - bondResponse p r⁻¹ b := by
  let L := 1 + r + a
  let R := 1 + r⁻¹ + b
  have hr₀ : 0 < r := by linarith
  have hL : 0 < L := by dsimp [L]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hLr : r ≤ L := by dsimp [L]; linarith
  have hR₁ : 1 ≤ R := by dsimp [R]; linarith [inv_nonneg.mpr hr₀.le]
  have hϕL : 1 - 3 / r ≤ 1 - 3 * q / L := by
    have h₁ : 3 * q / L ≤ 3 / L :=
      div_le_div_of_nonneg_right (by linarith) hL.le
    have h₂ : (3 : ℝ) / L ≤ 3 / r :=
      div_le_div_of_nonneg_left (by norm_num) hr₀ hLr
    linarith [h₁.trans h₂]
  have hϕ₀ : 0 ≤ 1 - 3 / r := sub_nonneg.mpr ((div_le_one hr₀).2 (by linarith))
  have hϕR : 1 - 3 * p / R ≤ 1 := by linarith [div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hp₀) hR.le]
  have hleft : r / (1 + 2 * r) * (1 - 3 / r) ≤ bondResponse q r a :=
    mul_le_mul (dominant_share_left hr₀ ha₀ ha₁) hϕL hϕ₀ (div_nonneg hr₀.le hL.le)
  have hright : bondResponse p r⁻¹ b ≤ r⁻¹ := by
    change r⁻¹ / R * (1 - 3 * p / R) ≤ _
    calc
      _ ≤ r⁻¹ / R * 1 := mul_le_mul_of_nonneg_left hϕR (by positivity)
      _ ≤ r⁻¹ := by
        rw [mul_one, div_le_iff₀ hR]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hR₁ (inv_nonneg.mpr hr₀.le)
  have hleft' : r / (1 + 2 * r) * (1 - 3 / r) = (r - 3) / (1 + 2 * r) := by
    field_simp
  rw [hleft'] at hleft
  have hnum : (17 : ℝ) / 41 ≤ (r - 3) / (1 + 2 * r) :=
    (le_div_iff₀ (by positivity)).2 (by linarith)
  have hinv : r⁻¹ ≤ (1 : ℝ) / 20 := by
    rw [← one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr
  linarith [hnum.trans hleft, hright.trans hinv]

private theorem bounded_ratio_score {δ q r a b : ℝ} (hδ : 0 < δ)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1 - δ) (hr : 1 ≤ r) (hr' : r ≤ 20)
    (ha₀ : r⁻¹ ≤ a) (ha₁ : a ≤ r) (hb₀ : r⁻¹ ≤ b) (hb₁ : b ≤ r) :
    δ * (r ^ 2 - 1) / 1000 ≤ bondResponse q r a - bondResponse q r⁻¹ b := by
  let L := 1 + r + a
  let R := 1 + r⁻¹ + b
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have ha : 0 ≤ a := (inv_nonneg.mpr hr₀.le).trans ha₀
  have hb : 0 ≤ b := (inv_nonneg.mpr hr₀.le).trans hb₀
  have hL : 0 < L := by dsimp [L]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hRL : R ≤ L := by dsimp [R,L]; linarith
  have hL₃ : 3 ≤ L := by
    have hsum : 2 - r ≤ r⁻¹ := by
      rw [← one_div]
      apply (le_div_iff₀ hr₀).2
      nlinarith only [sq_nonneg (r - 1)]
    dsimp [L]
    linarith
  have hpL : r / (1 + 2 * r) ≤ r / L := dominant_share_left hr₀ ha ha₁
  have hpR : r⁻¹ / R ≤ 1 / (r + 2) := by
    rw [div_le_div_iff₀ hR (by positivity : 0 < r + 2), one_mul]
    have heq : r⁻¹ * (r + 2) = 1 + r⁻¹ + r⁻¹ := by field_simp; ring
    rw [heq]
    dsimp [R]
    linarith
  have hgap : r / (1 + 2 * r) - 1 / (r + 2) =
      (r ^ 2 - 1) / ((1 + 2 * r) * (r + 2)) := by field_simp; ring
  have hsq : 0 ≤ r ^ 2 - 1 := by nlinarith only [hr, sq_nonneg (r - 1)]
  have hgap₀ : 0 ≤ r / L - r⁻¹ / R :=
    (hgap.symm ▸ div_nonneg hsq (by positivity)).trans (sub_le_sub hpL hpR)
  have hphi : 1 - 3 * q / R ≤ 1 - 3 * q / L := by
    linarith [div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 3 * q by positivity) hR hRL]
  have hbulk : δ ≤ 1 - 3 * q / L := by
    have h₁ : 3 * q / L ≤ q := (div_le_iff₀ hL).2 (by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right hL₃ hq₀)
    linarith
  have hden : (1 + 2 * r) * (r + 2) ≤ 1000 := by
    have h1 : 1 + 2 * r ≤ 41 := by linarith
    have h2 : r + 2 ≤ 22 := by linarith
    exact (mul_le_mul h1 h2 (by positivity) (by norm_num)).trans (by norm_num)
  have hdenpos : 0 < (1 + 2 * r) * (r + 2) := by positivity
  change _ ≤ r / L * (1 - 3 * q / L) - r⁻¹ / R * (1 - 3 * q / R)
  calc
    _ = δ * ((r ^ 2 - 1) / 1000) := by ring
    _ ≤ δ * ((r ^ 2 - 1) / ((1 + 2 * r) * (r + 2))) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hsq hdenpos hden) hδ.le
    _ ≤ δ * (r / L - r⁻¹ / R) := by
      rw [← hgap]
      exact mul_le_mul_of_nonneg_left (sub_le_sub hpL hpR) hδ.le
    _ ≤ (1 - 3 * q / L) * (r / L - r⁻¹ / R) :=
      mul_le_mul_of_nonneg_right hbulk hgap₀
    _ ≤ _ := by
      have hp := mul_le_mul_of_nonneg_left hphi (div_nonneg (inv_nonneg.mpr hr₀.le) hR.le)
      linarith [hp]

private theorem abs_exp_bounds {v x : ℝ} (h : |x| ≤ v) :
    (Real.exp v)⁻¹ ≤ Real.exp x ∧ Real.exp x ≤ Real.exp v := by
  rw [← Real.exp_neg]
  exact ⟨Real.exp_le_exp.mpr (by linarith [(abs_le.mp h).1]),
    Real.exp_le_exp.mpr (abs_le.mp h).2⟩

/-- On a bounded dominant interior bond the score controls the absolute
increment with either orientation. -/
theorem dominant_abs_log_increment_le_of_bounded {δ q u v w : ℝ}
    (hδ : 0 < δ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1-δ)
    (hV : |v| ≤ Real.log 20) (hu : |u| ≤ |v|) (hw : |w| ≤ |v|) :
    δ/500 * |v| ≤ |localScore q u v w| := by
  have hpos (a b c : ℝ) (hb : 0 ≤ b) (hbl : b ≤ Real.log 20)
      (ha : |a| ≤ b) (hc : |c| ≤ b) :
      δ/500 * b ≤ |localScore q a b c| := by
    let ρ := Real.exp b
    have hρ₀ : 1 ≤ ρ := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr hb
    have hρ₁ : ρ ≤ 20 := by
      rw [← Real.exp_log (by norm_num : 0 < (20 : ℝ))]
      exact Real.exp_le_exp.mpr hbl
    obtain ⟨ha₀,ha₁⟩ := abs_exp_bounds (x := -a) (by simpa only [abs_neg] using ha)
    obtain ⟨hc₀,hc₁⟩ := abs_exp_bounds hc
    have hlow := bounded_ratio_score hδ hq₀ hq₁ hρ₀ hρ₁ ha₀ ha₁ hc₀ hc₁
    have he : localScore q a b c =
        bondResponse q ρ (Real.exp (-a)) - bondResponse q ρ⁻¹ (Real.exp c) := by
      simp only [localScore, ρ, Real.exp_neg]
    rw [← he] at hlow
    have hsq : 2*b ≤ ρ^2 - 1 := by
      have h := Real.add_one_le_exp (b+b)
      rw [Real.exp_add, ← pow_two] at h
      linarith
    calc
      _ = δ*(2*b)/1000 := by ring
      _ ≤ δ*(ρ^2-1)/1000 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq hδ.le) (by norm_num)
      _ ≤ _ := hlow.trans (le_abs_self _)
  by_cases hv : 0 ≤ v
  · rw [abs_of_nonneg hv] at hV hu hw ⊢
    exact hpos u v w hv hV hu hw
  · have hv' := le_of_not_ge hv
    rw [abs_of_nonpos hv'] at hV hu hw ⊢
    have h := hpos (-w) (-v) (-u) (neg_nonneg.mpr hv') hV
      (by simpa only [abs_neg] using hw) (by simpa only [abs_neg] using hu)
    simpa only [localScore_reverse, abs_neg] using h

/-- A dominant, nonnegative middle increment costs at least a constant times
its size once every score is small. -/
theorem dominant_log_increment_le_of_score {δ q u v w : ℝ}
    (hδ : 0 < δ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1 - δ)
    (hu : |u| ≤ v) (hw : |w| ≤ v) (hscore : |localScore q u v w| ≤ 1 / 4) :
    v ≤ 500 * |localScore q u v w| / δ := by
  let r := Real.exp v
  have hv : 0 ≤ v := (abs_nonneg u).trans hu
  have hr : 1 ≤ r := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr hv
  obtain ⟨ha₀, ha₁⟩ := abs_exp_bounds (x := -u) (by simpa only [abs_neg] using hu)
  obtain ⟨hb₀, hb₁⟩ := abs_exp_bounds hw
  have heq : localScore q u v w =
      bondResponse q r (Real.exp (-u)) - bondResponse q r⁻¹ (Real.exp w) := by
    simp only [localScore, r, Real.exp_neg]
  have hr' : r ≤ 20 := by
    by_contra! hbad
    have h := large_ratio_bondResponse_sub_lower hq₀ (by linarith : q ≤ 1) hbad.le
      (Real.exp_nonneg (-u)) ha₁ (Real.exp_nonneg w)
    rw [← heq] at h
    exact (not_lt_of_ge ((le_abs_self _).trans hscore)) h
  have hlow := bounded_ratio_score hδ hq₀ hq₁ hr hr' ha₀ ha₁ hb₀ hb₁
  rw [← heq] at hlow
  have hsq : 2 * v ≤ r ^ 2 - 1 := by
    have h := Real.add_one_le_exp (v + v)
    rw [Real.exp_add, ← pow_two] at h
    linarith only [h]
  have h := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hδ.le)
    (by norm_num : (0 : ℝ) ≤ 1000)).trans hlow
  apply (le_div_iff₀ hδ).2
  nlinarith only [h, le_abs_self (localScore q u v w)]

/-- Ring part of the small-score estimate in Lemma 6.1, with the constant in
Appendix A.2. -/
theorem periodic_increment_le_of_scores {δ q g : ℝ} (hδ : 0 < δ)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1 - δ) (hg : g ≤ 1 / 4)
    {ℓ : ℕ} (y : Fin ℓ → ℝ) (hs : ∀ i, |periodicScore q y i| ≤ g) :
    ∀ i, |y i| ≤ 500 * g / δ := by
  intro i
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin ℓ ↦ |y j|) ⟨i, Finset.mem_univ _⟩
  have hd (k : Fin ℓ) : |y k| ≤ |y j| := hj k (Finset.mem_univ _)
  let u := y ((finRotate ℓ).symm j)
  let v := y j
  let w := y (finRotate ℓ j)
  have hb : |localScore q u v w| ≤ g := hs j
  have hdu : |u| ≤ |v| := hd ((finRotate ℓ).symm j)
  have hdw : |w| ≤ |v| := hd (finRotate ℓ j)
  apply (hd i).trans
  have hm : |v| ≤ 500 * |localScore q u v w| / δ := by
    by_cases hv : 0 ≤ v
    · rw [abs_of_nonneg hv]
      exact dominant_log_increment_le_of_score hδ hq₀ hq₁
        (by simpa only [abs_of_nonneg hv] using hdu)
        (by simpa only [abs_of_nonneg hv] using hdw) (hb.trans hg)
    · have hv' : v ≤ 0 := le_of_not_ge hv
      have hu : |-w| ≤ -v := by simpa only [abs_neg, abs_of_nonpos hv'] using hdw
      have hw : |-u| ≤ -v := by
        simpa only [abs_neg, abs_of_nonpos hv'] using hdu
      rw [abs_of_nonpos hv']
      have h := dominant_log_increment_le_of_score hδ hq₀ hq₁ hu hw
        (by simpa only [localScore_reverse, abs_neg] using hb.trans hg)
      simpa only [localScore_reverse, abs_neg] using h
  exact hm.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) hδ.le)

end NHBandPoisson
