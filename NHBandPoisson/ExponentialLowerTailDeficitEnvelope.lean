module

public import NHBandPoisson.ExponentialLowerTailDeficit

/-! A single integrable envelope controls the signed conditional
small-deficit correction over the full nonnegative threshold axis. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

private theorem lowerTailRatio_factorization (F : ℝ → ℝ) (β t : ℝ) {x : ℝ}
    (hx : 0 < x) (hv : 0 < 1-t*x) (hF : F x ≠ 0) :
    F (x-t*x^2)/F x =
      Real.exp ((-β*t)/(1-t*x))*
        ((Real.exp (β/(x-t*x^2))*F (x-t*x^2))/(Real.exp (β/x)*F x)) := by
  let v := 1-t*x
  have hv' : 0 < v := hv
  have hu : x-t*x^2 = x*v := by unfold v; ring
  have he : β/x-β/(x-t*x^2) = (-β*t)/v := by
    rw [hu]
    field_simp [hx.ne',hv'.ne']
    unfold v
    ring
  change _ = Real.exp ((-β*t)/v)*
    ((Real.exp (β/(x-t*x^2))*F (x-t*x^2))/(Real.exp (β/x)*F x))
  rw [← he,Real.exp_sub]
  field_simp [(Real.exp_pos (β/x)).ne',(Real.exp_pos (β/(x-t*x^2))).ne',hF]

theorem exp_adjustedCutoff_le {β t x : ℝ} (hβ : 0 ≤ β) (ht : 0 ≤ t) (hx : 0 ≤ x)
    (hv : 0 < 1-t*x) :
    Real.exp ((-β*t)/(1-t*x)) ≤ Real.exp (-β*t) := by
  apply Real.exp_le_exp.mpr
  apply (div_le_iff₀ hv).mpr
  have h := mul_le_mul_of_nonpos_left (sub_le_self 1 (mul_nonneg ht hx))
    (show -β*t ≤ 0 from mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) ht)
  rwa [mul_one] at h

theorem abs_exp_adjustedCutoff_sub_le {β t x : ℝ} (hβ : 0 ≤ β) (_ht : 0 ≤ t) (hx : 0 ≤ x)
    (hSmall : t*x ≤ 1/2) :
    |Real.exp ((-β*t)/(1-t*x))-Real.exp (-β*t)| ≤ (2*β*t^2*x)*Real.exp (-β*t) := by
  let v := 1-t*x
  let e := Real.exp (-β*t)
  let d := β*t^2*x/v
  have hv : 0 < v := by unfold v; linarith
  have hHalf : 1/2 ≤ v := by unfold v; linarith
  have hd : 0 ≤ d := by unfold d; positivity
  have hD : d ≤ 2*β*t^2*x := by
    change β*t^2*x/v ≤ _
    calc
      _ ≤ β*t^2*x/(1/2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hHalf
      _ = _ := by ring
  have he : Real.exp ((-β*t)/v) = e*Real.exp (-d) := by
    unfold e d
    rw [← Real.exp_add]
    congr 1
    field_simp [hv.ne']
    unfold v
    ring
  have hA : |Real.exp (-d)-1| ≤ d := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd)))]
    linarith [Real.add_one_le_exp (-d)]
  change |Real.exp ((-β*t)/v)-e| ≤ _
  rw [he,show e*Real.exp (-d)-e = e*(Real.exp (-d)-1) by ring,
    abs_mul,abs_of_nonneg (show 0 ≤ e from (Real.exp_pos _).le)]
  exact (mul_le_mul_of_nonneg_left (hA.trans hD) (Real.exp_pos _).le).trans_eq (mul_comm _ _)

set_option maxHeartbeats 5800000 in
theorem eventually_abs_lowerTailRatio_correction_le {F : ℝ → ℝ} {β C κ : ℝ}
    (hβ : 0 < β) (hC : 0 < C) (hF : ∀ x, 0 ≤ F x) (hF0 : ∀ x ≤ 0, F x = 0)
    (hTail : Tendsto (fun x : ℝ ↦ Real.exp (β/x)*F x) (𝓝[>] (0:ℝ)) (𝓝 C))
    (hSlope : Tendsto (fun x : ℝ ↦ (Real.exp (β/x)*F x-C)/x) (𝓝[>] (0:ℝ)) (𝓝 κ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), ∀ t ≥ 0,
      |(F (x-t*x^2)/F x-Real.exp (-β*t))/x| ≤
        (K+2*β*t^2+10*t)*Real.exp (-β*t) := by
  let H (x : ℝ) := Real.exp (β/x)*F x
  let B := |κ|+1
  let K := 4*B/C
  have hB : 0 ≤ B := add_nonneg (abs_nonneg _) zero_le_one
  have hK : 0 ≤ K := by unfold K; positivity
  have hH (y : ℝ) : 0 ≤ H y := mul_nonneg (Real.exp_pos _).le (hF y)
  have hNear : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), C/2 ≤ H x ∧ H x ≤ 2*C ∧ |H x-C| ≤ B*x := by
    have hTail' := hTail.eventually (Ioo_mem_nhds (half_lt_self hC) (show C < 2*C by linarith))
    have hSlope' := Metric.tendsto_nhds.mp hSlope 1 zero_lt_one
    filter_upwards [hTail',hSlope',show ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin]
      with x ht hs hx
    have hs' : |(H x-C)/x-κ| < 1 := by simpa only [Real.dist_eq] using hs
    have hS : |(H x-C)/x| ≤ B := by
      calc
        _ ≤ |(H x-C)/x-κ|+|κ| := by simpa only [sub_zero] using abs_sub_le ((H x-C)/x) κ 0
        _ ≤ _ := by unfold B; linarith
    rw [abs_div,abs_of_pos hx] at hS
    exact ⟨ht.1.le,ht.2.le,(div_le_iff₀ hx).mp hS⟩
  obtain ⟨r,hr,hR⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hNear
  have hX : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Ioo (0:ℝ) r :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨r,hr,Subset.rfl⟩
  refine ⟨K,hK,?_⟩
  filter_upwards [hX] with x hx t ht
  let y := x-t*x^2
  let v := 1-t*x
  let e := Real.exp (-β*t)
  let L := Real.exp ((-β*t)/v)
  let P := F y/F x
  let R := H y/H x
  have hHx := hR hx
  have hp : 0 < H x := (half_pos hC).trans_le hHx.1
  have hFx : 0 < F x := pos_of_mul_pos_right hp (Real.exp_pos _).le
  have hy : y ≤ x := sub_le_self _ (mul_nonneg ht (sq_nonneg _))
  have hyV : y = x*v := by unfold y v; ring
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hL₀ : 0 ≤ L := (Real.exp_pos _).le
  have hSmallData (hy₀ : 0 < y) : P = L*R ∧ L ≤ e ∧ C/2 ≤ H y ∧ H y ≤ 2*C ∧ |H y-C| ≤ B*y := by
    have hv : 0 < v := pos_of_mul_pos_right (hyV ▸ hy₀) hx.1.le
    exact ⟨lowerTailRatio_factorization F β t hx.1 hv hFx.ne',
      exp_adjustedCutoff_le hβ.le ht hx.1.le hv,
      hR ⟨hy₀,hy.trans_lt hx.2⟩⟩
  have hP : 0 ≤ P := div_nonneg (hF y) hFx.le
  have hP' : P ≤ 4*e := by
    by_cases hy₀ : 0 < y
    · obtain ⟨hEq,hL,hY⟩ := hSmallData hy₀
      have hR₀ : 0 ≤ R := div_nonneg (hH _) hp.le
      have hR₁ : R ≤ 4 := (div_le_iff₀ hp).mpr (by linarith [hY.2.1,hHx.1])
      rw [hEq]
      exact (mul_le_mul hL hR₁ hR₀ he).trans_eq (mul_comm _ _)
    · unfold P
      rw [hF0 _ (le_of_not_gt hy₀),zero_div]
      positivity
  change |(P-e)/x| ≤ (K+2*β*t^2+10*t)*e
  rw [abs_div,abs_of_pos hx.1]
  by_cases hSmall : t*x ≤ 1/2
  · have hv : 0 < v := by unfold v; linarith
    have hYPos : 0 < y := hyV.symm ▸ mul_pos hx.1 hv
    obtain ⟨hEq,hL,hY⟩ := hSmallData hYPos
    have hR₁ : |R-1| ≤ K*x := by
      have heq : R-1 = (H y-H x)/H x := by unfold R; field_simp [hp.ne']
      rw [heq,abs_div,abs_of_pos hp]
      apply (div_le_iff₀ hp).mpr
      calc
        _ ≤ |H y-C|+|C-H x| := abs_sub_le _ _ _
        _ = |H y-C|+|H x-C| := by rw [abs_sub_comm C]
        _ ≤ B*y+B*x := add_le_add hY.2.2 hHx.2.2
        _ ≤ B*x+B*x := add_le_add (mul_le_mul_of_nonneg_left hy hB) le_rfl
        _ = K*x*(C/2) := by unfold K; field_simp [hC.ne']; ring
        _ ≤ K*x*H x := mul_le_mul_of_nonneg_left hHx.1 (mul_nonneg hK hx.1.le)
    have hL₁ : |L-e| ≤ (2*β*t^2*x)*e := abs_exp_adjustedCutoff_sub_le
      hβ.le ht hx.1.le hSmall
    apply (div_le_iff₀ hx.1).mpr
    rw [hEq,show L*R-e = L*(R-1)+(L-e) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hL₀]
    have hLeft := mul_le_mul hL hR₁ (abs_nonneg _) he
    have hAdd := add_le_add hLeft hL₁
    exact hAdd.trans (by
      have h := mul_nonneg (mul_nonneg (show 0 ≤ 10*t by positivity) he) hx.1.le
      nlinarith only [h])
  · have htX : 1/2 < t*x := lt_of_not_ge hSmall
    have hDiff : |P-e| ≤ 5*e := by
      have hTri : |P-e| ≤ |P|+|e| := by simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le P 0 e
      rw [abs_of_nonneg hP,abs_of_nonneg he] at hTri
      exact hTri.trans ((add_le_add hP' le_rfl).trans_eq (by ring))
    apply (div_le_iff₀ hx.1).mpr
    refine hDiff.trans ?_
    have hGap : 5 ≤ 10*t*x := by nlinarith only [htX]
    have hA := mul_le_mul_of_nonneg_right hGap he
    have hB := mul_nonneg (mul_nonneg (show 0 ≤ K+2*β*t^2 by positivity) he) hx.1.le
    nlinarith only [hA,hB]

end NHBandPoisson
