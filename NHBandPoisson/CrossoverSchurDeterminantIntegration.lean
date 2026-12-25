module

public import NHBandPoisson.CrossoverSchurEnergyLimit

/-! Bounded continuous tests recover the determinant integral under
weighted tail bounds. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace NHBandPoisson

def crossoverComplexClip (r : ℝ) (hr : 0<r) : ℂ→ᵇℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z ↦ (r/max r ‖z‖) • z)
    ((continuous_const.div (continuous_const.max continuous_norm)
      (fun z ↦ (hr.trans_le (le_max_left r ‖z‖)).ne')).smul continuous_id) r
    (fun z ↦ by
      rw [norm_smul,Real.norm_of_nonneg (div_nonneg hr.le (hr.le.trans (le_max_left _ _))),
        div_mul_eq_mul_div]
      exact (div_le_iff₀ (hr.trans_le (le_max_left _ _))).mpr
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le))

theorem norm_sub_crossoverComplexClip_le {r : ℝ} (hr : 0<r) (z : ℂ) :
    ‖z-crossoverComplexClip r hr z‖≤‖z‖^2/r := by
  change ‖z-(r/max r ‖z‖) • z‖≤_
  by_cases hz : ‖z‖≤r
  · rw [max_eq_left hz,div_self hr.ne',one_smul,sub_self,norm_zero]
    exact div_nonneg (sq_nonneg _) hr.le
  · have h := lt_of_not_ge hz
    rw [max_eq_right h.le,show z-(r/‖z‖) • z=(1-r/‖z‖) • z by rw [sub_smul,one_smul],
      norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ (hr.trans h)).mpr (by simpa using h.le)))]
    calc
      _ ≤ 1*‖z‖ := mul_le_mul_of_nonneg_right
        (sub_le_self _ (div_nonneg hr.le (norm_nonneg _))) (norm_nonneg _)
      _ ≤ ‖z‖^2/r := by
        rw [one_mul,le_div_iff₀ hr,pow_two]
        exact mul_le_mul_of_nonneg_left h.le (norm_nonneg _)

theorem norm_crossoverComplexClip_le {r : ℝ} (hr : 0<r) (z : ℂ) :
    ‖crossoverComplexClip r hr z‖≤‖z‖ := by
  change ‖(r/max r ‖z‖) • z‖≤_
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (hr.trans_le (le_max_left _ _))).mpr (le_max_left _ _))

theorem crossoverComplexClip_eq_self_of_norm_le {r : ℝ} (hr : 0<r) {z : ℂ} (hz : ‖z‖≤r) :
    crossoverComplexClip r hr z=z := by
  change (r/max r ‖z‖) • z=z
  rw [max_eq_left hz,div_self hr.ne',one_smul]

theorem lipschitzWith_crossoverComplexClip {r : ℝ} (hr : 0<r) :
    LipschitzWith 2 (crossoverComplexClip r hr) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let m := max r ‖x‖
  let n := max r ‖y‖
  have hm : 0<m := hr.trans_le (le_max_left _ _)
  have hn : 0<n := hr.trans_le (le_max_left _ _)
  have hR : r/m≤1 := (div_le_one hm).mpr (le_max_left _ _)
  have hR₀ : 0≤r/m := div_nonneg hr.le hm.le
  have hDist : |m-n|≤‖x-y‖ := by
    have h₁ := abs_max_sub_max_le_max (α:=ℝ) r ‖x‖ r ‖y‖
    simp only [sub_self,abs_zero,max_eq_right (abs_nonneg (‖x‖-‖y‖))] at h₁
    exact h₁.trans (abs_norm_sub_norm_le x y)
  have hRatio : |r/m-r/n|=(r/m)*(|m-n|/n) := by
    rw [show r/m-r/n=-(r/m)*((m-n)/n) by field_simp [hm.ne',hn.ne']; ring]
    rw [abs_mul,abs_neg,abs_of_nonneg hR₀,abs_div,abs_of_pos hn]
  have hSecond : |r/m-r/n| * ‖y‖≤‖x-y‖ := by
    rw [hRatio,mul_assoc,div_mul_eq_mul_div |m-n| n ‖y‖]
    have h₁ : |m-n| * ‖y‖/n≤|m-n| := by
      apply (div_le_iff₀ hn).2
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)
    exact (mul_le_mul_of_nonneg_left h₁ hR₀).trans
      ((mul_le_of_le_one_left (abs_nonneg _) hR).trans hDist)
  rw [dist_eq_norm,dist_eq_norm]
  change ‖(r/m) • x-(r/n) • y‖≤(2:ℝ)*‖x-y‖
  rw [show (r/m) • x-(r/n) • y=(r/m) • (x-y)+(r/m-r/n) • y by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hR₀,Real.norm_eq_abs (r/m-r/n)]
  exact (add_le_add (mul_le_of_le_one_left (norm_nonneg _) hR) hSecond).trans_eq (by ring)

theorem uniformContinuous_crossoverComplexClip {r : ℝ} (hr : 0<r) :
    UniformContinuous (crossoverComplexClip r hr) :=
  (lipschitzWith_crossoverComplexClip hr).uniformContinuous

set_option maxHeartbeats 3400000 in
theorem exists_tendsto_integral_crossoverDeterminant_of_boundedTests
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (μ : ∀ n,Measure (Ω n)) (w D : ∀ n,Ω n→ℂ)
    (hw : ∀ n,Measurable (w n)) (hD : ∀ n,Measurable (D n))
    (g : (ℂ→ᵇℂ)→ℂ) {C : ℝ}
    (hMoment : ∀ᶠ n in atTop,Integrable (w n) (μ n) ∧
      Integrable (fun x ↦ ‖w n x‖*‖D n x‖^2) (μ n) ∧
      (∫ x,‖w n x‖*‖D n x‖^2 ∂μ n)≤C)
    (hTest : ∀ f : ℂ→ᵇℂ,Tendsto (fun n ↦ ∫ x,w n x*f (D n x) ∂μ n) atTop (𝓝 (g f))) :
    ∃ z : ℂ,Tendsto (fun n ↦ ∫ x,w n x*D n x ∂μ n) atTop (𝓝 z) ∧
      ∀ r : ℕ,dist (g (crossoverComplexClip (r+1:ℝ) (by positivity))) z≤C/(r+1:ℝ) := by
  let φ (r : ℕ) := crossoverComplexClip (r+1:ℝ) (by positivity)
  let I n := ∫ x,w n x*D n x ∂μ n
  let J r n := ∫ x,w n x*φ r (D n x) ∂μ n
  let e (r : ℕ) := C/(r+1:ℝ)
  have he : Tendsto e atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    simpa only [e,div_eq_mul_inv,mul_zero,Function.comp_apply] using (tendsto_inv_atTop_zero.comp h).const_mul C
  have hErr (r : ℕ) : ∀ᶠ n in atTop,dist (I n) (J r n)≤e r := by
    filter_upwards [hMoment] with n hn
    let p (x : Ω n) := ‖w n x‖*‖D n x‖^2
    have hI : Integrable (fun x ↦ w n x*D n x) (μ n) := by
      refine (hn.1.norm.add hn.2.1).mono' ((hw n).mul (hD n)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [norm_mul]
      have h : ‖D n x‖≤1+‖D n x‖^2 := by nlinarith only [sq_nonneg (‖D n x‖-1/2)]
      calc
        _ ≤ ‖w n x‖*(1+‖D n x‖^2) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
        _ = _ := by simp only [Pi.add_apply]; ring
    have hJ : Integrable (fun x ↦ w n x*φ r (D n x)) (μ n) := by
      refine (hn.1.norm.mul_const ‖φ r‖).mono'
        ((hw n).mul ((φ r).continuous.measurable.comp (hD n))).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((φ r).norm_coe_le_norm _) (norm_nonneg _)
    have hP : Integrable (fun x ↦ p x/(r+1:ℝ)) (μ n) := hn.2.1.div_const _
    have hBound (x : Ω n) : ‖w n x*D n x-w n x*φ r (D n x)‖≤p x/(r+1:ℝ) := by
      rw [← mul_sub,norm_mul,show p x/(r+1:ℝ)=‖w n x‖*(‖D n x‖^2/(r+1:ℝ)) by
        unfold p; ring]
      exact mul_le_mul_of_nonneg_left (norm_sub_crossoverComplexClip_le (by positivity) _) (norm_nonneg _)
    rw [dist_eq_norm,show I n-J r n=(∫ x,w n x*D n x-w n x*φ r (D n x) ∂μ n) by
      unfold I J; rw [integral_sub hI hJ]]
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono (hI.sub hJ).norm hP hBound).trans ?_)
    rw [integral_div]
    exact div_le_div_of_nonneg_right hn.2.2 (by positivity)
  obtain ⟨z,hz,_,hC⟩ := exists_tendsto_crossoverEnergyLimit_of_tail I J (g ∘ φ) e he
    (fun r ↦ hTest (φ r)) hErr
  exact ⟨z,hz,hC⟩

theorem norm_sub_mul_crossoverComplexClip_le {r : ℝ} (hr : 0 < r) (z u : ℂ) :
    ‖z * u - crossoverComplexClip r hr z * crossoverComplexClip r hr u‖ ≤ ‖z‖ * ‖u‖ := by
  let a := r / max r ‖z‖
  let b := r / max r ‖u‖
  have ha : 0 ≤ a ∧ a ≤ 1 := ⟨by unfold a; positivity,
    (div_le_one (hr.trans_le (le_max_left _ _))).mpr (le_max_left _ _)⟩
  have hb : 0 ≤ b ∧ b ≤ 1 := ⟨by unfold b; positivity,
    (div_le_one (hr.trans_le (le_max_left _ _))).mpr (le_max_left _ _)⟩
  have hab : 0 ≤ 1 - a * b := sub_nonneg.mpr ((mul_le_of_le_one_left hb.1 ha.2).trans hb.2)
  change ‖z * u - (a • z) * (b • u)‖ ≤ ‖z‖ * ‖u‖
  rw [smul_mul_smul_comm, show z * u - (a * b) • (z * u) = (1 - a * b) • (z * u) by
    rw [sub_smul, one_smul], norm_smul, Real.norm_of_nonneg hab, norm_mul]
  exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (mul_nonneg ha.1 hb.1))

set_option maxHeartbeats 2200000 in
theorem exists_tendsto_integral_crossoverDeterminantProduct_of_clipTail
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) (w A B : ∀ n, Ω n → ℂ)
    (hw : ∀ n, Measurable (w n)) (hA : ∀ n, Measurable (A n)) (hB : ∀ n, Measurable (B n))
    (g : ℕ → ℂ) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hInt : ∀ᶠ n in atTop, Integrable (fun x ↦ ‖w n x‖ * (‖A n x‖ * ‖B n x‖)) (μ n))
    (hTail : ∀ r : ℕ, ∀ᶠ n in atTop,
      (∫ x in {x | (r+1 : ℝ) < max ‖A n x‖ ‖B n x‖},
        ‖w n x‖ * (‖A n x‖ * ‖B n x‖) ∂μ n) ≤ e r)
    (hTest : ∀ r : ℕ, let f := crossoverComplexClip (r+1 : ℝ) (by positivity)
      Tendsto (fun n ↦ ∫ x, w n x * (f (A n x) * f (B n x)) ∂μ n) atTop (𝓝 (g r))) :
    ∃ z : ℂ, Tendsto (fun n ↦ ∫ x, w n x * (A n x * B n x) ∂μ n) atTop (𝓝 z) ∧
      Tendsto g atTop (𝓝 z) ∧ ∀ r, dist (g r) z ≤ e r := by
  let f (r : ℕ) := crossoverComplexClip (r+1 : ℝ) (by positivity)
  let I (n : ℕ) := ∫ x, w n x * (A n x * B n x) ∂μ n
  let J (r n : ℕ) := ∫ x, w n x * (f r (A n x) * f r (B n x)) ∂μ n
  refine exists_tendsto_crossoverEnergyLimit_of_tail I J g e he hTest (fun r ↦ ?_)
  filter_upwards [hInt, hTail r] with n hn hnr
  let p (x : Ω n) := ‖w n x‖ * (‖A n x‖ * ‖B n x‖)
  let S : Set (Ω n) := {x | (r+1 : ℝ) < max ‖A n x‖ ‖B n x‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const ((hA n).norm.max (hB n).norm)
  have hI : Integrable (fun x ↦ w n x * (A n x * B n x)) (μ n) := by
    refine hn.mono' ((hw n).mul ((hA n).mul (hB n))).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    simp only [norm_mul, le_rfl]
  have hJ : Integrable (fun x ↦ w n x * (f r (A n x) * f r (B n x))) (μ n) := by
    have hF := (f r).continuous.measurable
    refine hn.mono' ((hw n).mul ((hF.comp (hA n)).mul (hF.comp (hB n)))).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    simp only [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (norm_crossoverComplexClip_le _ _) (norm_crossoverComplexClip_le _ _)
        (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  have hBound (x : Ω n) :
      ‖w n x * (A n x * B n x) - w n x * (f r (A n x) * f r (B n x))‖ ≤ S.indicator p x := by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, ← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_sub_mul_crossoverComplexClip_le _ _ _) (norm_nonneg _)
    · have h : max ‖A n x‖ ‖B n x‖ ≤ r+1 := le_of_not_gt hx
      rw [Set.indicator_of_notMem hx, show f r (A n x) = A n x from
        crossoverComplexClip_eq_self_of_norm_le _ ((le_max_left _ _).trans h),
        show f r (B n x) = B n x from
        crossoverComplexClip_eq_self_of_norm_le _ ((le_max_right _ _).trans h), sub_self, norm_zero]
  rw [dist_eq_norm, show I n - J r n =
    (∫ x, w n x * (A n x * B n x) - w n x * (f r (A n x) * f r (B n x)) ∂μ n) by
      unfold I J; rw [integral_sub hI hJ]]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (hI.sub hJ).norm
    (hn.indicator hS) hBound).trans ?_)
  rw [integral_indicator hS]
  exact hnr

end NHBandPoisson
