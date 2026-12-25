module

public import NHBandPoisson.CrossoverMovingMarkMean

/-! Bounded clipped factors may be varied together inside a marked
integral. Each factor only needs convergence in measure on the chart. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

variable {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]

theorem tendsto_measure_crossoverMovingMark_sub_trans
    (μ : ∀ n,Measure (Ω n)) (E : ∀ n,Set (Ω n)) (A B C : ∀ n,Ω n→ℂ)
    (hA : ∀ e>0,Tendsto (fun n ↦ μ n {x | x∈E n ∧ e<‖A n x-B n x‖}) atTop (𝓝 0))
    (hB : ∀ e>0,Tendsto (fun n ↦ μ n {x | x∈E n ∧ e<‖B n x-C n x‖}) atTop (𝓝 0)) :
    ∀ e>0,Tendsto (fun n ↦ μ n {x | x∈E n ∧ e<‖A n x-C n x‖}) atTop (𝓝 0) := by
  intro e he
  have h := (hA (e/2) (half_pos he)).add (hB (e/2) (half_pos he))
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ ↦ zero_le) (.of_forall fun n ↦ (measure_mono ?_).trans (measure_union_le _ _))
  rintro x ⟨hx,hFar⟩
  by_contra hOut
  have h₀ : ‖A n x-B n x‖≤e/2 := le_of_not_gt fun hb ↦ hOut (Or.inl ⟨hx,hb⟩)
  have h₁ : ‖B n x-C n x‖≤e/2 := le_of_not_gt fun hb ↦ hOut (Or.inr ⟨hx,hb⟩)
  exact (not_lt_of_ge ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h₀ h₁).trans_eq (add_halves e)))) hFar

theorem tendsto_measure_crossoverMovingMark_mul_sub
    (μ : ∀ n,Measure (Ω n)) (E : ∀ n,Set (Ω n))
    (A B A₀ B₀ : ∀ n,Ω n→ℂ) {C D : ℝ} (hC : 0≤C) (hD : 0≤D)
    (hBound : ∀ᶠ n in atTop,∀ x∈E n,‖A n x‖≤C ∧ ‖B₀ n x‖≤D)
    (hA : ∀ e>0,Tendsto (fun n ↦ μ n {x | x∈E n ∧ e<‖A n x-A₀ n x‖}) atTop (𝓝 0))
    (hB : ∀ e>0,Tendsto (fun n ↦ μ n {x | x∈E n ∧ e<‖B n x-B₀ n x‖}) atTop (𝓝 0)) :
    ∀ e>0,Tendsto (fun n ↦ μ n {x | x∈E n ∧ e<‖A n x*B n x-A₀ n x*B₀ n x‖}) atTop (𝓝 0) := by
  intro e he
  let r := e/(C+D+1)
  have hr : 0<r := by unfold r; positivity
  have h := (hA r hr).add (hB r hr)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hBound] with n hBd
  refine (measure_mono ?_).trans (measure_union_le _ _)
  rintro x ⟨hx,hFar⟩
  by_contra hOut
  have hA' : ‖A n x-A₀ n x‖≤r := le_of_not_gt fun hh ↦ hOut (Or.inl ⟨hx,hh⟩)
  have hB' : ‖B n x-B₀ n x‖≤r := le_of_not_gt fun hh ↦ hOut (Or.inr ⟨hx,hh⟩)
  apply (not_lt_of_ge ?_) hFar
  rw [show A n x*B n x-A₀ n x*B₀ n x =
      A n x*(B n x-B₀ n x)+(A n x-A₀ n x)*B₀ n x by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  calc
    _ ≤ C*r+r*D := add_le_add (mul_le_mul (hBd x hx).1 hB' (norm_nonneg _) hC)
      (mul_le_mul hA' (hBd x hx).2 (norm_nonneg _) hr.le)
    _ ≤ (C+D+1)*r := by linarith only [hr.le]
    _ = e := by unfold r; field_simp [(show 0<C+D+1 by positivity).ne']

theorem tendsto_measure_crossoverMovingMark_map_sub
    {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (μ : ∀ n,Measure (Ω n)) (E : ∀ n,Set (Ω n)) (A B : ∀ n,Ω n→X)
    (f : X→Y) (hf : UniformContinuous f)
    (h : ∀ ε>0,Tendsto (fun n ↦ μ n {x | x∈E n ∧ ε<‖A n x-B n x‖}) atTop (𝓝 0)) :
    ∀ ε>0,Tendsto (fun n ↦ μ n {x | x∈E n ∧ ε<‖f (A n x)-f (B n x)‖}) atTop (𝓝 0) := by
  intro ε hε
  obtain ⟨r,hr,hNear⟩ := Metric.uniformContinuous_iff.mp hf ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h (r/2) (half_pos hr))
    (.of_forall fun _ ↦ zero_le) (.of_forall fun n ↦ measure_mono ?_)
  rintro x ⟨hx,hFar⟩
  refine ⟨hx,?_⟩
  by_contra! hDist
  have hh := hNear (a:=A n x) (b:=B n x) (by
    rw [dist_eq_norm]
    exact hDist.trans_lt (half_lt_self hr))
  rw [dist_eq_norm] at hh
  exact hFar.not_ge hh.le

theorem tendsto_measure_crossoverMovingMark_error_of_lintegral
    (μ : ∀ n,Measure (Ω n)) (E : ∀ n,Set (Ω n)) (hE : ∀ n,MeasurableSet (E n))
    (A B : ∀ n,Ω n→ℂ) (hA : ∀ n,Measurable (A n)) (hB : ∀ n,Measurable (B n))
    (hMean : Tendsto (fun n ↦ ∫⁻ x in E n,‖A n x-B n x‖ₑ ∂μ n) atTop (𝓝 0)) :
    ∀ ε>0,Tendsto (fun n ↦ μ n {x | x∈E n ∧ ε<‖A n x-B n x‖}) atTop (𝓝 0) := by
  intro ε hε
  have hε₀ : ENNReal.ofReal ε≠0 := (ENNReal.ofReal_pos.mpr hε).ne'
  have h := ENNReal.Tendsto.div_const hMean (Or.inr hε₀)
  rw [ENNReal.zero_div] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (.of_forall fun _ ↦ zero_le) ?_
  refine .of_forall fun n ↦ ?_
  let S := {x | ε<‖A n x-B n x‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const ((hA n).sub (hB n)).norm
  change (μ n) (E n∩S)≤_
  rw [inter_comm,← Measure.restrict_apply hS]
  refine (measure_mono ?_).trans (meas_ge_le_lintegral_div
    ((hA n).sub (hB n)).enorm.aemeasurable hε₀ ENNReal.ofReal_ne_top)
  intro x hx
  change ENNReal.ofReal ε≤‖A n x-B n x‖ₑ
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (show ε<‖A n x-B n x‖ from hx).le

theorem tendsto_measure_crossoverMovingMark_exp_real_sub
    (μ : ∀ n,Measure (Ω n)) (E : ∀ n,Set (Ω n)) (hE : ∀ n,MeasurableSet (E n))
    (A B : ∀ n,Ω n→ℝ) (hB : ∀ n,Measurable (B n)) {K : ℝ≥0∞} (hK : K≠⊤)
    (hMass : ∀ᶠ n in atTop,(∫⁻ x in E n,ENNReal.ofReal (Real.exp (B n x)) ∂μ n)≤K)
    (hDiff : ∀ e>0,Tendsto (fun n ↦ μ n {x | x∈E n ∧ e < |A n x-B n x|}) atTop (𝓝 0)) :
    ∀ e>0,Tendsto (fun n ↦ μ n {x | x∈E n ∧ e < ‖(Real.exp (A n x):ℂ)-
      (Real.exp (B n x):ℂ)‖}) atTop (𝓝 0) := by
  intro e he
  refine ENNReal.tendsto_nhds_zero.mpr fun η hη ↦ ?_
  obtain ⟨p,_,hp,hpη⟩ := ENNReal.lt_iff_exists_real_btwn.mp hη
  have hp₀ := ENNReal.ofReal_pos.mp hp
  let R := 2*(K.toReal+1)/p
  have hR : 0<R := by unfold R; positivity
  let r := min 1 (e/(2*R))
  have hr : 0<r := lt_min zero_lt_one (by positivity)
  have hEvent := (hDiff r hr).eventually_le_const (ENNReal.ofReal_pos.mpr (half_pos hp₀))
  filter_upwards [hMass,hEvent] with n hm hn
  let S : Set (Ω n) := {x | ENNReal.ofReal R≤ENNReal.ofReal (Real.exp (B n x))}
  have hS : MeasurableSet S := measurableSet_le measurable_const (hB n).exp.ennreal_ofReal
  have hTail : μ n (S∩E n)≤ENNReal.ofReal (p/2) := by
    rw [← Measure.restrict_apply hS]
    refine (meas_ge_le_lintegral_div (hB n).exp.ennreal_ofReal.aemeasurable
      (ENNReal.ofReal_pos.mpr hR).ne' ENNReal.ofReal_ne_top).trans ?_
    refine (ENNReal.div_le_div_right hm _).trans ?_
    rw [← ENNReal.ofReal_toReal hK,← ENNReal.ofReal_div_of_pos hR]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ hR).mpr
    have heq : p/2*R=K.toReal+1 := by unfold R; field_simp [hp₀.ne']
    rw [heq]
    exact le_add_of_nonneg_right zero_le_one
  let Q : Set (Ω n) := {x | x∈E n ∧ r < |A n x-B n x|}
  have hIn : {x | x∈E n ∧ e < ‖(Real.exp (A n x):ℂ)-(Real.exp (B n x):ℂ)‖} ⊆
      (S∩E n)∪Q := by
    rintro x ⟨hx,hFar⟩
    by_contra h
    have hExp : Real.exp (B n x)≤R := ((ENNReal.ofReal_lt_ofReal_iff hR).mp
      (lt_of_not_ge fun h' ↦ h (Or.inl ⟨h',hx⟩))).le
    have hNear : |A n x-B n x|≤r := le_of_not_gt fun h' ↦ h (Or.inr ⟨hx,h'⟩)
    have hF : Real.exp (A n x)-Real.exp (B n x)=
        Real.exp (B n x)*(Real.exp (A n x-B n x)-1) := by
      rw [mul_sub,mul_one,← Real.exp_add]
      congr 2
      ring
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,hF,abs_mul,
      abs_of_nonneg (Real.exp_nonneg _)] at hFar
    apply hFar.not_ge
    calc
      _ ≤ R*(2*r) := mul_le_mul hExp
        ((Real.abs_exp_sub_one_le (hNear.trans (min_le_left _ _))).trans
          (mul_le_mul_of_nonneg_left hNear two_pos.le)) (abs_nonneg _) hR.le
      _ ≤ R*(2*(e/(2*R))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) two_pos.le) hR.le
      _ = e := by field_simp [hR.ne']
  refine ((measure_mono hIn).trans (measure_union_le _ _)).trans ?_
  refine (add_le_add hTail hn).trans ?_
  rw [← ENNReal.ofReal_add (half_pos hp₀).le (half_pos hp₀).le,add_halves]
  exact hpη.le

end NHBandPoisson
