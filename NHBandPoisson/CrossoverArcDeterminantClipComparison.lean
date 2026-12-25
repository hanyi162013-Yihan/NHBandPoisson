module

public import NHBandPoisson.CrossoverArcDeterminantClipLimit

/-! A bound on the retained-chart determinant error transfers to
bounded determinant tests with only a measure bound off the chart. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem norm_crossoverArcDeterminantClip_sub_le {R : ℝ} (hR : 0<R) (x y : ℂ) :
    ‖crossoverArcDeterminantClip R x-crossoverArcDeterminantClip R y‖≤2*‖x-y‖ := by
  let A := max R ‖x‖
  let B := max R ‖y‖
  let a := R/A
  let b := R/B
  have hA : 0<A := hR.trans_le (le_max_left _ _)
  have hB : 0<B := hR.trans_le (le_max_left _ _)
  have ha : 0≤a := div_nonneg hR.le hA.le
  have ha₁ : a≤1 := (div_le_one hA).mpr (le_max_left _ _)
  have hMax : |B-A|≤‖x-y‖ := by
    have h := abs_max_sub_max_le_max R ‖y‖ R ‖x‖
    rw [sub_self,abs_zero,max_eq_right (abs_nonneg (‖y‖-‖x‖))] at h
    exact h.trans ((abs_norm_sub_norm_le y x).trans_eq (norm_sub_rev y x))
  have hFrac : a-b=R*(B-A)/(A*B) := by
    dsimp only [a,b]
    field_simp
  have hAbs : |a-b| * ‖y‖≤‖x-y‖ := by
    rw [hFrac,abs_div,abs_mul,abs_of_nonneg hR.le,abs_of_pos (mul_pos hA hB)]
    calc
      _ ≤ R * |B-A| / (A*B)*B :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      _ = a * |B-A| := by dsimp only [a]; field_simp
      _ ≤ ‖x-y‖ := (mul_le_of_le_one_left (abs_nonneg _) ha₁).trans hMax
  have hEq :
      crossoverArcDeterminantClip R x-crossoverArcDeterminantClip R y=
      (a:ℂ)*(x-y)+((a:ℂ)-(b:ℂ))*y := by
    change (a:ℂ)*x-(b:ℂ)*y=_
    ring
  rw [hEq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,two_mul]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) ha₁) hAbs

theorem norm_integral_crossoverArcDeterminantClip_sub_le_of_good {X : Type*}
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {R e : ℝ} (hR : 0<R) (he : 0≤e) {S : Set X} (hS : MeasurableSet S)
    {F G : X→ℂ} (hF : AEStronglyMeasurable F μ) (hG : AEStronglyMeasurable G μ)
    (hClose : ∀ x∈S,‖F x-G x‖≤e) :
    ‖(∫ x,crossoverArcDeterminantClip R (F x) ∂μ)-(∫ x,crossoverArcDeterminantClip R (G x) ∂μ)‖≤
      (2*e)*μ.real univ+(2*R)*μ.real Sᶜ := by
  let f := crossoverArcDeterminantClip R ∘ F
  let g := crossoverArcDeterminantClip R ∘ G
  let H := Sᶜ.indicator (fun _ : X ↦ 2*R)
  have hI (Q : X→ℂ) (hQ : AEStronglyMeasurable Q μ) :
      Integrable (crossoverArcDeterminantClip R ∘ Q) μ :=
    (integrable_const R).mono' ((continuous_crossoverArcDeterminantClip hR).comp_aestronglyMeasurable hQ)
      (Eventually.of_forall (fun x ↦ (norm_crossoverArcDeterminantClip_le hR (Q x)).1))
  have hH : Integrable H μ := (integrable_const (2*R)).indicator hS.compl
  have hDom (x : X) : ‖f x-g x‖≤2*e+H x := by
    change ‖crossoverArcDeterminantClip R (F x)-crossoverArcDeterminantClip R (G x)‖≤2*e+H x
    by_cases hx : x∈S
    · simpa [H,hx] using (norm_crossoverArcDeterminantClip_sub_le hR (F x) (G x)).trans
        (mul_le_mul_of_nonneg_left (hClose x hx) (by norm_num : (0:ℝ)≤2))
    · have h := (norm_sub_le (crossoverArcDeterminantClip R (F x))
        (crossoverArcDeterminantClip R (G x))).trans (add_le_add
        (norm_crossoverArcDeterminantClip_le hR (F x)).1
        (norm_crossoverArcDeterminantClip_le hR (G x)).1)
      rw [← two_mul] at h
      simpa [H,hx] using h.trans (le_add_of_nonneg_left (by positivity : 0≤2*e))
  change ‖(∫ x,f x ∂μ)-(∫ x,g x ∂μ)‖≤_
  rw [← integral_sub (hI F hF) (hI G hG)]
  refine (norm_integral_le_of_norm_le ((integrable_const (2*e)).add hH)
    (Eventually.of_forall hDom)).trans_eq ?_
  change (∫ x,2*e+H x ∂μ)=_
  rw [integral_add (integrable_const (2*e)) hH,show H=Sᶜ.indicator (fun _ : X ↦ 2*R) from rfl,
    integral_indicator hS.compl,integral_const,integral_const]
  simp only [Measure.real,Measure.restrict_apply_univ,smul_eq_mul]
  ring

theorem tendsto_integral_crossoverArcDeterminantClip_sub_of_good
    {X : ℕ→Type*} [∀ n, MeasurableSpace (X n)]
    (μ : ∀ n, Measure (X n)) (hFin : ∀ n, IsFiniteMeasure (μ n))
    {C R : ℝ} (hC : 0≤C) (hR : 0<R)
    (hMass : ∀ n,(μ n).real univ≤C)
    (F G : ∀ n,X n→ℂ)
    (hF : ∀ n,AEStronglyMeasurable (F n) (μ n))
    (hG : ∀ n,AEStronglyMeasurable (G n) (μ n))
    (hChart : ∀ η>0, ∀ e>0, ∀ᶠ n in atTop, ∃ S : Set (X n),
      MeasurableSet S ∧ (μ n).real Sᶜ≤η ∧ ∀ x∈S,‖F n x-G n x‖≤e) :
    Tendsto (fun n ↦ (∫ x,crossoverArcDeterminantClip R (F n x) ∂μ n)-
      (∫ x,crossoverArcDeterminantClip R (G n x) ∂μ n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let e := ε/(8*(C+1))
  have he : 0<e := by dsimp only [e]; positivity
  filter_upwards [hChart (ε/(8*R)) (by positivity) e he] with n hn
  obtain ⟨S,hSb,hBad,hClose⟩ := hn
  have hFn : IsFiniteMeasure (μ n) := hFin n
  have h := norm_integral_crossoverArcDeterminantClip_sub_le_of_good (μ n)
    hR he.le hSb (hF n) (hG n) hClose
  rw [dist_zero_right]
  have hOff : (2*R)*(μ n).real Sᶜ≤ε/4 := by
    refine (mul_le_mul_of_nonneg_left hBad (by positivity)).trans_eq ?_
    field_simp
    norm_num
  have hKeep : (2*e)*(μ n).real univ≤ε/4 := by
    refine (mul_le_mul_of_nonneg_left ((hMass n).trans (le_add_of_nonneg_right zero_le_one))
      (by positivity)).trans_eq ?_
    dsimp only [e]
    field_simp
    norm_num
  exact (h.trans (add_le_add hKeep hOff)).trans_lt (by linarith)

end NHBandPoisson
