module

public import NHBandPoisson.CrossoverApproximationInProbability

/-! Convergence in probability survives small errors controlled by
an energy with bounded mean on events whose probability tends to one. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

theorem tendsto_measureReal_abs_mul_of_const_tendsto
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (μ : ∀ n,Measure (Ω n)) [∀ n,IsFiniteMeasure (μ n)]
    (X : ∀ n,Ω n→ℝ) {C A : ℝ} (a : ℕ→ℝ) (ha : Tendsto a atTop (𝓝 A))
    (hX : ∀ b>0,Tendsto (fun n ↦ (μ n).real {x | b < |X n x-C| }) atTop (𝓝 0))
    {b : ℝ} (hb : 0<b) :
    Tendsto (fun n ↦ (μ n).real {x | b < |a n*X n x-A*C| }) atTop (𝓝 0) := by
  let D := |A|+1
  have hD : 0<D := by dsimp only [D]; positivity
  have hB : ∀ᶠ n in atTop,|a n|≤D := ha.abs.eventually_le_const (by dsimp only [D]; linarith)
  have hd : Tendsto (fun n ↦ |(a n-A)*C|) atTop (𝓝 0) := by
    have h := ((ha.sub_const A).mul_const C).abs
    simpa only [sub_self,zero_mul,abs_zero] using h
  have h := hX (b/(2*D)) (div_pos hb (by positivity))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ h
  filter_upwards [hB,hd.eventually_le_const (half_pos hb)] with n hn hδ
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  change b/(2*D) < |X n x-C|
  by_contra! hc
  have hMul := mul_le_mul hn hc (abs_nonneg _) hD.le
  have hHalf : D*(b/(2*D))=b/2 := by field_simp
  rw [hHalf] at hMul
  have hEq : a n*X n x-A*C=a n*(X n x-C)+(a n-A)*C := by ring
  have hLe := (abs_add_le (a n*(X n x-C)) ((a n-A)*C)).trans
    (add_le_add (show |a n*(X n x-C)|≤b/2 by rwa [abs_mul]) hδ)
  rw [← hEq] at hLe
  have hx' : b < |a n*X n x-A*C| := hx
  linarith

theorem tendsto_measureReal_abs_of_energy_error
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (μ : ∀ n,Measure (Ω n)) [∀ n,IsFiniteMeasure (μ n)]
    (X Y E : ∀ n,Ω n→ℝ) (B : ∀ n,Set (Ω n))
    {C : ℝ} {M : ℝ} (hM : 0≤M) (d : ℕ→ℝ) (hd : Tendsto d atTop (𝓝 0))
    (hBad : Tendsto (fun n ↦ (μ n).real (B n)) atTop (𝓝 0))
    (hE₀ : ∀ n x,0≤E n x)
    (hE : ∀ᶠ n in atTop,Integrable (E n) (μ n) ∧ (∫ x,E n x ∂μ n)≤M)
    (hY : ∀ b>0,Tendsto (fun n ↦ (μ n).real {x | b < |Y n x-C| }) atTop (𝓝 0))
    (hBound : ∀ ε>0,∀ᶠ n in atTop,∀ x ∉ B n,|X n x-Y n x|≤ε*E n x+d n)
    {b : ℝ} (hb : 0<b) :
    Tendsto (fun n ↦ (μ n).real {x | b < |X n x-C| }) atTop (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun x hx ↦ Eventually.of_forall fun _ ↦ hx.trans_le measureReal_nonneg,?_⟩
  intro a ha
  let ε := b*a/(16*(M+1))
  have hε : 0<ε := by dsimp only [ε]; positivity
  have hS : 0<b/(4*ε) := by positivity
  filter_upwards [hE,hBad.eventually_lt_const (show 0<a/4 by positivity),
    (hY (b/2) (half_pos hb)).eventually_lt_const (show 0<a/4 by positivity),
    hBound ε hε,hd.eventually_le_const (show 0<b/4 by positivity)]
    with n hn hB hYn hC hdn
  let A : Set (Ω n) := {x | b/(4*ε)≤E n x}
  let D : Set (Ω n) := {x | b/2 < |Y n x-C| }
  have hInc : {x | b < |X n x-C| }⊆(B n∪A)∪D := by
    intro x hx
    by_contra h
    have hB' : x ∉ B n := fun hx ↦ h (Or.inl (Or.inl hx))
    have hA : E n x<b/(4*ε) := lt_of_not_ge fun hx ↦ h (Or.inl (Or.inr hx))
    have hD : |Y n x-C|≤b/2 := le_of_not_gt fun hx ↦ h (Or.inr hx)
    have hXB := hC x hB'
    have hScale : ε*(b/(4*ε))=b/4 := by field_simp
    have hErr : |X n x-Y n x|≤b/2 := by
      have hh := mul_le_mul_of_nonneg_left hA.le hε.le
      rw [hScale] at hh
      linarith
    have hTotal := (abs_add_le (X n x-Y n x) (Y n x-C)).trans (add_le_add hErr hD)
    rw [sub_add_sub_cancel] at hTotal
    have hx' : b < |X n x-C| := hx
    linarith
  have hA : (μ n).real A≤a/4 := by
    have hMark := (mul_meas_ge_le_integral_of_nonneg (ae_of_all (μ n) (hE₀ n)) hn.1 (b/(4*ε))).trans hn.2
    have hM' : M≤(b/(4*ε))*(a/4) := by
      have hEq : (b/(4*ε))*(a/4)=M+1 := by
        dsimp only [ε]
        field_simp [hb.ne',ha.ne',show M+1≠0 by positivity]
        norm_num
      rw [hEq]
      linarith
    have hm : (b/(4*ε))*(μ n).real A≤(b/(4*ε))*(a/4) := hMark.trans hM'
    exact le_of_mul_le_mul_left hm hS
  calc
    _ ≤ (μ n).real ((B n∪A)∪D) := measureReal_mono hInc
    _ ≤ (μ n).real (B n∪A)+(μ n).real D := measureReal_union_le _ _
    _ ≤ (μ n).real (B n)+(μ n).real A+(μ n).real D :=
      add_le_add (measureReal_union_le _ _) le_rfl
    _ < a := by change (μ n).real D<a/4 at hYn; linarith

end NHBandPoisson
