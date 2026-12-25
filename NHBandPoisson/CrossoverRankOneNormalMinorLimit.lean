module

public import NHBandPoisson.CrossoverRankOneReferenceProfile

/-! At any fixed winding the actual normalized physical normal factor
and its spatial overlap differ by a term going to zero in probability. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ProbabilityTheory

namespace NHBandPoisson

theorem measureReal_crossoverRankOnePhysicalReciprocalJacobian_tail
    {l : ℕ} {q W M K : ℝ} (hM : 0<M)
    (ν : Measure (Fin (l+1) → ℝ)) [IsProbabilityMeasure ν]
    (hI : Integrable (fun x ↦ crossoverRankOnePhysicalReciprocalJacobian
      (crossoverRankOneScalarReference q W x)) ν)
    (hK : (∫ x, crossoverRankOnePhysicalReciprocalJacobian
      (crossoverRankOneScalarReference q W x) ∂ν)≤K) :
    (Measure.prod ν ν).real
      {x | M<crossoverRankOnePhysicalReciprocalJacobian
        (crossoverRankOneScalarReference q W x.1)}≤K/M := by
  let F := fun x : Fin (l+1) → ℝ ↦
    crossoverRankOnePhysicalReciprocalJacobian (crossoverRankOneScalarReference q W x)
  have hEq : {x : (Fin (l+1) → ℝ)×(Fin (l+1) → ℝ) | M<F x.1} =
      {x | M<F x}×ˢ univ := by ext x; simp
  change (Measure.prod ν ν).real {x | M<F x.1}≤K/M
  rw [hEq,measureReal_prod_prod,probReal_univ,mul_one]
  have hSub : {x | M<F x} ⊆ {x | M≤F x} := fun x hx ↦ (show M<F x from hx).le
  refine (measureReal_mono hSub).trans ?_
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all ν fun x ↦ crossoverRankOnePhysicalReciprocalJacobian_nonneg
      (crossoverRankOneScalarReference q W x)) hI M
  apply (le_div_iff₀ hM).mpr
  rw [mul_comm]
  exact h.trans hK

set_option maxHeartbeats 2200000 in
theorem tendsto_measureReal_crossoverRankOneFinitePhysicalNormalFactor_sub_overlap_tail
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (a : ℕ → ℂ) (hBulk : ∀ᶠ n in atTop, δ≤1-‖a n‖^2)
    (l k : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((k n+1:ℕ):ℝ)) atTop (𝓝 τ))
    (m : ℤ) {ε : ℝ} (hε : 0<ε) :
    let L (n : ℕ) := l n+1
    let W (n : ℕ) := ((k n+1:ℕ):ℝ)
    let ν (n : ℕ) := Measure.pi (fun _ : Fin (L n) ↦ gaussianReal 0 1)
    Tendsto (fun n ↦ (Measure.prod (ν n) (ν n)).real
      {x | let b := crossoverRankOneScalarReference (‖a n‖^2) (W n) x.1
           let y i := crossoverRankOneScalarReference (‖a n‖^2) (W n) x.2 i+
             crossoverRankOneWindingMean (L n) m
           let D := crossoverRankOneRegularSiteEdge b y (crossoverRankOneFiniteRegularMean (k n) (a n) y) (a n)
           ε<‖crossoverRankOnePhysicalNormalFactor (a n) b y D-crossoverRankOnePhysicalSpatialOverlap b y‖})
      atTop (𝓝 0) := by
  intro L W ν
  let q (n : ℕ) := ‖a n‖^2
  let μ (n : ℕ) := Measure.prod (ν n) (ν n)
  let w₀ (n : ℕ) := crossoverScalarARWeight (q n) (L n)
  let w (n : ℕ) := crossoverPinnedScalarFilter (L n) (w₀ n)
  let A := |τ|+1
  let P := 24/δ^2
  let t n := crossoverRankOneWindingMean (L n) m
  let X (n : ℕ) := (Fin (L n) → ℝ)×(Fin (L n) → ℝ)
  let b (n : ℕ) (x : X n) := crossoverRankOneScalarReference (q n) (W n) x.1
  let y (n : ℕ) (x : X n) (i : Fin (L n)) := crossoverRankOneScalarReference (q n) (W n) x.2 i+t n
  let D (n : ℕ) (x : X n) := crossoverRankOneRegularSiteEdge (b n x) (y n x)
    (crossoverRankOneFiniteRegularMean (k n) (a n) (y n x)) (a n)
  have hA : 0<A := by unfold A; positivity
  have hP : 0≤P := by unfold P; positivity
  have hW : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hk)
  have hL : Tendsto (fun n ↦ (L n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_succ (l n)) hl)
  have ht : Tendsto t atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hL).const_mul (2*Real.pi*(m:ℝ))
    simpa only [t,crossoverRankOneWindingMean,div_eq_mul_inv,mul_zero,Function.comp_apply] using h
  have hQ : ∀ᶠ n in atTop, 0≤q n ∧ q n≤1-δ := hBulk.mono fun n hn ↦
    ⟨sq_nonneg _,by dsimp [q]; linarith only [hn]⟩
  have hAspect' : ∀ᶠ n in atTop, (L n:ℝ)/W n≤A :=
    (hAspect.abs.eventually_lt_const (show |τ|<A by unfold A; linarith)).mono
      (fun n hn ↦ (le_abs_self ((L n:ℝ)/W n)).trans hn.le)
  have hAsp : ∀ᶠ n in atTop, (L n:ℝ)≤A*W n := by
    filter_upwards [hAspect',hW.eventually_gt_atTop 0] with n hn hWn
    exact (div_le_iff₀ hWn).mp hn
  have hw : ∀ᶠ n in atTop, (∑ j ∈ Finset.range (L n), |w n j|)≤P := by
    filter_upwards [hQ] with n hn
    have hW₀ : (∑ j ∈ Finset.range (L n), |w₀ n j|)≤12/δ^2 := by
      simpa only [Nat.Ico_zero_eq_range,pow_zero,mul_one] using
        sum_abs_crossoverScalarARWeight_tail_le hn.1 hδ hδ₁ hn.2 (Nat.succ_pos _) (Nat.zero_le (L n))
    exact (sum_abs_crossoverPinnedScalarFilter_le (Nat.succ_pos _) (w₀ n)).trans
      ((mul_le_mul_of_nonneg_left hW₀ (by norm_num)).trans_eq (by unfold P; ring))
  obtain ⟨K,hK,HK⟩ := exists_integral_pow_crossoverRankOnePhysicalReciprocalJacobian_le hδ hδ₁ hA 1
  obtain ⟨ρ₀,r,C,hρ₀,hr₀,hr₁,hC,N,HD⟩ :=
    exists_norm_crossoverRankOneFinitePhysicalNormalFactor_sub_overlap_le hδ hδ₁
  have hRad : Tendsto (fun n ↦ r^(k n+1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀.le hr₁).comp
      (tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hk)
  change Tendsto (fun n ↦ (μ n).real
    {x | ε<‖crossoverRankOnePhysicalNormalFactor (a n) (b n x) (y n x) (D n x)-
        crossoverRankOnePhysicalSpatialOverlap (b n x) (y n x)‖}) atTop (𝓝 0)
  refine tendsto_order.2 ⟨fun p hp ↦ Eventually.of_forall fun _ ↦ hp.trans_le measureReal_nonneg,?_⟩
  intro p hp
  let M := 4*K/p
  have hM : 0<M := by unfold M; positivity
  have hKM : K/M=p/4 := by unfold M; field_simp [hK.ne',hp.ne']
  let ρ := min ρ₀ (ε/(2*C*M))
  have hρ : 0<ρ := lt_min hρ₀ (by positivity)
  have hρMC : C*M*(2*ρ)≤ε := by
    calc
      _ ≤ C*M*(2*(ε/(2*C*M))) := by gcongr; exact min_le_right _ _
      _ = ε := by field_simp [hC.ne',hM.ne']
  have hTail := tendsto_measureReal_crossoverRankOneReference_increment_tail L W t w
    hW hA.le hP (half_pos hρ) hAsp hw ht
  filter_upwards [hBulk,hQ,hAspect',hW.eventually_gt_atTop 0,(tendsto_atTop.1 hl) 2,(tendsto_atTop.1 hk) N,
    hTail.eventually_lt_const (show (0:ℝ)<p/2 by positivity),hRad.eventually_lt_const hρ]
    with n hn hqn hAn hWn hLn hKn hS hRn
  let B : Set (X n) := {x | ∃ i, ρ/2 < |b n x i| ∨ ρ/2 < |y n x i|}
  let H : Set (X n) := {x | M<crossoverRankOnePhysicalReciprocalJacobian (b n x)}
  have hSub : {x | ε<‖crossoverRankOnePhysicalNormalFactor (a n) (b n x) (y n x) (D n x)-
      crossoverRankOnePhysicalSpatialOverlap (b n x) (y n x)‖}⊆B∪H := by
    intro x hx
    by_contra h
    have hB : x∉B := fun hb ↦ h (Or.inl hb)
    have hJ : crossoverRankOnePhysicalReciprocalJacobian (b n x)≤M :=
      le_of_not_gt (fun hm ↦ h (Or.inr hm))
    have hSize (i : Fin (L n)) : |b n x i|+|y n x i|≤ρ :=
      by linarith only [le_of_not_gt (fun hi ↦ hB ⟨i,Or.inl hi⟩),
        le_of_not_gt (fun hi ↦ hB ⟨i,Or.inr hi⟩)]
    have hb : (∑ i, b n x i)=0 := sum_crossoverRankOneScalarReference _ _ _
    have hy : (∑ i, y n x i)=2*Real.pi*(m:ℝ) :=
      sum_crossoverRankOneReferenceIncrement_winding _ _ _ _
    have hD := HD (k n) hKn (l n) (by omega) (a n) hn (b n x) (y n x) m hb hy
      hρ.le (min_le_left _ _) hSize
    change ‖crossoverRankOnePhysicalNormalFactor (a n) (b n x) (y n x) (D n x)-
      crossoverRankOnePhysicalSpatialOverlap (b n x) (y n x)‖≤_ at hD
    have hE : C*crossoverRankOnePhysicalReciprocalJacobian (b n x)*(ρ+r^(k n+1))≤ε := by
      refine le_trans ?_ hρMC
      rw [two_mul]
      gcongr
    exact (not_le_of_gt hx) (hD.trans hE)
  obtain ⟨hI,hKi⟩ := HK (l:=l n) (by omega) hqn.1 hqn.2 hWn hAn
  simp only [pow_one] at hI hKi
  have hHigh := measureReal_crossoverRankOnePhysicalReciprocalJacobian_tail hM (ν n) hI hKi
  change (μ n).real H≤K/M at hHigh
  change (μ n).real B<p/2 at hS
  calc
    _ ≤ (μ n).real (B∪H) := measureReal_mono hSub
    _ ≤ (μ n).real B+(μ n).real H := measureReal_union_le B H
    _ < p := by linarith only [hS,hHigh,hKM,hp]

end NHBandPoisson
