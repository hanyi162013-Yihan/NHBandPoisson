module

public import NHBandPoisson.CrossoverRankOneRegularLikelihoodIntegral
public import NHBandPoisson.CrossoverRankOneRegularLikelihoodWindingBound
public import NHBandPoisson.CrossoverRankOneAdmissibleWindings

/-! The regular-chart integrals converge after summing over all
physical windings, for any bounded continuous test of the paths. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology BigOperators

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

def crossoverRankOneRegularWindingIntegral {l : ℕ} (ρ : ℝ) (k : ℕ) (a : ℂ) (φ : P × P → ℂ) : ℂ :=
  let ν := (crossoverRankOneInnovationLaw l).prod (crossoverRankOneInnovationLaw l)
  ∑' m : ℤ, (crossoverRankOneReferenceWindingWeight (‖a‖^2) ((k+1:ℕ):ℝ) (l+1) m:ℂ)*
    (∫ x, crossoverRankOneCutRegularTest (l:=l) ρ k a m φ x ∂ν.toMeasure)

def crossoverRankOneContinuumWindingIntegral (T : ℝ) (φ : P × P → ℂ) : ℂ :=
  let B := crossoverBrownianBridgePathLaw T
  ∑' m : ℤ, (crossoverGaussianWindingWeight T m:ℂ)*(-1:ℂ)^m*
    (∫ p : P × P, crossoverSpatialOverlapReadout unitIntervalPathMean p*φ p
      ∂(B.prod (B.map (fun f : P ↦ f+crossoverWindingPath m)) : Measure _))

theorem crossoverRankOneRegularWindingIntegral_eq_sum {l : ℕ} {ρ : ℝ} (hρ : ρ≤Real.pi)
    (k : ℕ) (a : ℂ) (φ : P × P → ℂ) :
    let ν := (crossoverRankOneInnovationLaw l).prod (crossoverRankOneInnovationLaw l)
    crossoverRankOneRegularWindingIntegral (l:=l) ρ k a φ =
      ∑ m ∈ crossoverRankOneAdmissibleWindings (l+1),
        (crossoverRankOneReferenceWindingWeight (‖a‖^2) ((k+1:ℕ):ℝ) (l+1) m:ℂ)*
          (∫ x, crossoverRankOneCutRegularTest (l:=l) ρ k a m φ x ∂ν.toMeasure) := by
  intro ν
  unfold crossoverRankOneRegularWindingIntegral
  apply tsum_eq_sum
  intro m hm
  have h : ∀ x : (Fin (l+1) → ℝ) × (Fin (l+1) → ℝ),
      x∉crossoverRankOneRegularChartReference ρ k a m := by
    intro x hx
    let w := crossoverPinnedScalarFilter (l+1) (crossoverScalarARWeight (‖a‖^2) (l+1))
    let W := ((k+1:ℕ):ℝ)
    let y i := crossoverRankOneReferenceIncrement w W false x i+crossoverRankOneWindingMean (l+1) m
    apply hm (mem_crossoverRankOneAdmissibleWindings y m (sum_crossoverRankOneReferenceIncrement_winding _ _ _ _) ?_)
    intro i
    exact ((le_add_of_nonneg_left (abs_nonneg
      (crossoverRankOneScalarReference (‖a‖^2) W x.1 i))).trans (hx i)).trans hρ
  have hU : ∀ x, crossoverRankOneCutRegularTest (l:=l) ρ k a m φ x=0 := by
    intro x
    unfold crossoverRankOneCutRegularTest crossoverRankOneCutRegularLikelihood crossoverRankOneCutScalarLikelihood
    rw [indicator_of_notMem (h x),zero_mul,zero_mul]
  simp only [hU,integral_zero,mul_zero]

set_option maxHeartbeats 2200000 in
theorem exists_tendsto_crossoverRankOneRegularWindingIntegral_varying_withLikelihood
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ → ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ n, δ≤1-‖a n‖^2)
    (l k : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n, 3≤l n+1)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((k n+1:ℕ):ℝ)) atTop (𝓝 τ)) :
    let T := 3*τ/(2*(1-‖a₀‖^2))
    let z := crossoverReferenceLowerAngularLimit (‖a₀‖^2) τ
    ∃ r c : ℝ, 0<r ∧ 0<c ∧
      CrossoverRankOneRegularLikelihoodLimit hδ hδ₁ τ a a₀ hA l k c ∧ ∀ {ρ : ℝ}, 0<ρ → ρ≤r →
      ∀ (φ : ℕ → P × P → ℂ) (ψ : P × P → ℂ),
        (∀ n, Measurable (φ n)) → Continuous ψ →
        (∀ (σ : ℕ → ℕ), Tendsto σ atTop atTop → ∀ {p : ℕ → P × P} {p₀ : P × P},
          Tendsto p atTop (𝓝 p₀) → Tendsto (fun n ↦ φ (σ n) (p n)) atTop (𝓝 (ψ p₀))) →
        ∀ {M : ℝ}, 0≤M → (∀ n p, ‖φ n p‖≤M) →
        Tendsto (fun n ↦ crossoverRankOneRegularWindingIntegral (l:=l n) ρ (k n) (a n) (φ n))
          atTop (𝓝 ((Complex.exp (z:ℂ)*(c:ℂ))*crossoverRankOneContinuumWindingIntegral T ψ)) := by
  intro T z
  let A := τ+1
  have hA₀ : 0<A := by unfold A; positivity
  obtain ⟨r₀,K,hr₀,hK,N,hW⟩ :=
    exists_integral_norm_crossoverRankOneCutRegularLikelihood_winding_le hδ hδ₁ hA₀
  obtain ⟨r₁,c,hr₁,hc,hLaw,hI⟩ := exists_tendsto_integral_crossoverRankOneCutRegularTest_varying_withLikelihood
    hδ hδ₁ hτ a a₀ ha hA hBulk l k hl hk hLen hAspect
  let r := min r₀ r₁
  refine ⟨r,c,lt_min hr₀ hr₁,hc,hLaw,?_⟩
  intro ρ hρ hCut φ ψ hφ hψ hSeq M hM hBd
  let B := crossoverBrownianBridgePathLaw T
  let μ n := ((crossoverRankOneInnovationLaw (l n)).prod (crossoverRankOneInnovationLaw (l n))).toMeasure
  let L n := l n+1
  let W n := ((k n+1:ℕ):ℝ)
  let q n := ‖a n‖^2
  let Q n := 3*((L n:ℝ)/W n)/(2*(1-q n))
  let V n m := crossoverRankOneCutRegularTest (l:=l n) ρ (k n) (a n) m (φ n)
  let F n m := (crossoverRankOneReferenceWindingWeight (q n) (W n) (L n) m:ℂ)*
    (∫ x, V n m x ∂μ n)
  let H m := ∫ p : P × P, crossoverSpatialOverlapReadout unitIntervalPathMean p*ψ p
    ∂(B.prod (B.map (fun f : P ↦ f+crossoverWindingPath m)) : Measure _)
  let G m := (crossoverGaussianWindingWeight T m:ℂ)*(-1:ℂ)^m*H m
  let C := Complex.exp (z:ℂ)*(c:ℂ)
  have hq₀ : 0<1-‖a₀‖^2 := hδ.trans_le hA
  have hT : 0<T := by unfold T; positivity
  have hQ : Tendsto Q atTop (𝓝 T) :=
    (hAspect.const_mul 3).div (((ha.norm.pow 2).const_sub 1).const_mul 2) (by positivity)
  have hF (m : ℤ) : Tendsto (fun n ↦ F n m) atTop (𝓝 (C*G m)) := by
    have h := hI hρ (hCut.trans (min_le_right _ _)) m φ ψ hφ hψ hSeq hM hBd
    have hG : Tendsto (fun n ↦ crossoverRankOneReferenceWindingWeight (q n) (W n) (L n) m)
        atTop (𝓝 (crossoverGaussianWindingWeight T m)) := by
      have H := (Real.continuous_exp.tendsto _).comp
        ((((tendsto_const_nhds (x:=2*Real.pi^2)).div hQ hT.ne').neg).mul_const ((m:ℝ)^2))
      change Tendsto (fun n ↦ crossoverGaussianWindingWeight (Q n) m) atTop
        (𝓝 (crossoverGaussianWindingWeight T m)) at H
      refine H.congr fun n ↦ (crossoverRankOneReferenceWindingWeight_eq _ _ _ _
        (by unfold q; linarith only [hδ,hBulk n]) (Nat.cast_pos.mpr (Nat.succ_pos _)) (Nat.succ_pos _)).symm
    have h' := (Complex.continuous_ofReal.continuousAt.tendsto.comp hG).mul h
    change Tendsto (fun n ↦ F n m) atTop
      (𝓝 ((crossoverGaussianWindingWeight T m:ℂ)*((Complex.exp (z:ℂ)*((-1:ℂ)^m*(c:ℂ)))*H m))) at h'
    convert h' using 1
    unfold C G
    ring
  have hSumm : Summable (fun m : ℤ ↦ (M*K)*crossoverGaussianWindingWeight (3*A/δ) m) :=
    (summable_crossoverGaussianWindingWeight (show 0<3*A/δ by positivity)).mul_left _
  have hDom : ∀ᶠ n in atTop, ∀ m : ℤ, ‖F n m‖≤(M*K)*crossoverGaussianWindingWeight (3*A/δ) m := by
    filter_upwards [(tendsto_atTop.1 hk) N,hAspect.eventually_le_const (lt_add_one τ)] with n hkN hRatio m
    obtain ⟨hU,hWb⟩ := hW (k n) hkN (l n) (hLen n) hRatio (a n) (hBulk n) m hρ
      (hCut.trans (min_le_left _ _))
    let U := crossoverRankOneCutRegularLikelihood (l:=l n) ρ (k n) (a n) m
    let ν := crossoverGaussianBlockLaw (l n+1)
    have hI' : Integrable U (μ n) := hU
    have hB (x : (Fin (L n) → ℝ) × (Fin (L n) → ℝ)) : ‖V n m x‖≤M*‖U x‖ := by
      unfold V crossoverRankOneCutRegularTest
      rw [norm_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (hBd n _) (norm_nonneg _)
    have hV : ‖∫ x, V n m x ∂μ n‖≤M*(∫ x, ‖U x‖ ∂μ n) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hI'.norm.const_mul M)
        (ae_of_all _ hB)).trans_eq ?_
      rw [integral_const_mul]
    let w := crossoverRankOneReferenceWindingWeight (q n) (W n) (L n) m
    have hw : 0≤w := Real.exp_nonneg _
    change ‖(w:ℂ)*(∫ x, V n m x ∂μ n)‖≤_
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hw]
    refine (mul_le_mul_of_nonneg_left hV hw).trans ?_
    change w*(∫ x, ‖U x‖ ∂μ n)≤K*crossoverGaussianWindingWeight (3*A/δ) m at hWb
    rw [mul_left_comm w M, mul_assoc]
    exact mul_le_mul_of_nonneg_left hWb hM
  have h := tendsto_tsum_of_dominated_convergence hSumm hF hDom
  rw [tsum_mul_left] at h
  exact h

theorem exists_tendsto_crossoverRankOneRegularWindingIntegral_varying
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ → ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ n, δ≤1-‖a n‖^2)
    (l k : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n, 3≤l n+1)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((k n+1:ℕ):ℝ)) atTop (𝓝 τ)) :
    let T := 3*τ/(2*(1-‖a₀‖^2))
    let z := crossoverReferenceLowerAngularLimit (‖a₀‖^2) τ
    ∃ r c : ℝ, 0<r ∧ 0<c ∧ ∀ {ρ : ℝ}, 0<ρ → ρ≤r →
      ∀ (φ : ℕ → P × P → ℂ) (ψ : P × P → ℂ),
        (∀ n, Measurable (φ n)) → Continuous ψ →
        (∀ (σ : ℕ → ℕ), Tendsto σ atTop atTop → ∀ {p : ℕ → P × P} {p₀ : P × P},
          Tendsto p atTop (𝓝 p₀) → Tendsto (fun n ↦ φ (σ n) (p n)) atTop (𝓝 (ψ p₀))) →
        ∀ {M : ℝ}, 0≤M → (∀ n p, ‖φ n p‖≤M) →
        Tendsto (fun n ↦ crossoverRankOneRegularWindingIntegral (l:=l n) ρ (k n) (a n) (φ n))
          atTop (𝓝 ((Complex.exp (z:ℂ)*(c:ℂ))*crossoverRankOneContinuumWindingIntegral T ψ)) := by
  obtain ⟨r,c,hr,hc,_,H⟩ := exists_tendsto_crossoverRankOneRegularWindingIntegral_varying_withLikelihood
    hδ hδ₁ hτ a a₀ ha hA hBulk l k hl hk hLen hAspect
  exact ⟨r,c,hr,hc,H⟩

set_option maxHeartbeats 2200000 in
theorem exists_tendsto_crossoverRankOneRegularWindingIntegral
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ → ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ n, δ≤1-‖a n‖^2)
    (l k : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n, 3≤l n+1)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((k n+1:ℕ):ℝ)) atTop (𝓝 τ)) :
    let T := 3*τ/(2*(1-‖a₀‖^2))
    let z := crossoverReferenceLowerAngularLimit (‖a₀‖^2) τ
    ∃ r c : ℝ, 0<r ∧ 0<c ∧ ∀ {ρ : ℝ}, 0<ρ → ρ≤r →
      ∀ (φ : P × P → ℂ), Continuous φ → ∀ {M : ℝ}, 0≤M → (∀ p, ‖φ p‖≤M) →
        Tendsto (fun n ↦ crossoverRankOneRegularWindingIntegral (l:=l n) ρ (k n) (a n) φ)
          atTop (𝓝 ((Complex.exp (z:ℂ)*(c:ℂ))*crossoverRankOneContinuumWindingIntegral T φ)) := by
  intro T z
  obtain ⟨r,c,hr,hc,H⟩ := exists_tendsto_crossoverRankOneRegularWindingIntegral_varying hδ hδ₁ hτ a a₀ ha hA hBulk l k hl hk hLen hAspect
  refine ⟨r,c,hr,hc,?_⟩
  intro ρ hρ hCut φ hφ M hM hBd
  exact H hρ hCut (fun _ ↦ φ) φ (fun _ ↦ hφ.measurable) hφ
    (fun _ _ _ _ h ↦ (hφ.tendsto _).comp h) hM (fun _ ↦ hBd)

end NHBandPoisson
