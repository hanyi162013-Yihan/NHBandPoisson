module

public import NHBandPoisson.CrossoverRankOneRegularWindingIntegral

/-! The exact ordinary radial product differs from its exponential
form by a uniformly vanishing relative error on the regular chart. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology BigOperators

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

def crossoverRankOneRegularRadialRatio {L : ℕ} (k : ℕ) (q : ℝ) (y : Fin L → ℝ) : ℂ :=
  let W := (k+1:ℝ)
  let T i := crossoverRankOneAngularFactor (y ((finRotate L).symm i)) (y i)
  (∏ i, crossoverRankOneRadialMoment k 0 W (q:ℂ) (T i))/
    (crossoverRankOneRadialCommonFactor k q^L*
      Complex.exp (∑ i, crossoverRankOneAngularLogWeight W q (T i)))

theorem measurable_crossoverRankOneRegularRadialRatio {L : ℕ} (k : ℕ) (q : ℝ) :
    Measurable (crossoverRankOneRegularRadialRatio (L:=L) k q) := by
  unfold crossoverRankOneRegularRadialRatio
  simp_rw [crossoverRankOneRadialMoment_zero_eq_polynomial]
  unfold crossoverRankOneRadialPolynomial crossoverRankOneAngularLogWeight crossoverRankOneAngularFactor
  fun_prop

def crossoverRankOneReferenceRadialRatio {l : ℕ} (k : ℕ) (a : ℂ) (m : ℤ)
    (x : (Fin (l+1) → ℝ) × (Fin (l+1) → ℝ)) : ℂ :=
  crossoverRankOneRegularRadialRatio k (‖a‖^2) (fun i ↦
    crossoverRankOneScalarReference (‖a‖^2) ((k+1:ℕ):ℝ) x.2 i+crossoverRankOneWindingMean (l+1) m)

theorem measurable_crossoverRankOneReferenceRadialRatio {l : ℕ} (k : ℕ) (a : ℂ) (m : ℤ) :
    Measurable (crossoverRankOneReferenceRadialRatio (l:=l) k a m) := by
  apply (measurable_crossoverRankOneRegularRadialRatio _ _).comp
  exact (continuous_pi fun i ↦
    (((continuous_apply i).comp (continuous_crossoverRankOneScalarReference _ _)).comp
      continuous_snd).add_const _).measurable

def crossoverRankOneExactRadialWindingIntegral {l : ℕ} (ρ : ℝ) (k : ℕ) (a : ℂ) (φ : P × P → ℂ) : ℂ :=
  let ν := (crossoverRankOneInnovationLaw l).prod (crossoverRankOneInnovationLaw l)
  ∑' m : ℤ, (crossoverRankOneReferenceWindingWeight (‖a‖^2) ((k+1:ℕ):ℝ) (l+1) m:ℂ)*
    (∫ x, crossoverRankOneCutRegularTest (l:=l) ρ k a m φ x*crossoverRankOneReferenceRadialRatio k a m x
      ∂ν.toMeasure)

set_option maxHeartbeats 2900000 in
theorem exists_tendsto_crossoverRankOneExactRadialWindingIntegral_varying_withLikelihood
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
        Tendsto (fun n ↦ crossoverRankOneExactRadialWindingIntegral (l:=l n) ρ (k n) (a n) (φ n))
          atTop (𝓝 ((Complex.exp (z:ℂ)*(c:ℂ))*crossoverRankOneContinuumWindingIntegral T ψ)) := by
  intro T z
  let A := τ+1
  have hA₀ : 0<A := by unfold A; positivity
  obtain ⟨r₀,K,hr₀,hK,N,hW⟩ :=
    exists_integral_norm_crossoverRankOneCutRegularLikelihood_winding_le hδ hδ₁ hA₀
  obtain ⟨r₁,c,hr₁,hc,hLaw,hL⟩ := exists_tendsto_crossoverRankOneRegularWindingIntegral_varying_withLikelihood
    hδ hδ₁ hτ a a₀ ha hA hBulk l k hl hk hLen hAspect
  obtain ⟨η,s,D,hη,hs,hs₁,hD,N₁,hRad⟩ := exists_crossoverRankOneRadialProduct_regular
    (sub_nonneg.mpr hδ₁) (sub_lt_self _ hδ)
  let r := min r₀ (min r₁ (η/2))
  refine ⟨r,c,lt_min hr₀ (lt_min hr₁ (half_pos hη)),hc,hLaw,?_⟩
  intro ρ hρ hCut φ ψ hφ hψ hSeq M hM hBd
  let μ n := ((crossoverRankOneInnovationLaw (l n)).prod (crossoverRankOneInnovationLaw (l n))).toMeasure
  let W n := ((k n+1:ℕ):ℝ)
  let Ω n := (Fin (l n+1) → ℝ) × (Fin (l n+1) → ℝ)
  let w n m := crossoverRankOneReferenceWindingWeight (‖a n‖^2) (W n) (l n+1) m
  let U n m := crossoverRankOneCutRegularLikelihood (l:=l n) ρ (k n) (a n) m
  let V n m := crossoverRankOneCutRegularTest (l:=l n) ρ (k n) (a n) m (φ n)
  let R n m := crossoverRankOneReferenceRadialRatio (l:=l n) (k n) (a n) m
  let E n m := (w n m:ℂ)*(∫ x, V n m x*(R n m x-1) ∂μ n)
  let F n m := (w n m:ℂ)*(∫ x, V n m x ∂μ n)
  let ε n := Real.exp (A*D*(W n*s^(k n+1)))-1
  let G m := (M*K)*crossoverGaussianWindingWeight (3*A/δ) m
  have hε : Tendsto ε atTop (𝓝 0) := by
    have h := (Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_crossoverRadialGeometricWidth k hk hs hs₁).const_mul (A*D))).sub_const 1
    rw [mul_zero,Real.exp_zero,sub_self] at h
    exact h
  have hG (m : ℤ) : 0≤G m := by unfold G crossoverGaussianWindingWeight; positivity
  have hGsum : Summable G :=
    (summable_crossoverGaussianWindingWeight (show 0<3*A/δ by positivity)).mul_left _
  have hCtrl : ∀ᶠ n in atTop, ∀ m : ℤ,
      Integrable (V n m) (μ n) ∧ Integrable (fun x ↦ V n m x*(R n m x-1)) (μ n) ∧
      ‖F n m‖≤G m ∧ ‖E n m‖≤ε n*G m := by
    filter_upwards [(tendsto_atTop.1 hk) N,(tendsto_atTop.1 hk) N₁,
      hAspect.eventually_le_const (lt_add_one τ)] with n hN hN₁ hAs m
    let chart := crossoverRankOneRegularChartReference (l:=l n) ρ (k n) (a n) m
    have hCut' : ρ≤η/2 := hCut.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hQ : ‖a n‖^2≤1-δ := by linarith only [hBulk n]
    have hWn : 0<W n := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hLenW : ((l n+1:ℕ):ℝ)≤A*W n := (div_le_iff₀ hWn).mp hAs
    have hε₀ : 0≤ε n := sub_nonneg.mpr (Real.one_le_exp (by positivity))
    have hR (x : Ω n) (hx : x∈chart) : ‖R n m x-1‖≤ε n := by
      let y (i : Fin (l n+1)) := crossoverRankOneScalarReference (‖a n‖^2) (W n) x.2 i+
        crossoverRankOneWindingMean (l n+1) m
      have hy (i : Fin (l n+1)) : |y i|≤ρ :=
        (le_add_of_nonneg_left (abs_nonneg (crossoverRankOneScalarReference (‖a n‖^2) (W n) x.1 i))).trans (hx i)
      have h := hRad (k n) hN₁ (sq_nonneg ‖a n‖) hQ (y ∘ (finRotate (l n+1)).symm) y
        (fun i ↦ (add_le_add (hy _) (hy i)).trans (by linarith only [hCut']))
      have h' : ‖R n m x-1‖≤Real.exp (((l n+1:ℕ):ℝ)*D*s^(k n+1))-1 := by
        dsimp only at h
        simp only [Fintype.card_fin,Function.comp_apply] at h
        change ‖crossoverRankOneRegularRadialRatio (k n) (‖a n‖^2) y-1‖≤_ at h
        exact h
      refine h'.trans (sub_le_sub_right (Real.exp_le_exp.mpr ?_) _)
      have he := mul_le_mul_of_nonneg_right hLenW (show 0≤D*s^(k n+1) by positivity)
      nlinarith only [he]
    obtain ⟨hU,hBound⟩ := hW (k n) hN (l n) (hLen n) hAs (a n) (hBulk n) m hρ
      (hCut.trans (min_le_left _ _))
    have hi : Integrable (U n m) (μ n) := hU
    have hV (x : Ω n) : ‖V n m x‖≤M*‖U n m x‖ := by
      unfold V crossoverRankOneCutRegularTest
      rw [norm_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (hBd n _) (norm_nonneg _)
    have hE (x : Ω n) : ‖V n m x*(R n m x-1)‖≤ε n*(M*‖U n m x‖) := by
      by_cases hx : x∈chart
      · rw [norm_mul,mul_comm]
        exact mul_le_mul (hR x hx) (hV x) (norm_nonneg _) hε₀
      · have hZ : V n m x=0 := by
          unfold V crossoverRankOneCutRegularTest crossoverRankOneCutRegularLikelihood
            crossoverRankOneCutScalarLikelihood
          rw [indicator_of_notMem hx,zero_mul,zero_mul]
        rw [hZ,zero_mul,norm_zero]
        positivity
    have hVi := measurable_crossoverRankOneCutRegularTest (hLen n) ρ (k n) (a n) m (hφ n)
    have hI₁ := hi.norm.const_mul M
    have hI₂ := hI₁.const_mul (ε n)
    have hUi : Integrable (V n m) (μ n) := hI₁.mono' hVi.aestronglyMeasurable (ae_of_all _ hV)
    have hEi : Integrable (fun x ↦ V n m x*(R n m x-1)) (μ n) :=
      hI₂.mono' (hVi.mul ((measurable_crossoverRankOneReferenceRadialRatio _ _ _).sub_const _)).aestronglyMeasurable
        (ae_of_all _ hE)
    have hw : 0≤w n m := Real.exp_nonneg _
    have hNI (f : Ω n → ℂ) (d : ℝ) (hd : 0≤d) (hdf : ∀ x, ‖f x‖≤d*(M*‖U n m x‖)) :
        ‖(w n m:ℂ)*(∫ x, f x ∂μ n)‖≤d*G m := by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hw]
      refine (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
        (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hI₁.const_mul d) (ae_of_all _ hdf))) hw).trans ?_
      rw [integral_const_mul,integral_const_mul]
      change w n m*(∫ x, ‖U n m x‖ ∂μ n)≤K*crossoverGaussianWindingWeight (3*A/δ) m at hBound
      calc
        _ = d*(M*(w n m*(∫ x, ‖U n m x‖ ∂μ n))) := by ring
        _ ≤ d*(M*(K*crossoverGaussianWindingWeight (3*A/δ) m)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBound hM) hd
        _ = _ := by unfold G; ring
    exact ⟨hUi,hEi,(hNI (V n m) 1 zero_le_one
      (by simpa only [one_mul] using hV)).trans_eq (one_mul _),
      hNI _ (ε n) hε₀ hE⟩
  have hE₀ (m : ℤ) : Tendsto (fun n ↦ E n m) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h := hε.mul_const (G m)
    rw [zero_mul] at h
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (hCtrl.mono fun _ hn ↦ (hn m).2.2.2) h
  have hESum : Tendsto (fun n ↦ ∑' m, E n m) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence hGsum hE₀ ?_
    · simpa only [tsum_zero] using h
    · filter_upwards [hCtrl,hε.eventually_lt_const zero_lt_one] with n hn he m
      exact (hn m).2.2.2.trans (mul_le_of_le_one_left (hG m) he.le)
  have h := (hL hρ (hCut.trans ((min_le_right _ _).trans (min_le_left _ _))) φ ψ hφ hψ hSeq hM hBd).add hESum
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hCtrl,hε.eventually_lt_const zero_lt_one] with n hn he
  change (∑' m, F n m)+(∑' m, E n m)=_
  have hFS : Summable (F n) := hGsum.of_norm_bounded fun m ↦ (hn m).2.2.1
  have hES : Summable (E n) := hGsum.of_norm_bounded fun m ↦
    (hn m).2.2.2.trans (mul_le_of_le_one_left (hG m) he.le)
  rw [← hFS.tsum_add hES]
  apply tsum_congr
  intro m
  obtain ⟨hI,hI',_,_⟩ := hn m
  unfold F E
  rw [← mul_add,← integral_add hI hI']
  congr 1
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    change V n m x+V n m x*(R n m x-1)=V n m x*R n m x
    ring)

theorem exists_tendsto_crossoverRankOneExactRadialWindingIntegral_varying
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
        Tendsto (fun n ↦ crossoverRankOneExactRadialWindingIntegral (l:=l n) ρ (k n) (a n) (φ n))
          atTop (𝓝 ((Complex.exp (z:ℂ)*(c:ℂ))*crossoverRankOneContinuumWindingIntegral T ψ)) := by
  obtain ⟨r,c,hr,hc,_,H⟩ := exists_tendsto_crossoverRankOneExactRadialWindingIntegral_varying_withLikelihood
    hδ hδ₁ hτ a a₀ ha hA hBulk l k hl hk hLen hAspect
  exact ⟨r,c,hr,hc,H⟩

set_option maxHeartbeats 2900000 in
theorem exists_tendsto_crossoverRankOneExactRadialWindingIntegral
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
        Tendsto (fun n ↦ crossoverRankOneExactRadialWindingIntegral (l:=l n) ρ (k n) (a n) φ)
          atTop (𝓝 ((Complex.exp (z:ℂ)*(c:ℂ))*crossoverRankOneContinuumWindingIntegral T φ)) := by
  intro T z
  obtain ⟨r,c,hr,hc,H⟩ := exists_tendsto_crossoverRankOneExactRadialWindingIntegral_varying hδ hδ₁ hτ a a₀ ha hA hBulk l k hl hk hLen hAspect
  refine ⟨r,c,hr,hc,?_⟩
  intro ρ hρ hCut φ hφ M hM hBd
  exact H hρ hCut (fun _ ↦ φ) φ (fun _ ↦ hφ.measurable) hφ
    (fun _ _ _ _ h ↦ (hφ.tendsto _).comp h) hM (fun _ ↦ hBd)

end NHBandPoisson
