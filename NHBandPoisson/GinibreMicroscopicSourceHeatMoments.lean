module

public import NHBandPoisson.GinibreSpectralBridgeTotalEnergy
public import NHBandPoisson.GinibreSpectralBridgeWindowMoments

/-! A microscopic-source remainder dominated by the normalized heat
energy has the expected small moments and bounded exponential moments. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

set_option maxHeartbeats 2300000 in
theorem ginibre_smallObservable_moments_of_exp_envelope
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (g : Ω → ℝ) (hg : ∀ x, 0≤g x)
    {a B δ P : ℝ} (ha : 0<a) (hδ : 0≤δ) (hP : 0≤P) (hScale : P*δ≤a)
    (hExp : (∫⁻ x, ENNReal.ofReal (Real.exp (a*g x)) ∂μ)≤ENNReal.ofReal B)
    (f : Ω → ℂ) (hf : ∀ x, ‖f x‖≤δ*(1+g x)) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (P*‖f x‖)) ∂μ)≤ENNReal.ofReal (Real.exp a*B) ∧
    ∀ j : ℕ, (∫⁻ x, ENNReal.ofReal (‖f x‖^j) ∂μ)≤
      ENNReal.ofReal (((j.factorial:ℝ)*(1/a)^j*Real.exp a*B)*δ^j) := by
  let z (x : Ω) := ENNReal.ofReal (Real.exp (a*g x))
  have hMul (D : ℝ) (hD : 0≤D) :
      (∫⁻ x, ENNReal.ofReal D*z x ∂μ)≤ENNReal.ofReal (D*B) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul hD]
    exact mul_le_mul' le_rfl hExp
  constructor
  · refine (lintegral_mono (g:=fun x ↦ ENNReal.ofReal (Real.exp a)*z x) ?_).trans
      (hMul _ (Real.exp_nonneg _))
    intro x
    have hX : 0≤1+g x := by linarith [hg x]
    have h : P*‖f x‖≤a+a*g x := by
      calc
        _ ≤ P*(δ*(1+g x)) := mul_le_mul_of_nonneg_left (hf x) hP
        _ = (P*δ)*(1+g x) := by ring
        _ ≤ a*(1+g x) := mul_le_mul_of_nonneg_right hScale hX
        _ = _ := by ring
    change ENNReal.ofReal (Real.exp (P*‖f x‖))≤ENNReal.ofReal (Real.exp a)*
      ENNReal.ofReal (Real.exp (a*g x))
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h)
  · intro j
    let D := δ^j*((j.factorial:ℝ)*(1/a)^j)*Real.exp a
    have hD : 0≤D := by unfold D; positivity
    have hh (x : Ω) : ‖f x‖^j≤D*Real.exp (a*g x) := by
      have hx : 0≤1+g x := by linarith [hg x]
      have he := ginibre_energy_pow_le_exp zero_lt_one ha hx j
      rw [div_one,show a*(1+g x)=a+a*g x by ring,Real.exp_add] at he
      calc
        _ ≤ (δ*(1+g x))^j := pow_le_pow_left₀ (norm_nonneg _) (hf x) j
        _ = δ^j*(1+g x)^j := mul_pow _ _ _
        _ ≤ δ^j*(((j.factorial:ℝ)*(1/a)^j)*(Real.exp a*Real.exp (a*g x))) :=
          mul_le_mul_of_nonneg_left he (pow_nonneg hδ _)
        _ = _ := by unfold D; ring
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal D*z x ∂μ := lintegral_mono (fun x ↦ by
        unfold z
        rw [← ENNReal.ofReal_mul hD]
        exact ENNReal.ofReal_le_ofReal (hh x))
      _ ≤ ENNReal.ofReal (D*B) := hMul D hD
      _ = _ := by unfold D; congr 1; ring

set_option maxHeartbeats 2000000 in
theorem exists_ginibreMicroscopicSourceHeatMoments (k : ℕ) (hk : 0<k) {K P : ℝ}
    (hK : 0<K) (hP : 0<P) :
    ∃ T η C : ℝ, 0<T ∧ 0<η ∧ 0<C ∧ ∀ τ W : ℝ, 0<τ → 0<W →
      ∀ l : ℕ, 1≤l → (l+1:ℝ)*τ≤T → (l+1:ℝ)/W≤η →
      let ν := ginibreSpectralHeatBridge k τ l
      let h := Real.sqrt ((l+1:ℝ)/W)
      let Q (x : Fin (l+1) → ComplexUnitary (Fin k)) :=
        (∑ i, ginibreAngularStepEnergy (x i))/((l+1:ℝ)*τ)
      ∀ f : (Fin (l+1) → ComplexUnitary (Fin k)) → ℂ,
      (∀ x, ‖f x‖≤K*h*(1+Q x)) →
      (∫⁻ x, ENNReal.ofReal (Real.exp (P*‖f x‖)) ∂ν)≤ENNReal.ofReal C ∧
      ∀ j : ℕ, (∫⁻ x, ENNReal.ofReal (‖f x‖^j) ∂ν)≤
        ENNReal.ofReal ((j.factorial:ℝ)*C^j*C*h^j) := by
  obtain ⟨T,a,B,hT,ha,hB,hEnergy⟩ := exists_ginibreSpectralHeatBridge_total_energy_exponential_le k hk
  let η := (a/(P*K))^2
  let C := max (Real.exp a*B) (K/a)
  have hη : 0<η := by unfold η; positivity
  have hC : 0<C := (by positivity : 0<Real.exp a*B).trans_le (le_max_left _ _)
  refine ⟨T,η,C,hT,hη,hC,?_⟩
  intro τ W hτ hW l hl hSmall hWidth ν h Q f hf
  have hQ (x : Fin (l+1) → ComplexUnitary (Fin k)) : 0≤Q x :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ ginibreAngularStepEnergy_nonneg (x i)) (by positivity)
  have hScale : P*(K*h)≤a := by
    have h' := Real.sqrt_le_sqrt hWidth
    rw [show Real.sqrt η=a/(P*K) from Real.sqrt_sq (by positivity)] at h'
    have he := (le_div_iff₀ (show 0<P*K by positivity)).mp h'
    exact he.trans_eq' (by ring)
  have hE : (∫⁻ x, ENNReal.ofReal (Real.exp (a*Q x)) ∂ν)≤ENNReal.ofReal B := by
    have he (x : Fin (l+1) → ComplexUnitary (Fin k)) : a*Q x=
        a*(∑ i, ginibreAngularStepEnergy (x i))/((l+1:ℝ)*τ) := by unfold Q; ring
    simp_rw [he]
    exact hEnergy τ hτ l hl hSmall
  obtain ⟨he,hm⟩ := ginibre_smallObservable_moments_of_exp_envelope Q hQ ha
    (show 0≤K*h by positivity) hP.le hScale hE f hf
  refine ⟨he.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)),?_⟩
  intro j
  refine (hm j).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ = (j.factorial:ℝ)*(K/a)^j*(Real.exp a*B)*h^j := by
      simp only [mul_pow,div_pow,one_pow]
      ring
    _ ≤ _ := by
      have h₁ : K/a≤C := le_max_right _ _
      have h₂ : Real.exp a*B≤C := le_max_left _ _
      gcongr

end NHBandPoisson
