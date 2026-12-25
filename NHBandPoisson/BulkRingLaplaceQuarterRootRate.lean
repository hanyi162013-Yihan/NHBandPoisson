module

public import NHBandPoisson.BulkRingLaplacePoissonRate
public import NHBandPoisson.PoissonQuarterRootScale

/-! The periodic Lipschitz Laplace error is at most a constant
times the fourth root of the bandwidth ratio in Theorem 1.4. -/

@[expose] public section

open MeasureTheory Filter Metric Set
open scoped Topology NNReal

namespace NHBandPoisson

def BulkLaplaceQuarterRootRate (F : ℕ→ℕ→ℂ→(ℂ→ℝ)→ℝ) : Prop :=
  ∀ δ R : ℝ,0<δ → δ<1 → 0<R → ∃ C>0,
    ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∀ᶠ n in atTop,∀ z∈bulk δ,∀ {f : ℂ→ℝ} {K : ℝ≥0},
        LipschitzWith K f → HasCompactSupport f → (∀ w,0≤f w) → (∀ w,f w≠0→‖w‖<R) →
        |F (W n) (L n) z f-unitPlanarPoissonLaplace f|≤
          C*(1+(K:ℝ)+(∫ w,f w))*poissonBandwidthRatio (W n) (W n*L n)^(1/4:ℝ)

abbrev BulkRingLaplaceQuarterRootRate : Prop :=
  BulkLaplaceQuarterRootRate (ringSpectralLaplace bulkMeanDensityLimit)

private theorem integral_linearizedTest_le {f : ℂ→ℝ} (hf : Continuous f) (hCpt : HasCompactSupport f) :
    (∫ w,1-Real.exp (-f w))≤∫ w,f w := by
  let g (w : ℂ) := 1-Real.exp (-f w)
  have hg : Continuous g := continuous_const.sub (Real.continuous_exp.comp hf.neg)
  have hgCpt : HasCompactSupport g := by
    refine hCpt.of_isClosed_subset isClosed_closure (closure_mono ?_)
    intro w hw
    apply Function.mem_support.mpr
    intro hz
    exact (Function.mem_support.mp hw) (by simp [g,hz])
  apply integral_mono (hg.integrable_of_hasCompactSupport hgCpt) (hf.integrable_of_hasCompactSupport hCpt)
  intro w
  change 1-Real.exp (-f w)≤f w
  linarith only [Real.add_one_le_exp (-f w)]

set_option maxHeartbeats 1600000 in
theorem bulkRingLaplaceQuarterRootRate_of_finite (hFinite : BulkRingLaplacePoissonRate) :
    BulkRingLaplaceQuarterRootRate := by
  intro δ R hδ hδ' hR
  obtain ⟨c,hc,C,hC,D,hD,A,hA,α,hα,a,ha,b,hb,M,hFinite⟩ := hFinite δ hδ hδ'
  let T := R+1
  let V := Real.pi*R^2/c
  let E := (3*A+(992*Real.exp 24/3)*C*(8/δ)*(T*Real.sqrt (2/c)))/c
  let m₀ := (1+E+C/c)*Real.pi*T^2
  let B := (8*C/c)*(a+2)+b/Real.pi
  let G := 4*(C*V)^2+2*D*V*Real.sqrt (R/Real.sqrt c)
  let J := 1+2*m₀+2*B+G+E
  have hT : 0≤T := by unfold T; positivity
  have hE : 0≤E := by unfold E T; positivity
  have hM₀ : 0≤m₀ := by unfold m₀; positivity
  have hB : 0≤B := by unfold B; positivity
  have hG : 0≤G := by unfold G V; positivity
  have hJ : 0<J := by unfold J; positivity
  refine ⟨J,hJ,?_⟩
  intro W L hW hL hN hScale
  filter_upwards [eventually_poissonQuarterRoot_conditions ha hα hδ (c:=c) T M W L hW hL hN hScale] with n hn
  obtain ⟨hL₆,hN₄,hLog,hCollar,hMin,hMax,hM,hβ,hαβ,hSmall⟩ := hn
  intro z hz f K hf hfCpt hf₀ hSupp
  let N := W n*L n
  let k := poissonPathBlocks N
  let h := poissonCollarBlocks a (W n) N
  let β := poissonBandwidthRatio (W n) N
  let γ := Real.sqrt (Real.sqrt β)
  let q := (W n:ℝ)*(k:ℝ)/(N:ℝ)
  let χ := Real.sqrt ((R/Real.sqrt c)*(Real.sqrt (2*q)*Real.log (2*(N:ℝ))))
  let η := (A*(W n:ℝ)^636*(Real.exp (-α*(L n:ℝ)/W n)+2*Real.exp (-α*(k:ℝ)/W n))+
    (992*Real.exp 24/3)*C*(8/δ)*(T*Real.sqrt (q/c)))/c
  let m := (1+η+C/c)*Real.pi*T^2
  let F := ∫ w,f w
  let Λ := ∫ w,1-Real.exp (-f w)
  have hF : 0≤F := integral_nonneg hf₀
  have hΛ : 0≤Λ := integral_nonneg (fun w ↦
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf₀ w))))
  have hΛF : Λ≤F := integral_linearizedTest_le hf.continuous hfCpt
  have hW₀ : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hL₀ : 0<L n := (by decide : 0<6).trans_le hL₆
  have hβ₀ : 0≤β := poissonBandwidthRatio_nonneg (W n) ((by decide : 1≤4).trans hN₄)
  have hγ₀ : 0≤γ := Real.sqrt_nonneg _
  have hγ₁ : γ≤1 := (roots_le_quarterRoot hβ₀ hβ).2.2
  have hNr : 0≤(N:ℝ) := Nat.cast_nonneg _
  obtain ⟨hHK,hq,hχ,hInv,_,hη⟩ := poissonErrors_le_bandwidthQuarterRoot ha.le hα hc hC hA.le
    hδ hR.le hT hW₀ hL₀ hN₄ hLog hMax hβ hαβ
  have hm : m≤m₀ := by
    unfold m m₀
    have he : η≤E := hη.trans (mul_le_of_le_one_right hE hγ₁)
    gcongr
  have hSmooth : 2*(K:ℝ)*m/(N:ℝ)≤(2*m₀*(K:ℝ))*γ := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hm (by positivity)) hInv
      (inv_nonneg.mpr hNr) (by positivity)).trans_eq (by ring)
  have hCut : (8*C/c)*((h:ℝ)/(k:ℝ))+b/(Real.pi*(N:ℝ))≤B*γ := by
    rw [show b/(Real.pi*(N:ℝ))=(b/Real.pi)*(N:ℝ)⁻¹ by ring]
    exact (add_le_add (mul_le_mul_of_nonneg_left hHK (by positivity))
      (mul_le_mul_of_nonneg_left hInv (by positivity))).trans_eq (by unfold B; ring)
  have hCoupling : (F+Λ)*((8*C/c)*((h:ℝ)/(k:ℝ))+b/(Real.pi*(N:ℝ)))≤(2*B*F)*γ := by
    have he : F+Λ≤2*F := by linarith only [hΛF]
    exact (mul_le_mul he hCut (by positivity) (by positivity)).trans_eq (by ring)
  have hMoments : 2*(C*V)^2*q+D*V*χ≤G*γ :=
    (add_le_add (mul_le_mul_of_nonneg_left hq (by positivity))
      (mul_le_mul_of_nonneg_left hχ (by unfold V; positivity))).trans_eq (by unfold G; ring)
  have hDensity : η*Λ≤(E*F)*γ :=
    (mul_le_mul hη hΛF hΛ (mul_nonneg hE hγ₀)).trans_eq (by ring)
  have hErr := hFinite (W n) (L n) hW₀ hL₆ hCollar hMin hMax hM hR hSmall z hz hf hfCpt hf₀ hSupp
  change |ringSpectralLaplace bulkMeanDensityLimit (W n) (L n) z f-unitPlanarPoissonLaplace f|≤
    2*(K:ℝ)*m/(N:ℝ)+(F+Λ)*((8*C/c)*((h:ℝ)/(k:ℝ))+b/(Real.pi*(N:ℝ)))+
    2*(C*V)^2*q+D*V*χ+η*Λ at hErr
  rw [← sqrt_sqrt_eq_rpow_quarter hβ₀]
  change _≤J*(1+(K:ℝ)+F)*γ
  refine hErr.trans ?_
  have hG' : 2*(C*V)^2*q+D*V*χ≤G*γ := hMoments
  have hTotal : 2*(K:ℝ)*m/(N:ℝ)+(F+Λ)*((8*C/c)*((h:ℝ)/(k:ℝ))+b/(Real.pi*(N:ℝ)))+
    2*(C*V)^2*q+D*V*χ+η*Λ≤(2*m₀*(K:ℝ)+(2*B*F+E*F)+G)*γ := by
    linarith only [hSmooth,hCoupling,hG',hDensity,show
      (2*m₀*(K:ℝ)+(2*B*F+E*F)+G)*γ=
        (2*m₀*(K:ℝ))*γ+(2*B*F)*γ+G*γ+(E*F)*γ by ring]
  apply hTotal.trans
  apply mul_le_mul_of_nonneg_right _ hγ₀
  have hB₁ : 2*m₀≤J := by unfold J; linarith
  have hB₂ : 2*B+E≤J := by unfold J; linarith
  have hB₃ : G≤J := by unfold J; linarith
  have ht := add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right hB₁ K.coe_nonneg) (mul_le_mul_of_nonneg_right hB₂ hF)) hB₃
  exact (le_of_eq (show 2*m₀*(K:ℝ)+(2*B*F+E*F)+G=2*m₀*(K:ℝ)+(2*B+E)*F+G by ring)).trans
    (ht.trans_eq (by ring))

end NHBandPoisson
