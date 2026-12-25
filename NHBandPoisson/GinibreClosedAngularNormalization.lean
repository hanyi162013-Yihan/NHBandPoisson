module

public import NHBandPoisson.GinibreClosedAngularSpectralComparison
public import NHBandPoisson.GinibreClosedAngularEndpointComparison
public import NHBandPoisson.GinibreClosedAngularReality
public import NHBandPoisson.GinibreFlatCompactPrecisionComparison

/-! The real unmarked angular integral in the retained chart has the
pinned Gaussian normalization and the flat-compact ratio. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" j "]" => ComplexUnitary (Fin j)
local notation "H[" j "]" => complexUnitaryHaar (Fin j)

private theorem ginibre_abs_mul_sub_one_le {v w a b h : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hh : 0≤h) (hh₁ : h≤1)
    (hv : |v-1|≤a*h) (hw : |w-1|≤b*h) :
    |v*w-1|≤(a+b+a*b)*h := by
  rw [show v*w-1=(v-1+w-1)+(v-1)*(w-1) by ring]
  have hSum : |v-1+w-1|≤|v-1|+|w-1| := by
    rw [show v-1+w-1=(v-1)+(w-1) by ring]
    exact abs_add_le _ _
  have hMul : |(v-1)*(w-1)|≤(a*h)*(b*h) := by
    rw [abs_mul]
    exact mul_le_mul hv hw (abs_nonneg _) (mul_nonneg ha hh)
  calc
    _ ≤ (a*h+b*h)+(a*h)*(b*h) := (abs_add_le _ _).trans
      (add_le_add (hSum.trans (add_le_add hv hw)) hMul)
    _ = (a+b)*h+(a*b)*(h*h) := by ring
    _ ≤ (a+b)*h+(a*b)*h := add_le_add_right
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hh hh₁) (mul_nonneg ha hb)) _
    _ = _ := by ring

private theorem ginibre_abs_mean_re_sub_one_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℂ} (hf : Integrable f μ) :
    |(∫ x, f x ∂μ).re-1|≤∫ x, |(f x).re-1| ∂μ := by
  have hRe : (∫ x, (f x).re ∂μ)=(∫ x, f x ∂μ).re := integral_re hf
  have hi : Integrable (fun x ↦ (f x).re) μ := Complex.reCLM.integrable_comp hf
  calc
    _ = |∫ x, (f x).re-1 ∂μ| := by
      rw [integral_sub hi (integrable_const 1),hRe]
      simp
    _ ≤ _ := abs_integral_le_integral_abs

set_option maxHeartbeats 7500000 in
theorem exists_ginibreClosedAngularNormalization (k : ℕ) (hk : 0<k)
    {qMax : ℝ} (hq₀ : 0≤qMax) (hq₁ : qMax<1) :
    ∃ R ε η C : ℝ, 0<R ∧ 0<ε ∧ 0<η ∧ 0<C ∧
      ∀ l W : ℕ, 1≤l → 2*k<W → (l+1:ℝ)/(W:ℝ)≤η → ∀ q ∈ Icc (0:ℝ) qMax,
      let p := (finRotate (l+1)).symm
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      let A := ginibreCyclicCoordinateTransfer (k:=k) p β₀ β₁
      let E := @ginibreProductExponential k (Fin (l+1)) _
      let S := ginibreCyclicTransferDomain (k:=k) (J:=Fin (l+1)) R
      let Δ := (ginibreAngularHessianNonconstant l q).det.re
      ∃ (F : (Fin (l+1) → G[k]) → ℂ) (U Z : ℝ), Continuous F ∧ F.support⊆E '' S ∧
        (∀ x∈S, F (E x)=(ginibreAngularHeatCutoff ε (E (A x)):ℂ)*
          Complex.exp (ginibreCyclicOrdinaryAngularAction p W q (ginibreCyclicCoordinateMatrix x))) ∧
        0<Z ∧ ginibreFlatCompactNormalization (l+1) k (W-k)=(Z:ℂ) ∧
        (∫ x : Fin l → G[k], F (ginibreClosedIncrements x) ∂Measure.pi (fun _ : Fin l ↦ H[k]))=(U:ℂ) ∧
        |U/ginibreAngularGaussianVolume k l q W-1|≤C*((l+1:ℝ)/(W:ℝ)) ∧
        |U/(Δ^(-((k:ℝ)^2/2))*Z)-1|≤C*((l+1:ℝ)/(W:ℝ)) := by
  obtain ⟨R₀,hR₀,hReality⟩ := exists_ginibreClosedAngularCutoffIntegral_im_eq_zero k hq₀ hq₁
  obtain ⟨R,ε,T₁,A,hR,hRle,hε,hT₁,hA,hComparison⟩ :=
    exists_ginibreClosedAngularSpectralComparison k hk hq₀ hq₁ (show (1:ℝ)≤1 from le_rfl) hR₀
  obtain ⟨T₂,B,hT₂,hB,hEndpoint⟩ := exists_ginibreAngularEndpointComparison k
  obtain ⟨T₃,D,hT₃,hD,hFlat⟩ := exists_ginibreFlatCompactPrecisionComparison k
  let b := 3/(2*(1-qMax))
  have hb : 0<b := by unfold b; positivity
  let η := min 1 (min (T₁/b) (min (T₂/b) T₃))
  let s := A*(b+1)
  let r := B*b
  let K := s+r+s*r
  let C := K+D+K*D
  have hs : 0<s := by unfold s; positivity
  have hr : 0<r := by unfold r; positivity
  have hK : 0<K := by unfold K; positivity
  refine ⟨R,ε,η,C,hR,hε,lt_min zero_lt_one (lt_min (div_pos hT₁ hb) (lt_min (div_pos hT₂ hb) hT₃)),
    by unfold C; positivity,?_⟩
  intro l W hl hW hSmall q hq p β₀ β₁ T E S Δ
  let h := (l+1:ℝ)/(W:ℝ)
  let τ := 3/(2*(W:ℝ)*(1-q))
  let t := (l+1:ℝ)*τ
  let d := (β₁^(l+1)-(-β₀)^(l+1))^(k*k)
  let ν := ginibreSpectralHeatBridge k τ l
  let H := ginibreUnitarySpectralHeatPeak k t/(d*(ginibreHeatGaussianPrefactor k τ)^(l+1))
  let V := ginibreAngularGaussianVolume k l q W
  have hW₀ : 0<W := by omega
  have hW' : 0<(W:ℝ) := by exact_mod_cast hW₀
  have hq' : 0<1-q := sub_pos.mpr (hq.2.trans_lt hq₁)
  have hτ : 0<τ := by unfold τ; positivity
  have h₀ : 0≤h := by unfold h; positivity
  have h₁ : h≤1 := hSmall.trans (min_le_left _ _)
  have ht : t≤b*h := by
    have hτb : τ≤b/(W:ℝ) := by
      have he : τ=3/(2*(1-q))/(W:ℝ) := by
        rw [div_div]
        unfold τ
        congr 1
        ring
      rw [he]
      exact div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [hq.2])) hW'.le
    exact (mul_le_mul_of_nonneg_left hτb (by positivity : 0≤(l+1:ℝ))).trans_eq (by unfold b h; ring)
  have hTime₁ : t≤T₁ := by
    apply ht.trans
    rw [mul_comm b h]
    exact (le_div_iff₀ hb).mp (hSmall.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hTime₂ : t≤T₂ := by
    apply ht.trans
    rw [mul_comm b h]
    exact (le_div_iff₀ hb).mp (hSmall.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hTime₃ : h≤T₃ := hSmall.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  let : IsProbabilityMeasure ν := isProbabilityMeasure_ginibreSpectralHeatBridge k hτ l
  obtain ⟨F,u,θ,hF,hSupp,hOn,_,_,_,hM,_,hMean,hFheat⟩ := hComparison l hl q hq W hW' hTime₁
  let M (x : Fin (l+1) → G[k]) := (ginibreAngularHeatCutoff ε x:ℂ)*
    ginibreComplexAngularMultiplier (u x) (θ x)
  let m := (∫ x, M x ∂ν).re
  let U := H*m
  obtain ⟨hV,hH,hPref⟩ := hEndpoint l q W hq.1 (hq.2.trans_lt hq₁) hW' hTime₂
  obtain ⟨Z,hZ,hZeq,hZrel⟩ := hFlat W l hW hTime₃
  have hFI :
      (∫ x : Fin l → G[k], F (ginibreClosedIncrements x) ∂Measure.pi (fun _ : Fin l ↦ H[k]))=
        (H:ℂ)*(∫ x, M x ∂ν) := hFheat
  have hR := hReality l q hq R hRle W (by omega) ε F hF hSupp hOn
  rw [hFI,Complex.im_ofReal_mul] at hR
  have hIm : (∫ x, M x ∂ν).im=0 := (mul_eq_zero.mp hR).resolve_left hH.ne'
  have hId : (∫ x, M x ∂ν)=(m:ℂ) := by
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im,hIm]
  have hUEq :
      (∫ x : Fin l → G[k], F (ginibreClosedIncrements x) ∂Measure.pi (fun _ : Fin l ↦ H[k]))=
        (U:ℂ) := by rw [hFI,hId,← Complex.ofReal_mul]
  have hm : |m-1|≤s*h := (ginibre_abs_mean_re_sub_one_le hM).trans
    (hMean.trans ((mul_le_mul_of_nonneg_left (add_le_add_left ht h) hA.le).trans_eq
      (by unfold s; ring)))
  have hPref' : |H/V-1|≤r*h := hPref.trans ((mul_le_mul_of_nonneg_left ht hB.le).trans_eq
    (by unfold r; ring))
  have hUrel : |U/V-1|≤K*h := by
    have he : U/V=(H/V)*m := by unfold U; ring
    rw [he]
    exact ginibre_abs_mul_sub_one_le hr.le hs.le h₀ h₁ hPref' hm |>.trans_eq (by unfold K; ring)
  have hUV : U/(Δ^(-((k:ℝ)^2/2))*Z)=(U/V)*(ginibreFlatCompactGaussianPrefactor W (l+1) k/Z) := by
    let a := Δ^(-((k:ℝ)^2/2))
    let Y := ginibreFlatCompactGaussianPrefactor W (l+1) k
    have hVeq : V=a*Y := by
      unfold V a Y ginibreAngularGaussianVolume ginibreFlatCompactGaussianPrefactor
      rw [Nat.add_sub_cancel, mul_assoc]
    have hPos : a*Y≠0 := hVeq ▸ hV.ne'
    have ha : a≠0 := fun e ↦ hPos (by rw [e,zero_mul])
    have hY : Y≠0 := fun e ↦ hPos (by rw [e,mul_zero])
    change U/(a*Z)=(U/V)*(Y/Z)
    rw [hVeq]
    field_simp
  refine ⟨F,U,Z,hF,hSupp,hOn,hZ,hZeq,hUEq,
    hUrel.trans (mul_le_mul_of_nonneg_right (by unfold C; nlinarith [mul_nonneg hK.le hD.le]) h₀),?_⟩
  rw [hUV]
  exact ginibre_abs_mul_sub_one_le hK.le hD.le h₀ h₁ hUrel hZrel

end NHBandPoisson
