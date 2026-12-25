module

public import NHBandPoisson.SingleCutDiskGapRate
public import NHBandPoisson.SingleCutRectangleLimit
public import NHBandPoisson.OpenChainPoissonLimit

/-! The single seam changes the Laplace functional of a Lipschitz
test by at most the single-cut bandwidth ratio times a test factor. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal NNReal BigOperators

namespace NHBandPoisson

set_option maxHeartbeats 950000 in
theorem integral_cutPair_unfoldedDiskCount_le_density {W L : ℕ}
    (hW : 0<W) (hL : 0<L) {c C s R : ℝ} (hc : 0<c) (hC : 0≤C) (hs : 0<s) (hR : 0≤R)
    (hSN : c*((W*L:ℕ):ℝ)≤s^2) (z : ℂ)
    (hRing : ∀ w∈ball z (R/s),finiteRingDensity W L w≤ENNReal.ofReal C)
    (hOpen : ∀ w∈ball z (R/s),finiteOpenDensity W L w≤ENNReal.ofReal C) :
    let X (A : BandMatrix W L) := fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)
    let Y (A : BandMatrix W L) := X (cutPeriodicWrap A)
    (∫ A,configurationDiskCount (X A) 0 R+configurationDiskCount (Y A) 0 R ∂matrixLaw W L)≤
      (2*C/c)*Real.pi*R^2 := by
  intro X Y
  let N : ℝ := ((W*L:ℕ):ℝ)
  let r := R/s
  have hN : 0<N := by
    change (0:ℝ)<((W*L:ℕ):ℝ)
    exact_mod_cast Nat.mul_pos hW hL
  have hr : 0≤r := div_nonneg hR hs.le
  have hRadius : r^2≤R^2/(c*N) := by
    unfold r
    rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hc hN) hSN
  have hV : volume.real (ball z r)=Real.pi*r^2 := by
    rw [Measure.real,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hr,
      ENNReal.coe_toReal,NNReal.coe_real_pi,mul_comm]
  have he (A : BandMatrix W L) : configurationDiskCount (X A) 0 R=(eigenvalueCountIn A (ball z r):ℝ) := by
    simpa only [zero_div,add_zero] using configurationDiskCount_unfolded_eq_eigenvalueCountIn A hs z 0 R
  simp_rw [show Y=X ∘ cutPeriodicWrap from rfl,Function.comp_apply,he]
  have hBound := integral_cutPair_eigenvalueCountIn_le_of_density hW hL measurableSet_ball
    measure_ball_lt_top.ne hC hRing hOpen
  rw [hV] at hBound
  calc
    _≤2*C*N*(Real.pi*r^2) := hBound
    _≤2*C*N*(Real.pi*(R^2/(c*N))) := by gcongr
    _=_ := by field_simp [hc.ne',hN.ne']

/-- Quantitative comparison of the periodic and open Laplace functionals
using the same unfolding density for both matrices. -/
def BulkCutPairLipschitzLaplaceRate (ν : ℕ→ℂ→ℝ) : Prop :=
  ∀ δ R : ℝ,0<δ → δ<1 → 0<R → ∃ C>0,
    ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop → SingleCutBandwidthScale W L →
      ∀ᶠ n in atTop,∀ z∈bulk δ,∀ {f : ℂ→ℝ} {K : ℝ≥0},
        LipschitzWith K f → HasCompactSupport f → (∀ w,0≤f w) → (∀ w,f w≠0→‖w‖<R) →
        |ringSpectralLaplace ν (W n) (L n) z f-openSpectralLaplace ν (W n) (L n) z f|≤
          C*(1+(K:ℝ)+(∫ w,f w))*singleCutBandwidthRatio (W n) (W n*L n)

set_option maxHeartbeats 1800000 in
theorem bulkCutPairLipschitzLaplaceRate_of_bulkLower {ν : ℕ→ℂ→ℝ}
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤ν W z) :
    BulkCutPairLipschitzLaplaceRate ν := by
  intro δ R hδ hδ' hR
  obtain ⟨c,hc,hLower⟩ := hLower δ hδ hδ'
  obtain ⟨A,hA,b,hb,hGap⟩ := exists_cutPair_unfoldedDiskGap_rate hδ hδ' (p:=3) (by norm_num) hc hLower
  obtain ⟨C,hC,hDensity⟩ := exists_uniform_eventually_cutPair_density_upper hδ hδ'
  let T := R+1
  let m := (2*C/c)*Real.pi*T^2
  let B := (A+b)/Real.pi
  let J := 1+m+B
  have hT : 0<T := by unfold T; positivity
  have hm : 0≤m := by unfold m; positivity
  have hB : 0≤B := by unfold B; positivity
  have hJ : 0<J := by unfold J; positivity
  refine ⟨J,hJ,?_⟩
  intro W L hW hL hN hScale
  let N (n : ℕ) := W n*L n
  let t (n : ℕ) := Real.sqrt ((N n:ℝ)*c)
  obtain ⟨ht,htTop,_⟩ := singleCut_unfoldingScale hc W L (fun _ ↦ c) hW hL (fun _ ↦ le_rfl) hN hScale
  have hLog : Tendsto (fun n ↦ Real.log (N n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  filter_upwards [htTop.eventually_ge_atTop (8*T/δ),hLog.eventually_ge_atTop 1,
    hDensity W L hW hL hN hScale,hGap W L hW hL hN hScale T hT] with n htBig hLog₁ hDen hGapN
  intro z hz f K hf hfCpt hf₀ hSupp
  let s := Real.sqrt ((N n:ℝ)*ν (W n) z)
  let r := (N n:ℝ)⁻¹
  let β := singleCutBandwidthRatio (W n) (N n)
  let Δ := A*r^2*β+b*(N n:ℝ)^(-(3:ℝ))
  let F := ∫ w,f w
  let μ := matrixLaw (W n) (L n)
  let Z := cutPeriodicWrap (W:=W n) (ℓ:=L n)
  let X (A' : BandMatrix (W n) (L n)) := fun j ↦ (s:ℂ)*(orderedEigenvalues A' j-z)
  let Y := X ∘ Z
  have hW₀ : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hL₀ : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hN₀ : 0<(N n:ℝ) := by
    change (0:ℝ)<((W n*L n:ℕ):ℝ)
    exact_mod_cast Nat.mul_pos hW₀ hL₀
  have hN₁ : 1≤(N n:ℝ) := by
    change (1:ℝ)≤((W n*L n:ℕ):ℝ)
    exact_mod_cast Nat.succ_le_iff.mpr (Nat.mul_pos hW₀ hL₀)
  have hr : 0<r := inv_pos.mpr hN₀
  have hr₁ : r≤1 := inv_le_one_of_one_le₀ hN₁
  have hν := hLower _ (hW n) z hz
  have htS : t n≤s := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hν hN₀.le)
  have hs : 0<s := (ht n).trans_le htS
  have hSN : c*(N n:ℝ)≤s^2 := by
    have he : s^2=(N n:ℝ)*ν (W n) z := Real.sq_sqrt (mul_nonneg hN₀.le (hc.le.trans hν))
    rw [he,mul_comm c]
    exact mul_le_mul_of_nonneg_left hν hN₀.le
  have hZ : MeasurePreserving Z μ (openMatrixLaw (W n) (L n)) :=
    measurePreserving_cutPeriodicWrap _ _
  have hX : Measurable X := measurable_unfoldedRingEigenvalues s z
  have hY : Measurable Y := hX.comp hZ.measurable
  have hDiff (w : ℂ) (hw : f w≠0) :
      (∫ A',|configurationDiskCount (X A') w r-configurationDiskCount (Y A') w r| ∂μ)≤Δ :=
    hGapN z hz w r hr.le (add_le_add (hSupp w hw).le hr₁)
  have hGeo : (‖(0:ℂ)‖+(R+r))/s≤δ/8 := by
    simp only [norm_zero,zero_add]
    apply (div_le_iff₀ hs).mpr
    have he := (div_le_iff₀ hδ).mp (htBig.trans htS)
    change 8*(R+1)≤s*δ at he
    linarith
  have hClosed : closedBall z ((R+r)/s)⊆bulk (δ/2) := by
    simpa only [zero_div,add_zero] using unfolded_closedBall_subset_bulk hδ hδ'.le hs hz hGeo
  have hMass : (∫ A',configurationDiskCount (X A') 0 (R+r)+configurationDiskCount (Y A') 0 (R+r) ∂μ)≤m := by
    have he := integral_cutPair_unfoldedDiskCount_le_density hW₀ hL₀ hc hC hs (add_nonneg hR.le hr.le) hSN z
      (fun w hw ↦ (hDen w (hClosed (ball_subset_closedBall hw))).1)
      (fun w hw ↦ (hDen w (hClosed (ball_subset_closedBall hw))).2)
    refine he.trans ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (add_nonneg hR.le hr.le) (add_le_add le_rfl hr₁) 2) (by positivity)
  have hF (w : ℂ) (hw : R<‖w‖) : f w=0 := by
    by_contra hn
    exact (hSupp w hn).not_ge hw.le
  have he := abs_configurationLaplace_sub_le_of_diskComparison μ hX hY hf.continuous hfCpt hf₀ hr
    (mul_nonneg K.coe_nonneg hr.le) hF (abs_diskSmoothedTest_sub_le_of_lipschitz hf hfCpt hr) hMass hDiff
  have hMap : (∫ A',Real.exp (-(∑ j,f (Y A' j))) ∂μ)=openSpectralLaplace ν (W n) (L n) z f := by
    let g (A' : BandMatrix (W n) (L n)) := Real.exp (-(∑ j,f (X A' j)))
    have hgm : Integrable g (openMatrixLaw (W n) (L n)) :=
      integrable_configurationLaplace _ hX hf.continuous.measurable hf₀
    change (∫ A',g (Z A') ∂μ)=∫ A',g A' ∂openMatrixLaw (W n) (L n)
    rw [← hZ.map_eq,integral_map hZ.measurable.aemeasurable]
    exact hZ.map_eq ▸ hgm.aestronglyMeasurable
  rw [hMap] at he
  simp_rw [abs_of_nonneg (hf₀ _)] at he
  have hInv : r≤β := inv_size_le_singleCutBandwidthRatio (hW n) hLog₁
  have hβ : 0≤β := hr.le.trans hInv
  have hF₀ : 0≤F := integral_nonneg hf₀
  have hSmo : (K:ℝ)*r*m≤(m*(K:ℝ))*β :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hInv K.coe_nonneg) hm).trans_eq (by ring)
  have hΔ' : (Real.pi*r^2)⁻¹*Δ=(A/Real.pi)*β+(b/Real.pi)*r := by
    unfold Δ r
    rw [Real.rpow_neg hN₀.le,Real.rpow_ofNat]
    field_simp [Real.pi_ne_zero,hN₀.ne']
  have hCut : (Real.pi*r^2)⁻¹*(F*Δ)≤(B*F)*β := by
    rw [show (Real.pi*r^2)⁻¹*(F*Δ)=F*((Real.pi*r^2)⁻¹*Δ) by ring,hΔ']
    exact (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hInv (by positivity))) hF₀).trans_eq (by unfold B; ring)
  change |ringSpectralLaplace ν (W n) (L n) z f-openSpectralLaplace ν (W n) (L n) z f|≤
    (K:ℝ)*r*m+(Real.pi*r^2)⁻¹*(F*Δ) at he
  refine he.trans ((add_le_add hSmo hCut).trans ?_)
  change _≤J*(1+(K:ℝ)+F)*β
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ hβ
  have hJM : m≤J := by unfold J; linarith
  have hJB : B≤J := by unfold J; linarith
  exact (add_le_add (mul_le_mul_of_nonneg_right hJM K.coe_nonneg)
    (mul_le_mul_of_nonneg_right hJB hF₀)).trans (by
      have hOne : J*(1+(K:ℝ)+F)=J+J*(K:ℝ)+J*F := by ring
      rw [hOne]
      linarith)

end NHBandPoisson
