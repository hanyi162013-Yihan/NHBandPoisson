module

public import NHBandPoisson.GinibreHeatAngularNormalization
public import NHBandPoisson.GinibreCyclicHeatChartCover

/-! The heat endpoint constant, together with the exact angular
Jacobian, is relatively close to the pinned Gaussian volume. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

def ginibreAngularGaussianVolume (k l : ℕ) (q W : ℝ) : ℝ :=
  let p := (k:ℝ)^2/2
  ((ginibreAngularHessianNonconstant l q).det.re)^(-p)*
    ((l+1:ℕ):ℝ)^p*(ginibreFlatCompactVolumeConstant k*(2*Real.pi/W)^p)^l

set_option maxHeartbeats 2600000 in
theorem exists_ginibreAngularEndpointComparison (k : ℕ) :
    ∃ T C : ℝ, 0<T ∧ 0<C ∧ ∀ (l : ℕ) (q W : ℝ), 0≤q → q<1 → 0<W →
      let τ := 3/(2*W*(1-q))
      let t := (l+1:ℝ)*τ
      t≤T →
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      let d := (β₁^(l+1)-(-β₀)^(l+1))^(k*k)
      let V := ginibreAngularGaussianVolume k l q W
      let H := ginibreUnitarySpectralHeatPeak k t/(d*(ginibreHeatGaussianPrefactor k τ)^(l+1))
      0<V ∧ 0<H ∧ |H/V-1|≤C*t := by
  obtain ⟨T,C,hT,hC,hPeak⟩ := exists_ginibreHeatPeak_euclidean_relative k
  refine ⟨T,C,hT,hC,?_⟩
  intro l q W hq hb hW τ t hTime β₀ β₁ d V H
  let a := 2*(1-q)/3
  let δ := β₁^(l+1)-(-β₀)^(l+1)
  let p := (k:ℝ)^2/2
  let g (s : ℝ) := ginibreFlatCompactVolumeConstant k*(2*Real.pi*s)^p
  have hq' : 0<1-q := sub_pos.mpr hb
  have ha : 0<a := by unfold a; positivity
  have hδ : 0<δ := by
    have h := ginibreCyclicAngularLinearJacobian_pos 1 l hq hb
    simpa only [Nat.mul_one,pow_one] using h
  have hτ : 0<τ := by unfold τ; positivity
  have ht : 0<t := by unfold t; positivity
  have hd : 0<d := pow_pos hδ _
  have hG (s : ℝ) (hs : 0<s) : 0<g s := by
    unfold g ginibreFlatCompactVolumeConstant
    positivity
  have heτ : 1/(W*a)=τ := by unfold a τ; field_simp [hW.ne',hq'.ne']
  have hV : δ^(-(k:ℝ)^2)*(g τ)^(l+1)/(g t)=V := by
    have he := ginibreFilteredAngularGaussianVolume_eq l k W a δ hW ha hδ
    dsimp only at he
    rw [heτ] at he
    unfold V ginibreAngularGaussianVolume
    have hDet : (ginibreAngularHessianNonconstant l q).det.re=((l+1:ℕ):ℝ)^2*a^l*δ^2 := by
      have h := det_ginibreAngularHessianNonconstant_eq_filter l q hq hb
      dsimp only at h
      rw [det_ginibreCyclicFilterMatrix] at h
      exact congrArg Complex.re h
    rw [hDet]
    simpa only [g,p,t,Nat.cast_add,Nat.cast_one] using he
  have hL : 0<V :=
    hV ▸ div_pos (mul_pos (Real.rpow_pos_of_pos hδ _) (pow_pos (hG τ hτ) _)) (hG t ht)
  have hJ : δ^(-(k:ℝ)^2)=d⁻¹ := by
    rw [Real.rpow_neg hδ.le]
    have he : (k:ℝ)^2=((k*k:ℕ):ℝ) := by push_cast; ring
    rw [he,Real.rpow_natCast]
  have hEq : H/V=g t*ginibreUnitarySpectralHeatPeak k t := by
    unfold H
    rw [ginibreHeatGaussianPrefactor_eq_haarVolume k τ hτ]
    change ginibreUnitarySpectralHeatPeak k t/(d*(g τ)⁻¹^(l+1))/V=_
    rw [← hV,hJ,inv_pow]
    have hgτ : g τ≠0 := (hG τ hτ).ne'
    have hgt : g t≠0 := (hG t ht).ne'
    field_simp
  have hH : 0<H := by
    unfold H
    exact div_pos (ginibreUnitarySpectralHeatPeak_pos k t ht)
      (mul_pos hd (pow_pos (ginibreHeatGaussianPrefactor_pos k τ hτ) _))
  refine ⟨hL,hH,?_⟩
  rw [hEq]
  exact hPeak t ht hTime

end NHBandPoisson
