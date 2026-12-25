module

public import NHBandPoisson.GinibreHaarRadialTubeTail
public import NHBandPoisson.GinibreRadialContourInverseWidth

/-! The translated radial tube contributes at most one inverse width
to the finite divided density on the entire microscopic window. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 7000000 in
theorem exists_ginibreMicroscopicHaarTranslatedTubeError_le_inverse_width
    {δ V : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hV : 0≤V) (k : ℕ) :
    ∃ Θ>0,∀ {r : ℝ},0<r →
    ∃ η W₀ : ℝ,0<η ∧ 1≤W₀ ∧
      ∀ {l n m : ℕ},3≤l+1 →
      let W := k+1+n
      W₀≤(W:ℝ) → (l+1:ℝ)/W≤η →
      ∀ (d : (Fin (k+1)⊕Fin m)≃Site W (l+1))
        (p : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
        (a : ℂ),δ≤1-‖a‖^2 → ∀ u : Fin (k+1)→ℂ,‖u‖≤V → ∀ θ≤Θ^2,
        let z (i : Fin (k+1)) := crossoverMicroscopicTestPoint ((l+1:ℕ):ℝ) W a (u i)
        ginibreSchurHaarTranslatedTubeError d p z r θ≤ENNReal.ofReal ((W:ℝ)⁻¹) := by
  have hδ₂ : 0<δ/2 := half_pos hδ
  have hδ₂' : δ/2≤1 := by linarith only [hδ,hδ']
  obtain ⟨Θ,hΘ,H₁⟩ := exists_ginibreSchurHaarTranslatedTubeError_le_exp (k:=k) hδ₂ hδ₂'
  refine ⟨Θ,hΘ,?_⟩
  intro r hr
  obtain ⟨σ,B,W₁,hσ,_,_,H₁⟩ := H₁ hr
  obtain ⟨W₂,H₂⟩ := exists_ginibreMicroscopicBulkRadius hδ hδ' hV (k+1)
  obtain ⟨W₃,H₃⟩ := exists_ginibreRetainedMicroscopicParameters hδ (lt_min hΘ zero_lt_one) hV (k+1)
  let D := (3*(k+1:ℝ)+4*(k+1:ℝ)^5)*V
  obtain ⟨η₁,W₄,hη₁,hW₄,H₄⟩ := exists_ginibreRadial_scaled_error_le_inverse_width (k+1) (C:=B) (D:=D) hσ
  let b := 16*(k+1)*(k+1)
  let η₂ := ((b:ℝ))⁻¹
  have hb : 0<(b:ℝ) := by unfold b; positivity
  let W₅ := max (max (W₁:ℝ) (W₂:ℝ)) (max (W₃:ℝ) (4*(k+1:ℝ)/3+1))
  refine ⟨min η₁ η₂,max W₄ W₅,lt_min hη₁ (inv_pos.mpr hb),hW₄.trans (le_max_left _ _),?_⟩
  intro l n m hL W hWide hRatio d p a ha u hu θ hθ z
  let L := ((l+1:ℕ):ℝ)
  let ρ := V/Real.sqrt ((W:ℝ)*L)
  let q := ginibreSchurGeometricSquaredRadius z
  have hW : 0<W := by unfold W; omega
  have hw : 0<(W:ℝ) := Nat.cast_pos.mpr hW
  have hL₁ : 1≤L := by unfold L; exact_mod_cast Nat.succ_pos l
  have hWide' : W₅≤(W:ℝ) := (le_max_right _ _).trans hWide
  have hW₂ : W₂≤W := Nat.cast_le.mp ((le_max_right _ _).trans ((le_max_left _ _).trans hWide'))
  have hW₃ : W₃≤W := Nat.cast_le.mp ((le_max_left _ _).trans ((le_max_right _ _).trans hWide'))
  obtain ⟨ha₁,he,he',hz,hNear⟩ := H₂ (L:=l+1) (W:=W) (by omega) hW₂ hW a ha u hu
  have hq : q≤1-δ/2 := ((ginibreSchurGeometricSquaredRadius_bounds (Nat.succ_pos k) z (sq_nonneg (0:ℝ))
    (sq_nonneg (‖a‖+ρ)) (fun i ↦ ⟨by simp, pow_le_pow_left₀ (norm_nonneg _) (hz i) _⟩)).2).trans he'
  have hz₁ (i : Fin (k+1)) : ‖z i‖≤1 := (hz i).trans (by nlinarith only [he,he',hδ])
  have ha₂ : ‖a‖^2≤1-δ/2 := by linarith only [ha,hδ]
  have hρ : 0≤ρ := div_nonneg hV (Real.sqrt_nonneg _)
  obtain ⟨_,hBound,_,_,_,_,_,_,_⟩ := H₃ (L:=l+1) (W:=W) (by omega) hW₃ hW a ha u hu
  have hρEq : ρ=(Real.sqrt (L*(W:ℝ)))⁻¹*V := by unfold ρ; rw [mul_comm (W:ℝ),div_eq_inv_mul]
  rw [← hρEq] at hBound
  have hρ₁ : ρ≤1 := hBound.trans (min_le_right _ _)
  have hρθ : ρ≤Θ := hBound.trans (min_le_left _ _)
  have hW₁ : W₁≤W := Nat.cast_le.mp ((le_max_left _ _).trans ((le_max_left _ _).trans hWide'))
  have hWidth : 4*(k+1:ℝ)/3+1≤(W:ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hWide')
  have hRatio₂ : L/(W:ℝ)≤1/(b:ℝ) := by
    simpa only [L,Nat.cast_succ,η₂,one_div] using hRatio.trans (min_le_right _ _)
  have hm : (L/(W:ℝ))*(b:ℝ)≤1 := (le_div_iff₀ hb).mp hRatio₂
  have hDeg₀ : L*(b:ℝ)≤(W:ℝ) := by
    have h : (L*(b:ℝ))/(W:ℝ)≤1 := by simpa only [div_mul_eq_mul_div] using hm
    simpa only [one_mul] using (div_le_iff₀ hw).mp h
  have hDeg₁ : (l+1)*b≤W := by unfold L at hDeg₀; exact_mod_cast hDeg₀
  have hDeg : 4*(2*ginibreRingSpecialDimension (k+1) l)≤W := by
    have hE : 4*(2*ginibreRingSpecialDimension (k+1) l)=l*b := by
      unfold ginibreRingSpecialDimension b
      ring
    rw [hE]
    exact (Nat.mul_le_mul_right b (Nat.le_succ l)).trans hDeg₁
  have hRaw := H₁ hL hW₁ hDeg hWidth d p z a hz₁ ha₂ hq hρ
    (fun i ↦ by rw [min_eq_right hρθ]; exact hNear i) hθ
  have hGeo : ‖a‖^2-q≤3*ρ := by
    have h := neg_le_of_abs_le (abs_ginibreSchurGeometricSquaredRadius_sub_le (Nat.succ_pos k) z a hρ hNear)
    have h' : ‖a‖^2-q≤ρ*(2*‖a‖+ρ) := by linarith only [h]
    refine h'.trans ((mul_le_mul_of_nonneg_left ?_ hρ).trans_eq (mul_comm _ _))
    linarith only [ha₁,hρ₁]
  have hS : (W:ℝ)*L*ρ=V*Real.sqrt ((W:ℝ)*L) := by
    have hWL : 0<(W:ℝ)*L := mul_pos hw (zero_lt_one.trans_le hL₁)
    have hs := Real.sqrt_pos.mpr hWL
    unfold ρ
    rw [← mul_div_assoc, mul_comm ((W:ℝ)*L) V, mul_div_assoc,
      show ((W:ℝ)*L)/Real.sqrt ((W:ℝ)*L)=Real.sqrt ((W:ℝ)*L) by
        apply (div_eq_iff hs.ne').mpr
        rw [← pow_two,Real.sq_sqrt hWL.le]]
  have hCost : (k+1:ℝ)*((W:ℝ)*L)*(‖a‖^2-q)+4*(k+1:ℝ)^5*((W:ℝ)*L)*ρ≤
      D*Real.sqrt ((W:ℝ)*L) := by
    refine (add_le_add (mul_le_mul_of_nonneg_left hGeo (by positivity)) le_rfl).trans_eq ?_
    calc
      _ = (3*(k+1:ℝ)+4*(k+1:ℝ)^5)*((W:ℝ)*L*ρ) := by ring
      _ = _ := by rw [hS]; unfold D; ring
  refine hRaw.trans (ENNReal.ofReal_le_ofReal ?_)
  apply le_trans _ (H₄ W L hL₁ ((le_max_left _ _).trans hWide)
    (by simpa only [L,Nat.cast_succ] using hRatio.trans (min_le_left _ _)))
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  linarith only [hCost]

end NHBandPoisson
