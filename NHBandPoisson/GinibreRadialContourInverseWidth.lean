module

public import NHBandPoisson.GinibreRadialContourNormalization
public import NHBandPoisson.GinibreMicroscopicBulkRadius
public import NHBandPoisson.GinibreOutsideChartMicroscopicRadius

/-! The original Haar integral of the radial contour replacement
error vanishes uniformly over a fixed microscopic spectral window. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

private theorem exists_ginibre_radial_exp_small {σ C D : ℝ} (hσ : 0<σ) :
    ∃ η>0,∀ {W L : ℝ},0<W → 0<L → L/W≤η →
      C*L+D*Real.sqrt (W*L)≤(σ/2)*W := by
  let g (x : ℝ) := C*x+D*Real.sqrt x
  have hg : Continuous g := by unfold g; fun_prop
  have h₀ : g 0=0 := by simp [g]
  have hNear : ∀ᶠ x : ℝ in 𝓝 0,g x<σ/2 := by
    have h := hg.continuousAt.tendsto (x:=0)
    rw [h₀] at h
    exact h.eventually (Iio_mem_nhds (half_pos hσ))
  obtain ⟨r,hr,H⟩ := Metric.eventually_nhds_iff_ball.mp hNear
  refine ⟨r/2,half_pos hr,?_⟩
  intro W L hW hL hR
  have hx : 0≤L/W := div_nonneg hL.le hW.le
  have hb : L/W∈Metric.ball 0 r := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hx]
    exact hR.trans_lt (half_lt_self hr)
  have hs : Real.sqrt (W*L)=W*Real.sqrt (L/W) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (mul_nonneg hW.le hL.le),mul_pow,Real.sq_sqrt hx]
    field_simp
  have he : C*L+D*Real.sqrt (W*L)=W*g (L/W) := by
    rw [hs]
    unfold g
    field_simp
  rw [he,mul_comm (σ/2)]
  exact mul_le_mul_of_nonneg_left (H _ hb).le hW.le

theorem exists_ginibreRadial_scaled_error_le_inverse_width
    (k : ℕ) {σ C D : ℝ} (hσ : 0<σ) :
    ∃ η W₀ : ℝ,0<η ∧ 1≤W₀ ∧ ∀ (W : ℕ) (L : ℝ),1≤L → W₀≤(W:ℝ) → L/W≤η →
      ((W:ℝ)*L)^(k*k)*Real.exp (-σ*(W:ℝ)+C*L+D*Real.sqrt ((W:ℝ)*L))≤(W:ℝ)⁻¹ := by
  obtain ⟨η₁,hη₁,H₁⟩ := exists_ginibre_radial_exp_small (C:=C) (D:=D) hσ
  obtain ⟨η₂,W₀,hη₂,hW₀,H₂⟩ := exists_ginibreOutsideChart_microscopic_radius_absorbed
    (C:=0) (R:=0) (half_pos hσ) le_rfl 1 (k*k) (by decide)
  refine ⟨min η₁ η₂,W₀,lt_min hη₁ hη₂,hW₀,?_⟩
  intro W L hL hW hRatio
  have hw : 0<(W:ℝ) := zero_lt_one.trans_le (hW₀.trans hW)
  have hS := H₁ hw (zero_lt_one.trans_le hL) (hRatio.trans (min_le_left _ _))
  have hExp : -σ*(W:ℝ)+C*L+D*Real.sqrt ((W:ℝ)*L)≤-(σ/2)*(W:ℝ) := by linarith only [hS]
  have hLimit := H₂ (W:=W) (L:=L) hW hL (hRatio.trans (min_le_right _ _)) (e:=0) le_rfl
    (0:ℂ) (fun _ : Fin 1 ↦ (0:ℂ)) (by simp) (by simp) (by simp)
  have hBound : Real.exp (-(σ/2)*(W:ℝ))*((W:ℝ)*L)^(k*k)≤(W:ℝ)⁻¹ := by
    simpa [ginibreSchurGeometricSquaredRadius] using hLimit
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by positivity)).trans
    ((mul_comm _ _).le.trans hBound)

set_option maxHeartbeats 10000000 in
theorem exists_ginibreMicroscopicRadialContourError_le_inverse_width
    {δ V : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hV : 0≤V) (k : ℕ) (hk : 0<k) :
    ∃ Θ η W₀ : ℝ,0<Θ ∧ 0<η ∧ 1≤W₀ ∧
      ∀ {l n m : ℕ},3≤l+1 →
      let W := k+n
      W₀≤(W:ℝ) → (l+1:ℝ)/W≤η →
      ∀ (d : (Fin k⊕Fin m)≃Site W (l+1))
        (p : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
        (a : ℂ),δ≤1-‖a‖^2 → ∀ u : Fin k→ℂ,‖u‖≤V →
        ∀ θ≤Θ^2,
        let z (j : Fin k) := crossoverMicroscopicTestPoint ((l+1:ℕ):ℝ) W a (u j)
        ginibreSchurHaarRadialContourError d p z θ≤ENNReal.ofReal ((W:ℝ)⁻¹) := by
  have hδ₂ : 0<δ/2 := half_pos hδ
  have hδ₂' : δ/2≤1 := by linarith
  obtain ⟨Θ,σ,C,W₁,hΘ,hσ,_,hW₁,H⟩ := exists_ginibreSchurHaarRadialContourError_le_exp hδ₂ hδ₂' hk
  obtain ⟨W₂,H₂⟩ := exists_ginibreMicroscopicBulkRadius hδ hδ' hV k
  obtain ⟨W₃,H₃⟩ := exists_ginibreRetainedMicroscopicParameters hδ (lt_min hΘ zero_lt_one) hV k
  let D := (3*(k:ℝ)+4*(k:ℝ)^5)*V
  obtain ⟨η₁,hη₁,H₄⟩ := exists_ginibre_radial_exp_small (C:=C) (D:=D) hσ
  obtain ⟨η₂,W₄,hη₂,hW₄,H₅⟩ := exists_ginibreOutsideChart_microscopic_radius_absorbed
    (C:=0) (R:=0) (half_pos hσ) le_rfl 1 (k*k) (by decide)
  let E := max (max (W₁:ℝ) (W₂:ℝ)) (max (W₃:ℝ) (max ((4*(k*k):ℕ):ℝ) (4*(k:ℝ)/3+1)))
  refine ⟨Θ,min η₁ η₂,max W₄ E,hΘ,lt_min hη₁ hη₂,hW₄.trans (le_max_left _ _),?_⟩
  intro l n m hL W hWide hRatio d p a ha u hu θ hθ z
  let L := ((l+1:ℕ):ℝ)
  let ρ := V/Real.sqrt ((W:ℝ)*L)
  let q := ginibreSchurGeometricSquaredRadius z
  have hE : E≤(W:ℝ) := (le_max_right _ _).trans hWide
  have hW : 0<W := hk.trans_le (Nat.le_add_right k n)
  have hW' : 0<(W:ℝ) := Nat.cast_pos.mpr hW
  have hL' : 0<L := by unfold L; positivity
  have hW₂' : W₂≤W := Nat.cast_le.mp
    ((le_max_right _ _).trans ((le_max_left _ _).trans hE))
  have hW₃' : W₃≤W := Nat.cast_le.mp
    ((le_max_left _ _).trans ((le_max_right _ _).trans hE))
  obtain ⟨ha₁,he,he',hz,hNear⟩ := H₂ (L:=l+1) (W:=W) (by omega) hW₂' hW a ha u hu
  have hq : q≤1-δ/2 := ((ginibreSchurGeometricSquaredRadius_bounds hk z (sq_nonneg (0:ℝ))
    (sq_nonneg (‖a‖+ρ)) (fun i ↦ ⟨by simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using sq_nonneg ‖z i‖,
      pow_le_pow_left₀ (norm_nonneg _) (hz i) _⟩)).2).trans he'
  have hz₁ (i : Fin k) : ‖z i‖≤1 := (hz i).trans (by nlinarith only [he,he',hδ])
  have ha₂ : ‖a‖^2≤1-δ/2 := by linarith only [ha,hδ]
  have hρ : 0≤ρ := div_nonneg hV (Real.sqrt_nonneg _)
  obtain ⟨_,hBound,_,_,_,_,_,_,_⟩ := H₃ (L:=l+1) (W:=W) (by omega) hW₃' hW a ha u hu
  have hρEq : ρ=(Real.sqrt (L*(W:ℝ)))⁻¹*V := by unfold ρ; rw [mul_comm (W:ℝ),div_eq_inv_mul]
  rw [← hρEq] at hBound
  have hρ₁ : ρ≤1 := hBound.trans (min_le_right _ _)
  have hρθ : ρ≤Θ := hBound.trans (min_le_left _ _)
  have hW₁' : W₁≤W := Nat.cast_le.mp
    ((le_max_left _ _).trans ((le_max_left _ _).trans hE))
  have hLarge : 4*(k*k)≤W := Nat.cast_le.mp ((le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hE)))
  have hWidth : 4*(k:ℝ)/3+1≤(W:ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hE))
  have hRaw := H hL hW₁' hLarge hWidth d p z a hz₁ ha₂ hq hρ
    (fun i ↦ by rw [min_eq_right hρθ]; exact hNear i) hθ
  have hGeo : ‖a‖^2-q≤3*ρ := by
    refine (neg_le_of_abs_le (abs_ginibreSchurGeometricSquaredRadius_sub_le hk z a hρ hNear) |>
      (fun h ↦ (show ‖a‖^2-q≤ρ*(2*‖a‖+ρ) by linarith only [h]))).trans ?_
    exact (mul_le_mul_of_nonneg_left (by linarith only [ha₁,hρ₁]) hρ).trans_eq (mul_comm _ _)
  have hS : (W:ℝ)*L*ρ=V*Real.sqrt ((W:ℝ)*L) := by
    have hp : 0<(W:ℝ)*L := mul_pos hW' hL'
    have hs : 0<Real.sqrt ((W:ℝ)*L) := Real.sqrt_pos.mpr hp
    unfold ρ
    rw [← mul_div_assoc, mul_comm ((W:ℝ)*L) V, mul_div_assoc,
      show ((W:ℝ)*L)/Real.sqrt ((W:ℝ)*L)=Real.sqrt ((W:ℝ)*L) by
        apply (div_eq_iff hs.ne').mpr
        rw [← pow_two,Real.sq_sqrt hp.le]]
  have hCost : (k:ℝ)*((W:ℝ)*L)*(‖a‖^2-q)+4*(k:ℝ)^5*((W:ℝ)*L)*ρ≤
      D*Real.sqrt ((W:ℝ)*L) := by
    refine (add_le_add (mul_le_mul_of_nonneg_left hGeo (by positivity)) le_rfl).trans_eq ?_
    calc
      _ = (3*(k:ℝ)+4*(k:ℝ)^5)*((W:ℝ)*L*ρ) := by ring
      _ = _ := by rw [hS]; unfold D; ring
  have hSmall := H₄ hW' hL' (show L/(W:ℝ)≤η₁ by simpa only [L,Nat.cast_succ] using hRatio.trans (min_le_left _ _))
  have hExp : -σ*(W:ℝ)+C*L+(k:ℝ)*((W:ℝ)*L)*(‖a‖^2-q)+4*(k:ℝ)^5*((W:ℝ)*L)*ρ≤
      -(σ/2)*(W:ℝ) := by linarith only [hSmall,hCost]
  have hAbs := H₅ (W:=W) (L:=L) ((le_max_left _ _).trans hWide)
    (by unfold L; exact_mod_cast Nat.succ_pos l)
    (by simpa only [L,Nat.cast_succ] using hRatio.trans (min_le_right _ _)) (e:=0) le_rfl
    (0:ℂ) (fun _ : Fin 1 ↦ (0:ℂ)) (by simp) (by simp) (by simp)
  have hAbs' : Real.exp (-(σ/2)*(W:ℝ))*((W:ℝ)*L)^(k*k)≤(W:ℝ)⁻¹ := by
    simpa [ginibreSchurGeometricSquaredRadius] using hAbs
  refine hRaw.trans (ENNReal.ofReal_le_ofReal ?_)
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by positivity)).trans
    ((mul_comm _ _).le.trans hAbs')

end NHBandPoisson
