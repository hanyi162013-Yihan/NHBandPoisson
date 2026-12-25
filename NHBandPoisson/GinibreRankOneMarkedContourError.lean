module

public import NHBandPoisson.GinibreMarkedContourScaling
public import NHBandPoisson.GinibreHaarRadialTubeTail

/-! The rank-one contour and radial tail bounds absorb the fixed
polynomial envelope of the scaled block-mass mark. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 8000000 in
theorem exists_ginibreRankOneMarkedContourErrors_le_inverse_width {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (m : ℕ) :
    ∃ Θ>0,∀ {r : ℝ},0<r → ∃ η W₀ : ℝ,0<η ∧ 1≤W₀ ∧
      ∀ {l n s : ℕ},3≤l+1 →
      let W := 1+n
      let L := ((l+1:ℕ):ℝ)
      W₀≤(W:ℝ) → L/W≤η →
      ∀ (d : (Fin 1⊕Fin s)≃Site W (l+1))
        (pv : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
        (a : ℂ),‖a‖^2≤1-δ → ∀ θ≤Θ,
      let z : Fin 1→ℂ := fun _ ↦ a
      let B := ENNReal.ofReal (((W:ℝ)*L)^m)
      B*ginibreSchurHaarRadialContourError d pv z θ≤ENNReal.ofReal ((W:ℝ)⁻¹) ∧
      B*ginibreSchurHaarTranslatedTubeError d pv z r θ≤ENNReal.ofReal ((W:ℝ)⁻¹) := by
  obtain ⟨T,σ,C,W₁,hT,hσ,_,_,H⟩ := exists_ginibreSchurHaarRadialContourError_le_exp
    (k:=1) hδ hδ' (by decide)
  obtain ⟨S,hS,Htube⟩ := exists_ginibreSchurHaarTranslatedTubeError_le_exp (k:=0) hδ hδ'
  refine ⟨min (T^2) (S^2),lt_min (sq_pos_of_pos hT) (sq_pos_of_pos hS),?_⟩
  intro r hr
  obtain ⟨σ',C',W₂,hσ',_,_,H'⟩ := Htube hr
  obtain ⟨η₁,V₁,hη₁,hV₁,K₁⟩ := exists_ginibreRadial_scaled_marked_error_le_inverse_width
    1 m (C:=C) (D:=0) hσ
  obtain ⟨η₂,V₂,hη₂,hV₂,K₂⟩ := exists_ginibreRadial_scaled_marked_error_le_inverse_width
    1 m (C:=C') (D:=0) hσ'
  let V : ℝ := max (max V₁ V₂) (max 4 (max (W₁:ℝ) W₂))
  refine ⟨min (min η₁ η₂) (1/16),V,lt_min (lt_min hη₁ hη₂) (by norm_num),
    hV₁.trans ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro l n s hL W L hW hRatio d pv a ha θ hθ z B
  have hWidth₁ : W₁≤W := by
    exact_mod_cast (le_max_left (W₁:ℝ) W₂).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hW))
  have hWidth₂ : W₂≤W := by
    exact_mod_cast (le_max_right (W₁:ℝ) W₂).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hW))
  have hFour : (4:ℝ)≤W := (le_max_left _ _).trans ((le_max_right _ _).trans hW)
  have hWpos : 0<(W:ℝ) := zero_lt_four.trans_le hFour
  have hLarge : 4*(1*1)≤W := by simpa only [Nat.mul_one] using (Nat.cast_le.mp hFour : 4≤W)
  have hWidth : 4*(1:ℝ)/3+1≤W := (by norm_num : 4*(1:ℝ)/3+1≤4).trans hFour
  have hDegree : 4*(2*ginibreRingSpecialDimension (0+1) l)≤W := by
    have hs := (div_le_iff₀ hWpos).mp (hRatio.trans (min_le_right _ _))
    have hD : (16:ℝ)*l≤W := by unfold L at hs; push_cast at hs; linarith only [hs]
    have hD' : 16*l≤W := by exact_mod_cast hD
    simpa [ginibreRingSpecialDimension,← Nat.mul_assoc] using hD'
  have hq : ginibreSchurGeometricSquaredRadius z=‖a‖^2 := by
    have H := ginibreSchurGeometricSquaredRadius_pow (k:=1) (by decide) z
    simpa only [pow_one,Fin.prod_univ_one,z,Complex.normSq_eq_norm_sq] using H
  have ha₁ : ‖a‖≤1 := by nlinarith only [ha,hδ,norm_nonneg a]
  have hz (i : Fin 1) : ‖z i‖≤1 := ha₁
  have hNear {t : ℝ} (ht : 0<t) (i : Fin 1) : ‖z i-a‖≤min t 0 := by simp [z,min_eq_right ht.le]
  have hBulk : ginibreSchurGeometricSquaredRadius z≤1-δ := by rwa [hq]
  have hRaw := H hL hWidth₁ hLarge (by simpa only [Nat.cast_one] using hWidth) d pv z a hz ha hBulk
    (ρ:=0) le_rfl (hNear hT) (hθ.trans (min_le_left _ _))
  have hRaw' := H' hL hWidth₂ hDegree (by simpa only [Nat.cast_zero,zero_add] using hWidth) d pv z a hz ha hBulk
    (ρ:=0) le_rfl (hNear hS) (hθ.trans (min_le_right _ _))
  dsimp only at hRaw hRaw'
  simp only [hq,sub_self,mul_zero,add_zero,Nat.zero_add,Nat.mul_one,pow_one] at hRaw hRaw'
  have hL' : 1≤L := by unfold L; exact_mod_cast Nat.succ_pos l
  have hA := K₁ W L hL' ((le_max_left _ _).trans ((le_max_left _ _).trans hW))
    (hRatio.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hA' := K₂ W L hL' ((le_max_right _ _).trans ((le_max_left _ _).trans hW))
    (hRatio.trans ((min_le_left _ _).trans (min_le_right _ _)))
  simp only [zero_mul,add_zero,pow_one] at hA hA'
  constructor
  · refine (mul_le_mul' le_rfl hRaw).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity : 0≤((W:ℝ)*L)^m)]
    exact ENNReal.ofReal_le_ofReal hA
  · refine (mul_le_mul' le_rfl hRaw').trans ?_
    rw [← ENNReal.ofReal_mul (by positivity : 0≤((W:ℝ)*L)^m)]
    exact ENNReal.ofReal_le_ofReal hA'

end NHBandPoisson
