module

public import NHBandPoisson.CrossoverWishartRadialDefectMass
public import NHBandPoisson.CrossoverCriticalRadialEnvelopeMoments

/-! Clipping exceptional radial coordinates at the identity preserves
the uniform exponential moments of the radial determinant envelope. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set
open scoped ENNReal BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "J[" l "]" => Fin (l+1)

theorem ginibreWishartFieldClippedOperatorEnergy_radialClip_le
    {l : ℕ} (r : ℝ) (S : J[l]→M) :
    ginibreWishartFieldClippedOperatorEnergy (crossoverWishartRadiusClip r S)≤
      ginibreWishartFieldClippedOperatorEnergy S := by
  unfold ginibreWishartFieldClippedOperatorEnergy
  apply Finset.sum_le_sum
  intro i _
  unfold crossoverWishartRadiusClip
  split_ifs
  · simp only [sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0),min_eq_right zero_le_one]
    exact le_min zero_le_one (sq_nonneg _)
  · exact le_rfl

theorem exists_lintegral_exp_ginibreWishartClippedTrace_le (hk : 0<k) {r : ℝ} (hr : 0<r) :
    ∃ K : ℝ,0≤K ∧ ∀ {l W : ℕ}, k≤W → ∀ {a : ℝ}, |a|≤(W:ℝ)/2 →
      (∫⁻ S : J[l]→M, ENNReal.ofReal (Real.exp
        (a*ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r S)))
        ∂Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W k)) ≤
      ENNReal.ofReal (Real.exp ((2*(k:ℝ)*a^2+K)*((l+1:ℝ)/W))) := by
  obtain ⟨C,c,hC,hc,H⟩ := exists_crossoverWishartRadius_far_power_bound hk 0 hr
  refine ⟨C/c,(div_pos hC hc).le,?_⟩
  intro l W hW a ha
  have hW₀ : 0<W := hk.trans_le hW
  have hW' : 0<(W:ℝ) := by exact_mod_cast hW₀
  let μ := ginibreScaledWishartLaw (W:ℝ) W k
  let E := {R : M | r<‖R-1‖}
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const ((continuous_id.sub continuous_const).norm.measurable)
  let s (R : M) := if R∈E then 1 else R
  let g (R : M) := ginibreWishartCenteredTrace (s R)
  have hs : Measurable s := measurable_const.ite hE measurable_id
  have hg : Measurable g := measurable_ginibreWishartCenteredTrace.comp hs
  have hOne : ginibreWishartCenteredTrace (1:M)=0 := by
    simp [ginibreWishartCenteredTrace,Matrix.trace_one]
  have hMass := H W hW (by omega)
  have hMass' : μ E≤ENNReal.ofReal (C*Real.exp (-c*(W:ℝ))) := by
    simpa only [pow_zero,ENNReal.ofReal_one,lintegral_const,one_mul,Measure.restrict_apply_univ] using hMass
  have hSmall : C*Real.exp (-c*(W:ℝ))≤(C/c)/W := by
    have h := Real.add_one_le_exp (c*(W:ℝ))
    have hx : 0<c*(W:ℝ) := mul_pos hc hW'
    have hy : Real.exp (-c*(W:ℝ))≤(c*(W:ℝ))⁻¹ := by
      rw [show -c*(W:ℝ)=-(c*(W:ℝ)) by ring,Real.exp_neg]
      exact inv_anti₀ hx (by linarith)
    calc
      _ ≤ C*(c*(W:ℝ))⁻¹ := mul_le_mul_of_nonneg_left hy hC.le
      _ = _ := by field_simp
  let f (R : M) := ENNReal.ofReal (Real.exp (a*ginibreWishartCenteredTrace R))
  have hf : Measurable f := (measurable_ginibreWishartCenteredTrace.const_mul a).exp.ennreal_ofReal
  have hSite : (∫⁻ R, ENNReal.ofReal (Real.exp (a*g R)) ∂μ)≤
      ENNReal.ofReal (Real.exp ((2*(k:ℝ)*a^2+C/c)/W)) := by
    let q := 2*(k:ℝ)*a^2/W
    let v := (C/c)/(W:ℝ)
    have hq : 0≤q := by unfold q; positivity
    have hv : 0≤v := by unfold v; positivity
    calc
      _ ≤ ∫⁻ R, f R + E.indicator (fun _ ↦ (1:ℝ≥0∞)) R ∂μ := by
        apply lintegral_mono
        intro R
        by_cases hR : R∈E
        · simp only [g,s,ite_eq_left hR,hOne,mul_zero,Real.exp_zero,ENNReal.ofReal_one,
            Set.indicator_of_mem hR]
          exact le_add_self
        · simp only [g,s,ite_eq_right hR,Set.indicator_of_notMem hR,add_zero,f,le_rfl]
      _ = (∫⁻ R,f R ∂μ)+μ E := by
        rw [lintegral_add_left hf,lintegral_indicator_const hE,one_mul]
      _ ≤ ENNReal.ofReal (Real.exp q)+ENNReal.ofReal v :=
        add_le_add (lintegral_exp_ginibreWishartCenteredTrace_le hk hW₀ ha)
          (hMass'.trans (ENNReal.ofReal_le_ofReal hSmall))
      _ ≤ _ := by
        rw [← ENNReal.ofReal_add (Real.exp_nonneg q) hv]
        apply ENNReal.ofReal_le_ofReal
        have he : Real.exp q+v≤Real.exp q*(1+v) := by
          have h := mul_le_mul_of_nonneg_right (Real.one_le_exp hq) hv
          nlinarith only [h]
        refine he.trans ?_
        rw [add_div]
        change _≤Real.exp (q+v)
        rw [Real.exp_add]
        exact mul_le_mul_of_nonneg_left (by simpa only [add_comm] using Real.add_one_le_exp v)
          (Real.exp_nonneg _)
  change (∫⁻ S : J[l]→M,ENNReal.ofReal (Real.exp (a*∑ i,g (S i)))
      ∂Measure.pi (fun _ : J[l] ↦ μ))≤_
  rw [lintegral_exp_sum_ginibreWishartField hg]
  refine (pow_le_pow_left' hSite _).trans_eq ?_
  rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul,Fintype.card_fin,Nat.cast_succ]
  congr 2
  ring

theorem exists_lintegral_ginibreWishart_clipped_radial_envelope_le
    (hk : 0<k) {r A B D : ℝ} (hr : 0<r) (hA : 0≤A) (hB : 0≤B) :
    ∃ W₀ : ℕ, ∃ C : ℝ≥0∞,C≠⊤ ∧ ∀ {l W : ℕ}, W₀≤W → (l+1:ℝ)/W≤D →
      (∫⁻ S : J[l]→M,ENNReal.ofReal (Real.exp
        (A*|ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r S)|+
          B*ginibreWishartFieldClippedOperatorEnergy (crossoverWishartRadiusClip r S)))
        ∂Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W k))≤C := by
  obtain ⟨K,hK,HK⟩ := exists_lintegral_exp_ginibreWishartClippedTrace_le hk hr
  obtain ⟨L,hL,HL⟩ := exists_lintegral_exp_ginibreWishartOperatorEnergy_le hk
  let wₐ := ⌈4*A⌉₊
  let wᵦ := ⌈256*B*(k:ℝ)^2⌉₊
  let U := ENNReal.ofReal (Real.exp ((2*(k:ℝ)*(2*A)^2+K)*D))
  let V := ENNReal.ofReal (Real.exp (L*(2*B)*D))
  refine ⟨max k (max wₐ wᵦ), U+(U+V), ENNReal.add_ne_top.mpr
    ⟨ENNReal.ofReal_ne_top,ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩⟩,?_⟩
  intro l W hW hRatio
  have hkW := (le_max_left k (max wₐ wᵦ)).trans hW
  have ha : |2*A|≤(W:ℝ)/2 := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num) hA)]
    have h := (Nat.le_ceil (4*A)).trans
      (show (wₐ:ℝ)≤W by exact_mod_cast ((le_max_left wₐ wᵦ).trans (le_max_right k _)).trans hW)
    linarith only [h]
  have hb : (2*B)*(k:ℝ)^2≤(W:ℝ)/128 := by
    have h := (Nat.le_ceil (256*B*(k:ℝ)^2)).trans
      (show (wᵦ:ℝ)≤W by exact_mod_cast ((le_max_right wₐ wᵦ).trans (le_max_right k _)).trans hW)
    linarith only [h]
  let μ := Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W k)
  let T (S : J[l]→M) := ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r S)
  let Q (S : J[l]→M) := ginibreWishartFieldClippedOperatorEnergy (crossoverWishartRadiusClip r S)
  let f (t : ℝ) (S : J[l]→M) := ENNReal.ofReal (Real.exp (t*T S))
  let g (S : J[l]→M) := ENNReal.ofReal (Real.exp ((2*B)*Q S))
  have hf (t : ℝ) : Measurable (f t) :=
    ((measurable_ginibreWishartFieldCenteredTrace.comp (measurable_crossoverWishartRadiusClip r)).const_mul
      t).exp.ennreal_ofReal
  have h₁ : (∫⁻ S,f (2*A) S ∂μ)≤U :=
    (HK hkW ha).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hRatio (by positivity))))
  have h₂ : (∫⁻ S,f (-(2*A)) S ∂μ)≤U := by
    refine (HK (l:=l) (a:=-(2*A)) hkW (by rwa [abs_neg])).trans ?_
    rw [neg_sq]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hRatio (by positivity)))
  have h₃ : (∫⁻ S,g S ∂μ)≤V := by
    refine (lintegral_mono (fun S ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (ginibreWishartFieldClippedOperatorEnergy_radialClip_le r S) (by positivity))))).trans ?_
    exact (HL (hk.trans_le hkW) (show 0≤2*B by positivity) hb).trans (ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (show (Fintype.card J[l]:ℝ)/W≤D by simpa only [Fintype.card_fin,Nat.cast_succ] using hRatio)
        (by positivity))))
  have hPoint (S : J[l]→M) : ENNReal.ofReal (Real.exp (A*|T S|+B*Q S))≤
      f (2*A) S + (f (-(2*A)) S + g S) := by
    rcases le_total (A*|T S|) (B*Q S) with h|h
    · exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [h] :
        A*|T S|+B*Q S≤(2*B)*Q S))).trans (le_add_self.trans le_add_self)
    · have hh : A*|T S|+B*Q S≤(2*A)*|T S| := by linarith only [h]
      refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hh)).trans ?_
      by_cases hT : 0≤T S
      · rw [abs_of_nonneg hT]
        exact le_self_add
      · rw [abs_of_nonpos (le_of_not_ge hT),mul_neg,← neg_mul]
        exact le_self_add.trans le_add_self
  refine (lintegral_mono hPoint).trans ?_
  rw [lintegral_add_left (hf _),lintegral_add_left (hf _)]
  exact add_le_add h₁ (add_le_add h₂ h₃)

end NHBandPoisson
