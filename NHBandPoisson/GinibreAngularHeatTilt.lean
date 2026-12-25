module

public import NHBandPoisson.GinibreSpectralBridgeErrors

/-! A real angular correction supported on the small heat chart has
an exponential error of order the total bridge time. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "G[" j "]" => ComplexUnitary (Fin j)

theorem abs_exp_sub_one_le_exp_abs_sub_one (u : ℝ) :
    |Real.exp u-1|≤Real.exp |u|-1 := by
  have h₀ := Real.exp_le_exp.mpr (le_abs_self u)
  have h₁ := Real.exp_le_exp.mpr (neg_le_abs u)
  have h₂ := Real.add_one_le_exp u
  have h₃ := Real.add_one_le_exp (-u)
  exact abs_le.mpr ⟨by linarith only [h₁,h₂,h₃],by linarith only [h₀]⟩

set_option maxHeartbeats 2100000 in
theorem exists_ginibreSpectralHeatBridge_real_tilt_le (k : ℕ) (hk : 0<k)
    {A K P : ℝ} (_hA : 0<A) (hK : 0<K) (hP : 1≤P) :
    ∃ T δ C : ℝ, 0<T ∧ 0<δ ∧ 0<C ∧ ∀ ε : ℝ, ε≤δ →
      ∀ τ W : ℝ, 0<τ → 0<W → τ≤A/W → ∀ l : ℕ, 1≤l → (l+1:ℝ)*τ≤T →
      ∀ u : (Fin (l+1) → G[k]) → ℝ, Measurable u →
      (∀ x, (∀ i, ginibreAngularStepEnergy (x i)<ε) →
        |u x|≤K*((l+1:ℝ)*τ+W*(∑ i, (ginibreAngularStepEnergy (x i))^2)+
          ∑ i, ginibreAngularStepEnergy (x i))) →
      (∀ x, (∃ i, ε≤ginibreAngularStepEnergy (x i)) → u x=0) →
      let ν := ginibreSpectralHeatBridge k τ l
      Integrable (fun x ↦ Real.exp (P*|u x|)-1) ν ∧
      (∫ x, Real.exp (P*|u x|)-1 ∂ν)≤C*((l+1:ℝ)*τ) ∧
      Integrable (fun x ↦ |Real.exp (u x)-1|) ν ∧
      (∫ x, |Real.exp (u x)-1| ∂ν)≤C*((l+1:ℝ)*τ) := by
  have hP₀ : 0<P := zero_lt_one.trans_le hP
  let B := P*K*max 1 A
  have hB : 0<B := by unfold B; positivity
  obtain ⟨T,δ,D,hT,hδ,hD,hQuart⟩ := exists_ginibreSpectralHeatBridge_quartic_le k hk B hB
  let C := Real.exp (P*K*T)*(P*K+D)
  refine ⟨T,δ,C,hT,hδ,by unfold C; positivity,?_⟩
  intro ε hεδ τ W hτ hW hτW l hl hSmall u hu hPoint hZero ν
  let : IsProbabilityMeasure ν := isProbabilityMeasure_ginibreSpectralHeatBridge k hτ l
  let t := (l+1:ℝ)*τ
  let a := P*K*t
  let v (x : Fin (l+1) → G[k]) := ∑ i, ginibreQuarticStepExponent τ⁻¹ B δ (x i)
  have ht : 0<t := by unfold t; positivity
  have ha : 0≤a := by unfold a; positivity
  have hv (x : Fin (l+1) → G[k]) : 0≤v x :=
    Finset.sum_nonneg (fun i _ ↦ ginibreQuarticStepExponent_nonneg _ _ _
      (inv_nonneg.mpr hτ.le) hB.le (x i))
  have hV : Measurable v :=
    Finset.measurable_sum _ (fun i _ ↦
      (measurable_ginibreQuarticStepExponent _ _ _).comp (measurable_pi_apply i))
  have hWinv : W≤A*τ⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ hτ).mpr (by
      rw [mul_comm W τ]
      exact (le_div_iff₀ hW).mp hτW)
  have hBound (x : Fin (l+1) → G[k]) : P*|u x|≤a+v x := by
    by_cases hx : ∀ i, ginibreAngularStepEnergy (x i)<ε
    · let E (i : Fin (l+1)) := ginibreAngularStepEnergy (x i)
      have hEq : v x=∑ i, B*(τ⁻¹*(E i)^2+E i) := by
        unfold v ginibreQuarticStepExponent
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ite_eq_left ((hx i).le.trans hεδ)]
      have hβ : P*K≤B := by
        unfold B
        exact le_mul_of_one_le_right (by positivity) (le_max_left _ _)
      have hγ : P*K*W≤B*τ⁻¹ := by
        calc
          _ ≤ P*K*(A*τ⁻¹) := mul_le_mul_of_nonneg_left hWinv (by positivity)
          _ = (P*K*A)*τ⁻¹ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) (by positivity)
      have hOne (i : Fin (l+1)) : P*K*(W*(E i)^2+E i)≤B*(τ⁻¹*(E i)^2+E i) := by
        have h := add_le_add (mul_le_mul_of_nonneg_right hγ (sq_nonneg (E i)))
          (mul_le_mul_of_nonneg_right hβ (ginibreAngularStepEnergy_nonneg (x i)))
        convert h using 1 <;> ring
      calc
        _ ≤ P*(K*(t+W*(∑ i, (E i)^2)+∑ i, E i)) :=
          mul_le_mul_of_nonneg_left (hPoint x hx) hP₀.le
        _ = a+∑ i, P*K*(W*(E i)^2+E i) := by
          have hs : (∑ i, P*K*(W*(E i)^2+E i))=
              (P*K*W)*(∑ i, (E i)^2)+(P*K)*(∑ i, E i) := by
            calc
              _ = ∑ i, ((P*K*W)*(E i)^2+(P*K)*E i) :=
                Finset.sum_congr rfl (fun i _ ↦ by ring)
              _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
          rw [hs]
          unfold a
          ring
        _ ≤ _ := by rw [hEq]; exact add_le_add_right (Finset.sum_le_sum (fun i _ ↦ hOne i)) a
    · have hbad : ∃ i, ε≤ginibreAngularStepEnergy (x i) := by simpa only [not_forall,not_lt] using hx
      have h := add_nonneg ha (hv x)
      simpa only [hZero x hbad,abs_zero,mul_zero] using h
  let f (x : Fin (l+1) → G[k]) := Real.exp (v x)-1
  have hf : Measurable f := (hV.exp).sub measurable_const
  have hf₀ (x : Fin (l+1) → G[k]) : 0≤f x := sub_nonneg.mpr (Real.one_le_exp (hv x))
  have hF := hQuart τ hτ l hl hSmall
  have hfI : Integrable f ν :=
    (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable (ae_of_all _ hf₀)).mp
      (ne_of_lt (hF.trans_lt ENNReal.ofReal_lt_top))
  have hfBd : (∫ x, f x ∂ν)≤D*t := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ofReal_integral_eq_lintegral_ofReal hfI (ae_of_all _ hf₀)]
    exact hF
  let g (x : Fin (l+1) → G[k]) := Real.exp (P*|u x|)-1
  let V (x : Fin (l+1) → G[k]) := (Real.exp a-1)+Real.exp a*f x
  have hg₀ (x : Fin (l+1) → G[k]) : 0≤g x :=
    sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hgV (x : Fin (l+1) → G[k]) : g x≤V x := by
    calc
      _ ≤ Real.exp (a+v x)-1 := sub_le_sub_right (Real.exp_le_exp.mpr (hBound x)) 1
      _ = _ := by unfold V f; rw [Real.exp_add]; ring
  have hVI : Integrable V ν := (integrable_const _).add (hfI.const_mul _)
  have huAbs : Measurable (fun x ↦ |u x|) := by simpa only [Real.norm_eq_abs] using hu.norm
  have hg : Measurable g := ((huAbs.const_mul P).exp).sub measurable_const
  have hgI : Integrable g ν :=
    hVI.mono' hg.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (hg₀ x)]
      exact hgV x)
  have ha' : a≤P*K*T := mul_le_mul_of_nonneg_left hSmall (by positivity)
  have hLift : (∫ x, V x ∂ν)≤C*t := by
    unfold V
    rw [integral_add (integrable_const _) (hfI.const_mul _),integral_const,integral_const_mul,
      probReal_univ,one_smul]
    have hExp := Real.exp_le_exp.mpr ha'
    calc
      _ ≤ a*Real.exp a+Real.exp a*(D*t) :=
        add_le_add (ginibre_exp_sub_one_le_mul_exp a) (mul_le_mul_of_nonneg_left hfBd (Real.exp_nonneg _))
      _ = Real.exp a*((P*K+D)*t) := by unfold a; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hExp (by positivity)).trans_eq (by unfold C; ring)
  have hgBd := (integral_mono hgI hVI hgV).trans hLift
  let r (x : Fin (l+1) → G[k]) := |Real.exp (u x)-1|
  have hr (x : Fin (l+1) → G[k]) : r x≤g x :=
    (abs_exp_sub_one_le_exp_abs_sub_one (u x)).trans
      (sub_le_sub_right (Real.exp_le_exp.mpr (le_mul_of_one_le_left (abs_nonneg _) hP)) _)
  have hrM : Measurable r := by
    simpa only [r,Real.norm_eq_abs,Pi.sub_apply] using (hu.exp.sub measurable_const).norm
  have hrI : Integrable r ν := hgI.mono' hrM.aestronglyMeasurable (ae_of_all _ fun x ↦ by
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact hr x)
  exact ⟨hgI,hgBd,hrI,(integral_mono hrI hgI hr).trans hgBd⟩

end NHBandPoisson
