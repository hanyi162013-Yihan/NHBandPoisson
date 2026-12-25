module

public import NHBandPoisson.CrossoverArcSpatialBlockPin

/-! The spatial mixed source has the arc gauge cross term and a
quadratic occupation term. The finite pin exponent has an explicit
uniform error on a small-increment profile. -/

@[expose] public noncomputable section

open scoped ComplexConjugate

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)

theorem crossoverArcSpatialMeanEnergy_add_indicator (A : Finset J) (a : J→ℂ) (w : ℂ) :
    (∑ i : J,‖a i+(if i∈A then w else 0)‖^2)/(l+1:ℝ) -
        (∑ i : J,‖a i‖^2)/(l+1:ℝ)=
      ((A.card:ℝ)/(l+1:ℝ))*‖w‖^2+
        2*(w*conj ((∑ i∈A,a i)/(l+1:ℂ))).re := by
  have hTerm (i : J) : ‖a i+(if i∈A then w else 0)‖^2-‖a i‖^2=
      if i∈A then ‖w‖^2+2*(w*conj (a i)).re else 0 := by
    by_cases hi : i∈A
    · simp only [ite_eq_left hi]
      simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
        Complex.mul_re,Complex.conj_re,Complex.conj_im]
      ring
    · simp [hi]
  have hRe : ∑ i∈A,(w*conj (a i)).re=(w*conj (∑ i∈A,a i)).re := by
    change (∑ i∈A,Complex.reCLM (w*conj (a i)))=_
    rw [← map_sum,← Finset.mul_sum,← map_sum]
    rfl
  have hGauge : (w*conj ((∑ i∈A,a i)/(l+1:ℂ))).re=
      (w*conj (∑ i∈A,a i)).re/(l+1:ℝ) := by
    have hCo : (l+1:ℂ)=((l+1:ℝ):ℂ) := by norm_num
    rw [hCo,map_div₀,Complex.conj_ofReal,← mul_div_assoc,div_eq_mul_inv,
      ← Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
      div_eq_mul_inv]
  rw [← sub_div,← Finset.sum_sub_distrib]
  simp only [hTerm,Finset.sum_ite_mem,Finset.univ_inter]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,hRe,hGauge]
  simp only [Finset.sum_const,nsmul_eq_mul]
  ring

theorem abs_crossoverArcSpatialBlockPinAction_add_indicator_sub_le
    (W : ℕ) (A : Finset J) (a : J→ℂ) (w ε : ℂ) (s : J→ℝ) (hs : ∀ i,0<s i)
    {B δ : ℝ} (hε : (W:ℝ)*(l+1:ℝ)*‖ε‖^2=1) (hB : ∀ i,‖a i‖≤B)
    (hb : ∀ i,|logMassIncrements (Real.log ∘ s) i|≤δ) :
    |(crossoverArcSpatialBlockPinAction W (fun i ↦ ε*(a i+(if i∈A then w else 0))) s-
        crossoverArcSpatialBlockPinAction W (fun i ↦ ε*a i) s)-
      (((A.card:ℝ)/(l+1:ℝ))*‖w‖^2+2*(w*conj ((∑ i∈A,a i)/(l+1:ℂ))).re)|≤
      (Real.exp δ-Real.exp (-δ))*((B+‖w‖)^2+B^2) := by
  let b (i : J) := a i+(if i∈A then w else 0)
  have hB' (i : J) : ‖b i‖≤B+‖w‖ := by
    unfold b
    split_ifs
    · exact (norm_add_le _ _).trans (add_le_add_left (hB i) _)
    · rw [add_zero]
      exact (hB i).trans (le_add_of_nonneg_right (norm_nonneg _))
  have hA := abs_crossoverArcSpatialBlockPinAction_sub_mean_le_of_logIncrements W a ε s hs hε hB hb
  have hD := abs_crossoverArcSpatialBlockPinAction_sub_mean_le_of_logIncrements W b ε s hs hε hB' hb
  have hGauge := crossoverArcSpatialMeanEnergy_add_indicator A a w
  change (∑ i : J,‖b i‖^2)/(l+1:ℝ)-(∑ i : J,‖a i‖^2)/(l+1:ℝ)=_ at hGauge
  change |(crossoverArcSpatialBlockPinAction W (fun i ↦ ε*b i) s-
      crossoverArcSpatialBlockPinAction W (fun i ↦ ε*a i) s)-_|≤_
  rw [← hGauge,sub_sub_sub_comm,mul_add]
  exact (abs_sub _ _).trans (add_le_add hD hA)

end NHBandPoisson
