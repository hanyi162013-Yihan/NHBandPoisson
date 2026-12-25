module

public import NHBandPoisson.CrossoverRankOneScalarCorrectionMoments
public import NHBandPoisson.CrossoverRankOneCutDeterminantNormalIntegral
public import NHBandPoisson.CrossoverReferenceLowerAngularFirstMoment
public import NHBandPoisson.CrossoverReferenceQuarticFirstMoment
public import NHBandPoisson.CrossoverScalarReferenceFifthError

/-! At each fixed winding the scalar log likelihood differs from
the two cubic scores and a real constant by a vanishing error. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ProbabilityTheory

namespace NHBandPoisson

def crossoverRankOneCubicLogReference {l : ℕ}
    (q W d c : ℝ) (x : (Fin (l+1) → ℝ) × (Fin (l+1) → ℝ)) : ℂ :=
  -(crossoverRankOneReferenceCubicAction q W 0 x.1:ℂ)+
    Complex.I*(crossoverRankOneReferenceCubicAction q W d x.2:ℂ)+(c:ℂ)

private theorem integrable_fst_add_snd_and_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f g : Ω → ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun z : Ω × Ω ↦ f z.1+g z.2) (μ.prod μ) ∧
      (∫ z : Ω × Ω, f z.1+g z.2 ∂μ.prod μ)=(∫ x, f x ∂μ)+(∫ x, g x ∂μ) := by
  have h₁ := (Integrable.comp_fst_iff (μ:=μ) (IsProbabilityMeasure.ne_zero μ)).mpr hf
  have h₂ := (Integrable.comp_snd_iff (ν:=μ) (IsProbabilityMeasure.ne_zero μ)).mpr hg
  refine ⟨h₁.add h₂,?_⟩
  rw [integral_add h₁ h₂, integral_fun_fst f, integral_fun_snd g,probReal_univ,one_smul,one_smul]

set_option maxHeartbeats 3700000 in
theorem tendsto_measureReal_crossoverRankOneScalarLogReference_sub_cubic
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ → ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ᶠ n in atTop, δ≤1-‖a n‖^2)
    (l k : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((k n+1:ℕ):ℝ)) atTop (𝓝 τ))
    (m : ℤ) {ε : ℝ} (hε : 0<ε) :
    let ν n := crossoverGaussianBlockLaw (l n+1)
    let q n := ‖a n‖^2
    let W n := ((k n+1:ℕ):ℝ)
    let d n := crossoverRankOneWindingMean (l n+1) m
    let c := crossoverReferenceLowerAngularLimit (‖a₀‖^2) τ
    Tendsto (fun n ↦ ((ν n).prod (ν n)).real {x | ε<‖crossoverRankOneScalarLogReference
      (k n) (a n) m x-crossoverRankOneCubicLogReference (q n) (W n) (d n) c x‖}) atTop (𝓝 0) := by
  intro ν q W d c
  let L n := l n+1
  let q₀ := ‖a₀‖^2
  let Z := τ*crossoverScalarQuarticLimitConstant q₀
  let Ω n := Fin (L n) → ℝ
  let V n := Ω n × Ω n
  let μ n := (ν n).prod (ν n)
  let b (n : ℕ) (x : Ω n) := crossoverRankOneScalarReference (q n) (W n) x
  let y (n : ℕ) (x : Ω n) (i : Fin (L n)) := b n x i+d n
  let E₁ (n : ℕ) (x : Ω n) := crossoverScalarReferenceFifthError
    (crossoverPositiveScalarQuarticRemainderNorm (q n)) (q n) (W n) 0 x
  let E₂ (n : ℕ) (x : Ω n) := crossoverScalarReferenceFifthError
    (crossoverCompactScalarQuarticRemainderNorm (q n)) (q n) (W n) (d n) x
  let Q₁ (n : ℕ) (x : Ω n) := |crossoverRankOneScalarQuarticAction (q n) (W n) (b n x)-Z|
  let Q₂ (n : ℕ) (x : Ω n) := |crossoverRankOneScalarQuarticAction (q n) (W n) (y n x)-Z|
  let H (n : ℕ) (x : Ω n) := crossoverReferenceLowerAngularError (q n) (W n) (d n) c x
  let F (n : ℕ) (x : Ω n) := E₁ n x+Q₁ n x
  let G (n : ℕ) (x : Ω n) := E₂ n x+Q₂ n x+H n x
  let A (n : ℕ) := crossoverRankOneRegularChartReference (l:=l n) (1/4) (k n) (a n) m
  let M (n : ℕ) (x : V n) :=
    ‖crossoverRankOneScalarLogReference (k n) (a n) m x-
      crossoverRankOneCubicLogReference (q n) (W n) (d n) c x‖
  have hq : Tendsto q atTop (𝓝 q₀) := ha.norm.pow 2
  have hqᵦ : ∀ᶠ n in atTop, 0≤q n ∧ q n≤1-δ := hBulk.mono fun n hn ↦
    ⟨sq_nonneg _,by change ‖a n‖^2≤1-δ; linarith only [hn]⟩
  have hq₀ : 0≤q₀ := sq_nonneg _
  have hq₀' : q₀≤1-δ := by unfold q₀; linarith only [hA]
  have hW : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hk)
  have hW₀ (n : ℕ) : 0≤W n := Nat.cast_nonneg _
  have hPosLoc : ∀ᶠ n in atTop, ∀ p x r, 0≤r → r≤1/4 → |p|≤r → |x|≤r →
      crossoverPositiveScalarQuarticRemainderNorm (q n) p x≤1000*r^5 :=
    hqᵦ.mono fun _ hq _ _ _ hr hr' hp hx ↦
      abs_crossoverPositiveScalarAction_quartic_error_le hq.1 (hq.2.trans (sub_le_self _ hδ.le)) hr hr' hp hx
  have hAngLoc : ∀ᶠ n in atTop, ∀ p x r, 0≤r → r≤1/4 → |p|≤r → |x|≤r →
      crossoverCompactScalarQuarticRemainderNorm (q n) p x≤1000*r^5 :=
    hqᵦ.mono fun _ hq _ _ _ hr hr' hp hx ↦
      norm_crossoverCompactScalarAction_quartic_error_le hq.1 (hq.2.trans (sub_le_self _ hδ.le)) hr hr' hp hx
  have hE₁ : Tendsto (fun n ↦ ∫ x, E₁ n x ∂ν n) atTop (𝓝 0) := by
    have h := tendsto_integral_crossoverScalarReferenceFifthError hδ hδ₁ hτ l q W hW hqᵦ hAspect 0
      (fun n ↦ crossoverPositiveScalarQuarticRemainderNorm (q n))
      (fun n ↦ measurable_crossoverPositiveScalarQuarticRemainderNorm (q n))
      (fun _ _ _ ↦ abs_nonneg _) (by norm_num) hPosLoc
    simpa only [E₁,ν,crossoverRankOneWindingMean,Int.cast_zero,mul_zero,zero_div] using h
  have hE₂ : Tendsto (fun n ↦ ∫ x, E₂ n x ∂ν n) atTop (𝓝 0) :=
    tendsto_integral_crossoverScalarReferenceFifthError hδ hδ₁ hτ l q W hW hqᵦ hAspect m
      (fun n ↦ crossoverCompactScalarQuarticRemainderNorm (q n))
      (fun n ↦ measurable_crossoverCompactScalarQuarticRemainderNorm (q n))
      (fun _ _ _ ↦ norm_nonneg _) (by norm_num) hAngLoc
  have hQ₁ : (∀ᶠ n in atTop, Integrable (Q₁ n) (ν n)) ∧
      Tendsto (fun n ↦ ∫ x, Q₁ n x ∂ν n) atTop (𝓝 0) := by
    have h := tendsto_integral_abs_crossoverRankOneScalarQuarticAction_sub hδ hδ₁ hq₀ hq₀' hτ q W
      hq hqᵦ l hl hW hAspect 0
    simpa only [Q₁,b,Z,ν,crossoverRankOneWindingMean,Int.cast_zero,mul_zero,zero_div,add_zero] using h
  have hQ₂ : (∀ᶠ n in atTop, Integrable (Q₂ n) (ν n)) ∧
      Tendsto (fun n ↦ ∫ x, Q₂ n x ∂ν n) atTop (𝓝 0) :=
    tendsto_integral_abs_crossoverRankOneScalarQuarticAction_sub hδ hδ₁ hq₀ hq₀' hτ q W
      hq hqᵦ l hl hW hAspect m
  have hH : Tendsto (fun n ↦ ∫ x, H n x ∂ν n) atTop (𝓝 0) :=
    tendsto_integral_crossoverReferenceLowerAngularError hδ hδ₁ hq₀ hq₀' hτ q W
      hq hqᵦ l hl hW hAspect m
  have hI : ∀ᶠ n in atTop, Integrable (E₁ n) (ν n) ∧ Integrable (E₂ n) (ν n) ∧
      Integrable (Q₁ n) (ν n) ∧ Integrable (Q₂ n) (ν n) ∧ Integrable (H n) (ν n) := by
    filter_upwards [hPosLoc,hAngLoc,hQ₁.1,hQ₂.1] with n hP hC h₁ h₂
    refine ⟨integrable_crossoverScalarReferenceFifthError _
        (measurable_crossoverPositiveScalarQuarticRemainderNorm (q n))
        (fun _ _ ↦ abs_nonneg _) (B:=1000*(1/4)^5) (by positivity)
        (fun p x hp hx ↦ hP p x _ (by norm_num) le_rfl hp hx) _ _ _,
      integrable_crossoverScalarReferenceFifthError _
        (measurable_crossoverCompactScalarQuarticRemainderNorm (q n))
        (fun _ _ ↦ norm_nonneg _) (B:=1000*(1/4)^5) (by positivity)
        (fun p x hp hx ↦ hC p x _ (by norm_num) le_rfl hp hx) _ _ _,
      h₁,h₂,integrable_crossoverReferenceLowerAngularError _ _ _ _⟩
  have hT₀ := (hE₁.add hQ₁.2).add ((hE₂.add hQ₂.2).add hH)
  simp only [add_zero] at hT₀
  have hT : Tendsto (fun n ↦ ∫ x : V n, F n x.1+G n x.2 ∂μ n) atTop (𝓝 0) := by
    refine hT₀.congr' ?_
    filter_upwards [hI] with n hn
    obtain ⟨i₁,i₂,j₁,j₂,hj⟩ := hn
    have hR := (integrable_fst_add_snd_and_integral (ν n) (F n) (G n)
      (i₁.add j₁) ((i₂.add j₂).add hj)).2
    rw [hR]
    have h₁ : (∫ x, F n x ∂ν n)=(∫ x, E₁ n x ∂ν n)+(∫ x, Q₁ n x ∂ν n) := integral_add i₁ j₁
    have h₂ : (∫ x, G n x ∂ν n)=(∫ x, E₂ n x+Q₂ n x ∂ν n)+(∫ x, H n x ∂ν n) :=
      integral_add (i₂.add j₂) hj
    rw [h₁,h₂,integral_add i₂ j₂]
  have hDom (n : ℕ) (x : V n) (hx : x∈A n) : M n x≤F n x.1+G n x.2 := by
    let u := b n x.1
    let v := y n x.2
    let B := crossoverRankOneScalarCubicAction (q n) (W n) u
    let Y := crossoverRankOneScalarCubicAction (q n) (W n) v
    let P := crossoverRankOneScalarQuarticAction (q n) (W n) u
    let Q := crossoverRankOneScalarQuarticAction (q n) (W n) v
    let J := crossoverRankOneAngularLogSum v
    let R := crossoverRankOnePositiveScalarCorrection (q n) (W n) u-(-B-P)
    let S := crossoverRankOneAngularScalarCorrection (q n) (W n) v-(Complex.I*(Y:ℂ)+(Q:ℂ)-J)
    have hCut : ∀ i, |u i|+|v i|≤1/4 := hx
    have hu (i : Fin (L n)) : |u i|≤1/4 := (le_add_of_nonneg_right (abs_nonneg (v i))).trans (hCut i)
    have hv (i : Fin (L n)) : |v i|≤1/4 := (le_add_of_nonneg_left (abs_nonneg (u i))).trans (hCut i)
    have hR : |R|≤E₁ n x.1 := by
      have h := abs_crossoverRankOnePositiveScalarCorrection_sub_cubic_quartic_le
        (q:=q n) (hW₀ n) u
      unfold E₁ crossoverScalarReferenceFifthError
      simp only [add_zero]
      exact h.trans_eq (by
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ (ite_eq_left ⟨hu _,hu i⟩).symm)
    have hS : ‖S‖≤E₂ n x.2 := by
      have h := norm_crossoverRankOneAngularScalarCorrection_sub_cubic_quartic_log_le
        (q:=q n) (hW₀ n) v
      unfold E₂ crossoverScalarReferenceFifthError
      exact h.trans_eq (by
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ (ite_eq_left ⟨hv _,hv i⟩).symm)
    have hJ : ‖J+(c:ℂ)‖=H n x.2 := (ite_eq_left hv).symm
    have hB : crossoverRankOneReferenceCubicAction (q n) (W n) 0 x.1=B := by
      simp only [B,u,b,crossoverRankOneReferenceCubicAction,crossoverRankOneScalarCubicAction,add_zero]
    have hY : crossoverRankOneReferenceCubicAction (q n) (W n) (d n) x.2=Y := rfl
    unfold M crossoverRankOneCubicLogReference
    rw [hB,hY]
    change ‖(crossoverRankOnePositiveScalarCorrection (q n) (W n) u:ℂ)+
      crossoverRankOneAngularScalarCorrection (q n) (W n) v-(-(B:ℂ)+Complex.I*(Y:ℂ)+(c:ℂ))‖≤_
    rw [show (crossoverRankOnePositiveScalarCorrection (q n) (W n) u:ℂ)+
        crossoverRankOneAngularScalarCorrection (q n) (W n) v-(-(B:ℂ)+Complex.I*(Y:ℂ)+(c:ℂ)) =
        ((R:ℂ)+S)+((Q-Z:ℝ):ℂ)-((P-Z:ℝ):ℂ)-(J+(c:ℂ)) from by unfold R S; push_cast; ring]
    refine ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)).trans ?_
    simp only [Complex.norm_real,Real.norm_eq_abs,hJ]
    have hP : |P-Z|=Q₁ n x.1 := rfl
    have hQ : |Q-Z|=Q₂ n x.2 := rfl
    rw [hP,hQ]
    unfold F G
    linarith only [hR,hS]
  have hA₀ : Tendsto (fun n ↦ (μ n).real (A n)ᶜ) atTop (𝓝 0) := by
    have h := tendsto_measureReal_crossoverRankOneRegularChartReference_compl hδ hδ₁
      (show (0:ℝ)<1/4 by norm_num) a hBulk l k hl hk hAspect m
    refine h.congr fun n ↦ ?_
    change ((crossoverRankOneInnovationLaw (l n)).prod (crossoverRankOneInnovationLaw (l n))).toMeasure.real
      (A n)ᶜ=(μ n).real (A n)ᶜ
    rw [ProbabilityMeasure.toMeasure_prod]
    rfl
  have hUpper := hA₀.add (hT.div_const ε)
  rw [zero_div,add_zero] at hUpper
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hUpper
  filter_upwards [hI] with n hn
  have hFG := (integrable_fst_add_snd_and_integral (ν n) (F n) (G n)
    (hn.1.add hn.2.2.1) ((hn.2.1.add hn.2.2.2.1).add hn.2.2.2.2)).1
  have hNonneg (x : V n) : 0≤F n x.1+G n x.2 := by
    have hx₁ := crossoverScalarReferenceFifthError_nonneg
      (crossoverPositiveScalarQuarticRemainderNorm (q n)) (fun _ _ ↦ abs_nonneg _) (q n) (hW₀ n) 0 x.1
    have hx₂ := crossoverScalarReferenceFifthError_nonneg
      (crossoverCompactScalarQuarticRemainderNorm (q n)) (fun _ _ ↦ norm_nonneg _) (q n) (hW₀ n) (d n) x.2
    have hH₀ : 0≤H n x.2 := by
      unfold H crossoverReferenceLowerAngularError
      dsimp only
      split_ifs <;> positivity
    exact add_nonneg (add_nonneg hx₁ (abs_nonneg _))
      (add_nonneg (add_nonneg hx₂ (abs_nonneg _)) hH₀)
  have hS : {x : V n | ε<M n x} ⊆ (A n)ᶜ ∪ {x | ε≤F n x.1+G n x.2} := by
    intro x hx
    by_cases hh : x∈A n
    · exact Or.inr ((show ε<M n x from hx).le.trans (hDom n x hh))
    · exact Or.inl hh
  have hMarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hNonneg) hFG ε
  have hMarkov' : (μ n).real {x : V n | ε≤F n x.1+G n x.2}≤
      (∫ x : V n, F n x.1+G n x.2 ∂μ n)/ε := by
    apply (le_div_iff₀ hε).mpr
    rw [mul_comm]
    exact hMarkov
  exact ((measureReal_mono hS (measure_ne_top _ _)).trans (measureReal_union_le _ _)).trans
    (add_le_add le_rfl hMarkov')

end NHBandPoisson
