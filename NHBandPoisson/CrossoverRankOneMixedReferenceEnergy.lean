module

public import NHBandPoisson.CrossoverRankOneScalarCorrectionMoments

/-! The positive and angular Gaussian energies admit a common
exponential-moment bound when their two bulk parameters differ. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

set_option maxHeartbeats 1700000 in
theorem exists_integrable_and_integral_exp_crossoverRankOneMixedReferenceEnergy_le
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (s : ℝ) (hs : 0≤s) :
    ∃ C>0, ∃ N : ℕ, ∀ k≥N, ∀ l : ℕ, ∀ {q q' : ℝ},
      0≤q → q≤1-δ → 0≤q' → q'≤1-δ → ∀ d : ℝ,
      let W := ((k+1:ℕ):ℝ)
      let L := ((l+1:ℕ):ℝ)
      let ν := crossoverGaussianBlockLaw (l+1)
      let E (x : (Fin (l+1)→ℝ) × (Fin (l+1)→ℝ)) :=
        ∑ i, ((crossoverRankOneScalarReference q W x.1 i)^2+
          (crossoverRankOneScalarReference q' W x.2 i+d)^2)
      Integrable (fun x ↦ Real.exp (s*E x)) (ν.prod ν) ∧
        (∫ x,Real.exp (s*E x) ∂ν.prod ν)≤Real.exp (C*(L/W+L*d^2)) := by
  let B := 2*s*(24/δ^2)^2
  let C := 1+8*B+2*s
  have hB : 0≤B := by unfold B; positivity
  have hC : 0<C := by unfold C; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (4*B)
  refine ⟨C,hC,N,?_⟩
  intro k hk l q q' hq hq₁ hq' hq'₁ d W L ν E
  have hW : 0<W := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hBig : 4*B≤W := hN.le.trans
    ((Nat.cast_le.mpr hk).trans (Nat.cast_le.mpr (Nat.le_succ k)))
  let w (u : ℝ) := crossoverScalarARWeight u (l+1)
  let w' (u : ℝ) := crossoverPinnedScalarFilter (l+1) (w u)
  let S (u : ℝ) := ∑ j ∈ Finset.range (l+1), |w' u j|
  let E₀ (u t : ℝ) := crossoverRankOneReferenceEnergy (L:=l+1) (w' u) W t
  have hSlope (u : ℝ) (hu : 0≤u) (hu₁ : u≤1-δ) : 2*s*(S u)^2/W≤B/W := by
    have hw := sum_abs_crossoverScalarARWeight_tail_le hu hδ hδ₁ hu₁
      (Nat.succ_pos l) (Nat.zero_le (l+1))
    simp only [Nat.Ico_zero_eq_range,pow_zero,mul_one] at hw
    have h : S u≤24/δ^2 :=
      (sum_abs_crossoverPinnedScalarFilter_le (Nat.succ_pos l) (w u)).trans
        ((mul_le_mul_of_nonneg_left hw (by norm_num)).trans_eq (by ring))
    unfold B
    gcongr
  have hI (u : ℝ) (hu : 0≤u) (hu₁ : u≤1-δ) (t : ℝ) :
      Integrable (fun x ↦ Real.exp (2*s*E₀ u t x)) (ν.prod ν) ∧
        (∫ x,Real.exp (2*s*E₀ u t x) ∂ν.prod ν)≤
          Real.exp (2*s*L*t^2+8*B*(L/W)) := by
    have hSlope' := hSlope u hu hu₁
    have hSmall : 2*s*(S u)^2/W≤1/4 := hSlope'.trans
      ((div_le_iff₀ hW).mpr (by linarith only [hBig]))
    obtain ⟨hInt,hBound⟩ := integrable_and_integral_exp_crossoverRankOneReferenceEnergy_le
      (w u) hW (mul_nonneg two_pos.le hs) t hSmall
    refine ⟨hInt,hBound.trans (Real.exp_le_exp.mpr ?_)⟩
    have hh : 8*(2*s*(S u)^2/W)*L≤8*B*(L/W) := by
      calc
        _ = (2*s*(S u)^2/W)*(8*L) := by ring
        _ ≤ (B/W)*(8*L) := mul_le_mul_of_nonneg_right hSlope' (by positivity)
        _ = _ := by ring
    exact add_le_add le_rfl hh
  obtain ⟨hIb,hBb⟩ := hI q hq hq₁ 0
  obtain ⟨hIy,hBy⟩ := hI q' hq' hq'₁ d
  let F (x : (Fin (l+1)→ℝ) × (Fin (l+1)→ℝ)) := Real.exp (s*E x)
  let G (x : (Fin (l+1)→ℝ) × (Fin (l+1)→ℝ)) :=
    (Real.exp (2*s*E₀ q 0 x)+Real.exp (2*s*E₀ q' d x))/2
  have hDom (x : (Fin (l+1)→ℝ) × (Fin (l+1)→ℝ)) : F x≤G x := by
    have h : E x≤E₀ q 0 x+E₀ q' d x := by
      unfold E E₀ crossoverRankOneReferenceEnergy
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      change (crossoverRankOneReferenceIncrement (w' q) W true x i)^2+
        (crossoverRankOneReferenceIncrement (w' q') W false x i+d)^2≤_
      nlinarith only [sq_nonneg (crossoverRankOneReferenceIncrement (w' q) W false x i+0),
        sq_nonneg (crossoverRankOneReferenceIncrement (w' q') W true x i)]
    refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hs)).trans ?_
    unfold G
    rw [mul_add,Real.exp_add,show 2*s*E₀ q 0 x=s*E₀ q 0 x+s*E₀ q 0 x by ring,
      show 2*s*E₀ q' d x=s*E₀ q' d x+s*E₀ q' d x by ring,Real.exp_add,Real.exp_add]
    nlinarith only [sq_nonneg (Real.exp (s*E₀ q 0 x)-Real.exp (s*E₀ q' d x))]
  have hG : Integrable G (ν.prod ν) := (hIb.add hIy).div_const _
  have hFm : Measurable F := by
    unfold F E
    have hb : Measurable (fun x : (Fin (l+1)→ℝ) × (Fin (l+1)→ℝ) ↦
        crossoverRankOneScalarReference q W x.1) :=
      (continuous_crossoverRankOneScalarReference (l:=l) q W).measurable.comp measurable_fst
    have hy : Measurable (fun x : (Fin (l+1)→ℝ) × (Fin (l+1)→ℝ) ↦
        crossoverRankOneScalarReference q' W x.2) :=
      (continuous_crossoverRankOneScalarReference (l:=l) q' W).measurable.comp measurable_snd
    exact Real.continuous_exp.measurable.comp ((Finset.measurable_fun_sum _ fun i _ ↦
      ((measurable_pi_apply i).comp hb).pow_const 2 |>.add
        ((((measurable_pi_apply i).comp hy).add_const d).pow_const 2)).const_mul s)
  have hF : Integrable F (ν.prod ν) := hG.mono' hFm.aestronglyMeasurable
    (ae_of_all _ (fun x ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hDom x))
  refine ⟨hF,(integral_mono hF hG hDom).trans ?_⟩
  let M := Real.exp (C*(L/W+L*d^2))
  have hFirst : Real.exp (2*s*L*(0:ℝ)^2+8*B*(L/W))≤M := by
    apply Real.exp_le_exp.mpr
    unfold C
    nlinarith only [hB,hs,show 0≤L/W by positivity,show 0≤L*d^2 by positivity,
      mul_nonneg hB (show 0≤L*d^2 by positivity),mul_nonneg hs (show 0≤L/W by positivity),
      mul_nonneg hs (show 0≤L*d^2 by positivity)]
  have hSecond : Real.exp (2*s*L*d^2+8*B*(L/W))≤M := by
    apply Real.exp_le_exp.mpr
    unfold C
    nlinarith only [show 0≤L/W by positivity,show 0≤L*d^2 by positivity,
      mul_nonneg hB (show 0≤L*d^2 by positivity),mul_nonneg hs (show 0≤L/W by positivity)]
  unfold G
  rw [integral_div,integral_add hIb hIy]
  linarith only [hBb.trans hFirst,hBy.trans hSecond]

end NHBandPoisson
