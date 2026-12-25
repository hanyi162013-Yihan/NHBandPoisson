module

public import NHBandPoisson.CrossoverRankOneQuadraticWindingShift

/-! The mean-absolute limit of the quadratic trace is the same
for every fixed winding of the compact reference field. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Topology ProbabilityTheory

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)

def crossoverRankOneWindingMean (n : ℕ) (m : ℤ) : ℝ :=
  (2*Real.pi*(m:ℝ))/(n:ℝ)

theorem sum_crossoverRankOneReferenceIncrement_pinned_zero (w : ℕ → ℝ) (W : ℝ)
    (s : Bool) (x : (J → ℝ)×(J → ℝ)) :
    (∑ i, crossoverRankOneReferenceIncrement (crossoverPinnedScalarFilter (l+1) w) W s x i)=0 := by
  unfold crossoverRankOneReferenceIncrement
  rw [← Finset.sum_div,sum_crossoverPinnedScalarFiltered_zero,zero_div]

theorem sum_crossoverRankOneReferenceIncrement_winding (w : ℕ → ℝ) (W : ℝ)
    (x : (J → ℝ)×(J → ℝ)) (m : ℤ) :
    (∑ i, (crossoverRankOneReferenceIncrement (crossoverPinnedScalarFilter (l+1) w) W false x i+
      crossoverRankOneWindingMean (l+1) m))=2*Real.pi*(m:ℝ) := by
  simp only [Finset.sum_add_distrib,sum_crossoverRankOneReferenceIncrement_pinned_zero,zero_add,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,crossoverRankOneWindingMean]
  field_simp

private theorem norm_crossoverRankOneLocalIncrement_const_angular_le (t : ℝ) (i : J) :
    ‖crossoverRankOneLocalIncrement (0:J → ℝ) (fun _ ↦ t) i‖≤|t| := by
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
  intro r
  rw [Real.norm_eq_abs]
  fin_cases r <;> simp [crossoverRankOneLocalIncrement,abs_nonneg]

theorem integrable_crossoverRankOneRegularQuadraticTrace_reference_winding (a : ℂ)
    (hG : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det) (w : ℕ → ℝ) {W : ℝ}
    (hW : 0≤W) (t : ℝ) :
    let w' := crossoverPinnedScalarFilter (l+1) w
    let ν := Measure.pi (fun _ : J ↦ gaussianReal 0 1)
    Integrable (fun x ↦ crossoverRankOneRegularQuadraticTrace a
      (crossoverRankOneReferenceIncrement w' W true x)
      (fun i ↦ crossoverRankOneReferenceIncrement w' W false x i+t)) (Measure.prod ν ν) := by
  intro w' ν
  let F (x : (J → ℝ)×(J → ℝ)) := crossoverRankOneRegularQuadraticTrace a
      (crossoverRankOneReferenceIncrement w' W true x)
      (crossoverRankOneReferenceIncrement w' W false x)
  let d := crossoverRankOneRegularQuadraticTrace (l:=l) a 0 (fun _ ↦ t)
  have hF : Integrable F (Measure.prod ν ν) := by
    unfold F
    simp_rw [crossoverRankOneRegularQuadraticTrace_reference_eq a hG w' hW]
    exact (integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun r _ ↦
      integrable_crossoverWeightedPairLagSum _ _ _ _ _ _).sub
      ((integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun d _ ↦ integrable_finsetSum _ fun r _ ↦
        integrable_finsetSum _ fun s _ ↦ integrable_crossoverWeightedPairLagSum _ _ _ _ _ _).div_const _)
  refine (hF.add (integrable_const d)).congr (ae_of_all _ fun x ↦ ?_)
  let b := crossoverRankOneReferenceIncrement w' W true x
  let y := crossoverRankOneReferenceIncrement w' W false x
  have hb : (∑ i, b i)=0 := sum_crossoverRankOneReferenceIncrement_pinned_zero w W true x
  have hy : (∑ i, y i)=0 := sum_crossoverRankOneReferenceIncrement_pinned_zero w W false x
  have h := crossoverRankOneRegularQuadraticTrace_add_const a hG b y hb hy 0 t
  simpa only [b,y,F,d,add_zero,Pi.zero_def,Pi.add_apply] using h.symm

theorem exists_tendsto_integral_norm_crossoverRankOneRegularQuadraticTrace_fixed_winding
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (a : ℕ → ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ᶠ n in atTop, δ≤1-‖a n‖^2)
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : Tendsto W atTop atTop)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) :
    let L (n : ℕ) := l n+1
    let w (n : ℕ) := crossoverPinnedScalarFilter (L n) (crossoverScalarARWeight (‖a n‖^2) (L n))
    let ν (n : ℕ) := Measure.pi (fun _ : Fin (L n) ↦ gaussianReal 0 1)
    ∃ z : ℂ, ∀ m : ℤ, Tendsto (fun n ↦ ∫ x, ‖crossoverRankOneRegularQuadraticTrace (a n)
      (crossoverRankOneReferenceIncrement (w n) (W n) true x)
      (fun i ↦ crossoverRankOneReferenceIncrement (w n) (W n) false x i+
        crossoverRankOneWindingMean (L n) m)-z‖
        ∂(Measure.prod (ν n) (ν n))) atTop (𝓝 0) := by
  intro L w ν
  obtain ⟨z,hZ⟩ := exists_tendsto_integral_norm_crossoverRankOneRegularQuadraticTrace_sub
    hδ hδ₁ a a₀ ha hA hBulk l hl W hW hAspect
  obtain ⟨C,hC,hNorm⟩ := exists_norm_crossoverRankOneRegularQuadraticTrace_le hδ
  refine ⟨z,fun m ↦ ?_⟩
  let c := 2*Real.pi*(m:ℝ)
  let t (n : ℕ) := crossoverRankOneWindingMean (L n) m
  have hL : Tendsto (fun n ↦ (L n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_succ (l n)) hl)
  have hV := (tendsto_inv_atTop_zero.comp hL).const_mul (C*c^2)
  rw [mul_zero] at hV
  have hUpper := hZ.add hV
  rw [zero_add] at hUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper ?_ ?_
  · exact Eventually.of_forall fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _)
  · filter_upwards [hBulk,hW.eventually_gt_atTop 0] with n hn hWn
    let I := Fin (L n)
    let μ := Measure.prod (ν n) (ν n)
    let b (x : (I → ℝ)×(I → ℝ)) := crossoverRankOneReferenceIncrement (w n) (W n) true x
    let y (x : (I → ℝ)×(I → ℝ)) := crossoverRankOneReferenceIncrement (w n) (W n) false x
    let F (x : (I → ℝ)×(I → ℝ)) := crossoverRankOneRegularQuadraticTrace (a n) (b x) (y x)
    let G (x : (I → ℝ)×(I → ℝ)) :=
      crossoverRankOneRegularQuadraticTrace (a n) (b x) (fun i ↦ y x i+t n)
    let d := crossoverRankOneRegularQuadraticTrace (l:=l n) (a n) 0 (fun _ ↦ t n)
    have hG₀ := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le (l n) (a n) hδ hn).1
    have hG (x) : G x=F x+d := by
      have hB : (∑ i, b x i)=0 := sum_crossoverRankOneReferenceIncrement_pinned_zero _ _ _ _
      have hY : (∑ i, y x i)=0 := sum_crossoverRankOneReferenceIncrement_pinned_zero _ _ _ _
      have h := crossoverRankOneRegularQuadraticTrace_add_const (a n) hG₀ (b x) (y x) hB hY 0 (t n)
      simpa only [G,F,d,add_zero,Pi.zero_def] using h
    have hd : ‖d‖≤(C*c^2)*(L n:ℝ)⁻¹ := by
      have hBd := hNorm (l n) (a n) hn 0 (fun _ ↦ t n)
      have hLoc : (∑ i : I, ‖crossoverRankOneLocalIncrement (0:I → ℝ) (fun _ ↦ t n) i‖^2)≤
          (L n:ℝ)*(t n)^2 := by
        refine (Finset.sum_le_sum (g:=fun _ ↦ |t n|^2) (fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
          (norm_crossoverRankOneLocalIncrement_const_angular_le _ i) 2)).trans_eq ?_
        simp [nsmul_eq_mul,sq_abs,L]
      refine hBd.trans ((mul_le_mul_of_nonneg_left hLoc hC).trans_eq ?_)
      change C*((L n:ℝ)*(c/(L n:ℝ))^2)=_
      have hL₀ : (L n:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      field_simp [hL₀]
    have hFI : Integrable F μ := by
      have hF (x) := crossoverRankOneRegularQuadraticTrace_reference_eq (a n) hG₀ (w n) hWn.le x
      unfold F b y μ
      simp_rw [hF]
      exact (integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun r _ ↦
        integrable_crossoverWeightedPairLagSum _ _ _ _ _ _).sub
        ((integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun d _ ↦ integrable_finsetSum _ fun r _ ↦
          integrable_finsetSum _ fun s _ ↦ integrable_crossoverWeightedPairLagSum _ _ _ _ _ _).div_const _)
    have hGI : Integrable G μ := by
      exact (hFI.add (integrable_const d)).congr (ae_of_all _ fun x ↦ (hG x).symm)
    have hDom (x) : ‖G x-z‖≤‖F x-z‖+‖d‖ := by rw [hG]; convert norm_add_le (F x-z) d using 1 <;> ring
    have hFd : Integrable (fun x ↦ ‖F x-z‖) μ := (hFI.sub (integrable_const z)).norm
    have hConst : Integrable (fun _ ↦ ‖d‖) μ := integrable_const _
    refine (integral_mono (hGI.sub (integrable_const z)).norm (hFd.add hConst) hDom).trans ?_
    change (∫ x, ‖F x-z‖+‖d‖ ∂μ)≤_
    rw [integral_add hFd hConst,integral_const,probReal_univ,one_smul]
    exact add_le_add le_rfl hd

end NHBandPoisson
