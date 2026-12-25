module

public import NHBandPoisson.BoxFamilyDiskCount
public import NHBandPoisson.BoxIntervalGreenMoment

/-! Pair the full and collar diagonals by exchanging the partners at
sites close to a cut. The re-pairing preserves the trace difference. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {I J Ω : Type*} [Fintype I] [Fintype J] [MeasurableSpace Ω]

theorem augmentedTraceDifference_eq_pairedSum [DecidableEq I] [DecidableEq J]
    (e : J ↪ I) (s : Finset J) (A B : I → ℂ) (C D : J → ℂ) :
    (∑ i, A i)-(∑ i, B i)+(∑ j, C j)-(∑ j, D j) =
      (∑ i ∈ Finset.univ \ s.map e, (A i-B i))+
        (∑ j ∈ s, ((A (e j)-D j)+(C j-B (e j))))+
        ∑ j ∈ Finset.univ \ s, (C j-D j) := by
  have hI : (∑ i ∈ Finset.univ \ s.map e, (A i-B i))+(∑ j ∈ s, (A (e j)- B (e j)))=∑ i, (A i-B i) := by
    rw [← Finset.sum_map s e (fun i ↦ A i-B i),Finset.sum_sdiff (Finset.subset_univ _)]
  have hJ : (∑ j ∈ Finset.univ \ s, (C j-D j))+(∑ j ∈ s, (C j-D j))=∑ j, (C j-D j) :=
    Finset.sum_sdiff (Finset.subset_univ _)
  have hRe : (∑ j ∈ s, ((A (e j)-D j)+(C j-B (e j)))) =
      (∑ j ∈ s, (A (e j)-B (e j)))+(∑ j ∈ s, (C j-D j)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  calc
    _ = ((∑ i, A i)-(∑ i, B i))+((∑ j, C j)-(∑ j, D j)) := by ring
    _ = _ := by
      rw [hRe,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← hI,← hJ]
      ring

theorem lintegral_norm_augmentedTraceDifference_le [DecidableEq I] [DecidableEq J]
    (μ : Measure Ω) (e : J ↪ I) (s : Finset J)
    (A B : I → Ω → ℂ) (C D : J → Ω → ℂ)
    (hA : ∀ i, Measurable (A i)) (hB : ∀ i, Measurable (B i))
    (hC : ∀ i, Measurable (C i)) (hD : ∀ i, Measurable (D i))
    (E : ℝ≥0∞)
    (hBase : ∀ i∉s.map e, (∫⁻ ω, ENNReal.ofReal ‖A i ω-B i ω‖ ∂μ)≤E)
    (hCollar : ∀ j∉s, (∫⁻ ω, ENNReal.ofReal ‖C j ω-D j ω‖ ∂μ)≤E)
    (hSwap₁ : ∀ j∈s, (∫⁻ ω, ENNReal.ofReal ‖A (e j) ω-D j ω‖ ∂μ)≤E)
    (hSwap₂ : ∀ j∈s, (∫⁻ ω, ENNReal.ofReal ‖C j ω-B (e j) ω‖ ∂μ)≤E) :
    (∫⁻ ω, ENNReal.ofReal ‖(∑ i, A i ω)-(∑ i, B i ω)+(∑ j, C j ω)-(∑ j, D j ω)‖ ∂μ)≤
      ((Fintype.card I+Fintype.card J:ℕ):ℝ≥0∞)*E := by
  let s₀ := Finset.univ \ s.map e
  let s₁ := Finset.univ \ s
  let F (i : I) (ω : Ω) := ENNReal.ofReal ‖A i ω-B i ω‖
  let G (j : J) (ω : Ω) := ENNReal.ofReal ‖C j ω-D j ω‖
  let H (j : J) (ω : Ω) := ENNReal.ofReal ‖A (e j) ω-D j ω‖
  let K (j : J) (ω : Ω) := ENNReal.ofReal ‖C j ω-B (e j) ω‖
  have hF (i : I) : Measurable (F i) := ENNReal.measurable_ofReal.comp ((hA i).sub (hB i)).norm
  have hG (j : J) : Measurable (G j) := ENNReal.measurable_ofReal.comp ((hC j).sub (hD j)).norm
  have hH (j : J) : Measurable (H j) := ENNReal.measurable_ofReal.comp ((hA (e j)).sub (hD j)).norm
  have hK (j : J) : Measurable (K j) := ENNReal.measurable_ofReal.comp ((hC j).sub (hB (e j))).norm
  let M (j : J) (ω : Ω) := H j ω+K j ω
  have hM (j : J) : Measurable (M j) := (hH j).add (hK j)
  let U (ω : Ω) := ∑ i ∈ s₀, F i ω
  let V (ω : Ω) := ∑ j ∈ s, M j ω
  let Z (ω : Ω) := ∑ j ∈ s₁, G j ω
  have hU : Measurable U := Finset.measurable_fun_sum _ (fun i _ ↦ hF i)
  have hV : Measurable V := Finset.measurable_fun_sum _ (fun j _ ↦ hM j)
  have hZ : Measurable Z := Finset.measurable_fun_sum _ (fun j _ ↦ hG j)
  have hUF : (∫⁻ ω, U ω ∂μ)≤(s₀.card:ℝ≥0∞)*E := by
    unfold U
    rw [lintegral_finsetSum _ (fun i _ ↦ hF i),← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun i hi ↦ hBase i (Finset.mem_sdiff.mp hi).2
  have hVG : (∫⁻ ω, V ω ∂μ)≤(s.card:ℝ≥0∞)*(E+E) := by
    unfold V
    rw [lintegral_finsetSum _ (fun j _ ↦ hM j),← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro j hj
    unfold M
    rw [lintegral_add_left (hH j)]
    exact add_le_add (hSwap₁ j hj) (hSwap₂ j hj)
  have hZG : (∫⁻ ω, Z ω ∂μ)≤(s₁.card:ℝ≥0∞)*E := by
    unfold Z
    rw [lintegral_finsetSum _ (fun j _ ↦ hG j),← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun j hj ↦ hCollar j (Finset.mem_sdiff.mp hj).2
  calc
    _ ≤ ∫⁻ ω, U ω+V ω+Z ω ∂μ := by
      apply lintegral_mono
      intro ω
      change ENNReal.ofReal ‖(∑ i, A i ω)-(∑ i, B i ω)+(∑ j, C j ω)-(∑ j, D j ω)‖ ≤_
      rw [augmentedTraceDifference_eq_pairedSum e s]
      unfold U V Z M F G H K
      simp_rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _),
        ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)),
        ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _),
        ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) (norm_sum_le _ _))
      apply add_le_add (norm_sum_le _ _)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_add_le ..)
    _ = (∫⁻ ω, U ω ∂μ)+(∫⁻ ω, V ω ∂μ)+(∫⁻ ω, Z ω ∂μ) := by
      have hUV : Measurable (fun ω ↦ U ω+V ω) := hU.add hV
      rw [lintegral_add_left hUV,lintegral_add_left hU]
    _ ≤ _ := by
      refine (add_le_add (add_le_add hUF hVG) hZG).trans_eq ?_
      have h₀ : s₀.card+s.card=Fintype.card I := by
        unfold s₀
        rw [← Finset.card_map e,Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ]
      have h₁ : s₁.card+s.card=Fintype.card J := by
        unfold s₁
        rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ]
      have hCount : s₀.card+(s.card+s.card)+s₁.card=Fintype.card I+Fintype.card J := by omega
      calc
        _ = ((s₀.card+(s.card+s.card)+s₁.card:ℕ):ℝ≥0∞)*E := by
          simp only [Nat.cast_add,add_mul,mul_add]
        _ = _ := by rw [hCount]

theorem abs_count_sub_le_augmented (A B C D : ℝ) (hC : 0≤C) (hD : 0≤D) :
    |A-B|≤|A+D-(B+C)|+C+D := by
  rw [show A-B=(A+D-(B+C))+(C-D) by ring]
  refine (abs_add_le ..).trans ?_
  have h := abs_sub_le C 0 D
  rw [sub_zero,zero_sub,abs_neg,abs_of_nonneg hC,abs_of_nonneg hD] at h
  linarith

end NHBandPoisson
