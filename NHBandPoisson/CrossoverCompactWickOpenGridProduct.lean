module

public import NHBandPoisson.CrossoverCompactWickGaussianLimit
public import NHBandPoisson.CrossoverWickChannelOpenGridProduct
public import NHBandPoisson.CrossoverScalarCubicIndependentBridgeGrid

/-! The full compact Gaussian Wick score and all unfiltered innovation
paths have a product weak limit at any fixed ordered time grid. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory NNReal

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable {k : ℕ}
local notation "Mat" => Matrix (Fin k) (Fin k) ℂ

omit [Nonempty I] in
theorem exists_sum_abs_crossoverCompactWickInfiniteCoefficient_le (H : I→Mat)
    {δ q₀ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m,
      (∑ j ∈ crossoverCompactWickTerms I (Finset.range m),
        |crossoverCompactWickCoefficient H (crossoverScalarInfiniteARWeight q₀) j|) ≤ M := by
  let M₀ := ∑ b : Fin 2 × (I × (I × I)), |crossoverCompactWickMatrixCoefficient H b|
  have hM₀ : 0≤M₀ := Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
  let D := 12/δ^2
  have hD : 0≤D := by dsimp [D]; positivity
  refine ⟨M₀*D^3, by positivity, fun m ↦ ?_⟩
  rw [sum_abs_crossoverCompactWickCoefficient]
  have hW (j : ℕ) := tendsto_crossoverScalarARWeight hδ hδ' h₀ h₀' (fun _ ↦ q₀) tendsto_const_nhds
    (Eventually.of_forall fun _ ↦ ⟨h₀,h₀'⟩) id tendsto_id j
  have hD' : (∑ j ∈ Finset.range m, |crossoverScalarInfiniteARWeight q₀ j|) ≤ D := by
    apply le_of_tendsto (tendsto_finsetSum _ fun j _ ↦ (hW j).abs)
    filter_upwards [eventually_ge_atTop m, eventually_gt_atTop 0] with n hm hn
    have h := sum_abs_crossoverScalarARWeight_tail_le h₀ hδ hδ' h₀' hn (Nat.zero_le _)
    simp only [Nat.Ico_zero_eq_range, pow_zero, mul_one] at h
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) (fun _ _ _ ↦ abs_nonneg _)).trans h
  gcongr

set_option maxHeartbeats 10000000 in
omit [Nonempty I] in
theorem exists_crossoverCompactWickScore_retained_sq_error (H : I→Mat)
    {δ q₀ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ) (L : ℕ→ℕ) (hL : Tendsto L atTop atTop) :
    let ν n := Measure.pi (fun _ : Fin (L n)×I ↦ gaussianReal 0 1)
    let X n := crossoverCompactWickScore H (crossoverScalarARWeight (q n) (L n)) (L n)
    let Y m n := crossoverNormalizedChannelWickSumOn
      (crossoverCompactWickTerms I (Finset.range m)) crossoverCompactWickLag crossoverCompactWickLabel
      (crossoverCompactWickCoefficient H (crossoverScalarInfiniteARWeight q₀))
      (crossoverRetainedWickSites (L n) ((m+1)^2) m)
    ∃ D : ℕ→ℝ,Tendsto D atTop (𝓝 0) ∧
      ∀ m,∀ᶠ n in atTop,(∫ x,(Y m n x-X n x)^2 ∂ν n)≤D m := by
  intro ν X Y
  let B m := crossoverCompactWickTerms I (Finset.range m)
  let c := crossoverCompactWickCoefficient H (crossoverScalarInfiniteARWeight q₀)
  let s (m : ℕ) := (m+1)^2
  let U (m n : ℕ) := crossoverNormalizedChannelWickSumOn (L := L n) (B m)
    crossoverCompactWickLag crossoverCompactWickLabel c Finset.univ
  obtain ⟨M,hM₀,hBound⟩ := exists_sum_abs_crossoverCompactWickInfiniteCoefficient_le H hδ hδ' h₀ h₀'
  obtain ⟨e,he,hE⟩ := exists_crossoverCompactWickScore_frozen_sq_error H hδ hδ' h₀ h₀' q hq hBulk L hL
  have hE' (m : ℕ) : ∀ᶠ n in atTop, (∫ x, (X n x-U m n x)^2 ∂ν n) ≤ e m := hE m
  let C := 18*M^2
  let D m := 2*e m+4*C/(m+1:ℝ)
  have hD : Tendsto D atTop (𝓝 0) := by
    have h := (he.const_mul 2).add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (4*C))
    simpa only [D,mul_zero,zero_add,div_eq_mul_inv,one_mul] using h
  refine ⟨D,hD,fun m ↦ ?_⟩
  let d := s m+m
  have hd : 0<d := by unfold d s; positivity
  have hdm : (m:ℝ)/(d:ℝ)≤1/(m+1:ℝ) := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hd) (by positivity : 0<(m:ℝ)+1)]
    unfold d s
    push_cast
    nlinarith
  have hFrac := (tendsto_crossoverOmittedBlockFraction hd L hL).eventually_lt_const
    (show (m:ℝ)/(d:ℝ)<2/(m+1:ℝ) from hdm.trans_lt
      (div_lt_div_of_pos_right (by norm_num) (by positivity)))
  filter_upwards [hE' m,hFrac] with n hn hf
  have hOmit : (∫ x, (U m n x-Y m n x)^2 ∂ν n)≤2*C/(m+1:ℝ) := by
    have h := integral_sq_crossoverNormalizedChannelWickSum_diff_le (L := L n) (B m) crossoverCompactWickLag
      crossoverCompactWickLabel c (Finset.subset_univ (crossoverRetainedWickSites (L n) (s m) m))
    rw [card_crossoverOmittedWickSites] at h
    calc
      _ ≤ _ := h
      _ ≤ 18*(2/(m+1:ℝ))*M^2 := by
        gcongr
        exact hBound m
      _ = _ := by unfold C; ring
  have hLX : MemLp (X n) 2 (ν n) := memLp_crossoverCompactWickScore _ _ _
  have hLU : MemLp (U m n) 2 (ν n) := memLp_crossoverNormalizedChannelWickSumOn _ _ _ _ _
  have hLY : MemLp (Y m n) 2 (ν n) := memLp_crossoverNormalizedChannelWickSumOn _ _ _ _ _
  have hI : Integrable (fun x ↦ (Y m n x-X n x)^2) (ν n) := (hLY.sub hLX).integrable_sq
  have hI₁ : Integrable (fun x ↦ (X n x-U m n x)^2) (ν n) := (hLX.sub hLU).integrable_sq
  have hI₂ : Integrable (fun x ↦ (U m n x-Y m n x)^2) (ν n) := (hLU.sub hLY).integrable_sq
  have hB : (∫ x, (Y m n x-X n x)^2 ∂ν n)≤D m := by
    calc
      _ ≤ ∫ x, 2*(X n x-U m n x)^2+2*(U m n x-Y m n x)^2 ∂ν n := by
        refine integral_mono hI ((hI₁.const_mul _).add (hI₂.const_mul _)) fun x ↦ ?_
        nlinarith only [sq_nonneg (X n x-2*U m n x+Y m n x)]
      _ ≤ _ := by
        rw [integral_add (hI₁.const_mul _) (hI₂.const_mul _),integral_const_mul,integral_const_mul]
        exact (add_le_add (mul_le_mul_of_nonneg_left hn (by norm_num))
          (mul_le_mul_of_nonneg_left hOmit (by norm_num))).trans_eq (by unfold D; ring)
  exact hB

set_option maxHeartbeats 16000000 in
theorem exists_tendsto_crossoverCompactWick_iidOpenGrid_productLaw (H : I→Mat)
    {r : ℕ} (t : Fin (r+1) → unitInterval) (ht : StrictMono t) (h₀t : t 0=0) (h₁t : t (Fin.last r)=1)
    {δ q₀ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop, 0≤q n ∧ q n≤1-δ) (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) :
    let L n := l n+1
    let μ n := crossoverChannelGaussianProbability I (L n)
    let X n := crossoverCompactWickScore H (crossoverScalarARWeight (q n) (L n)) (L n)
    let Z n := crossoverChannelIidOpenGrid (I := I) (l n) t
    ∃ (σ : ℝ≥0) (Q : ProbabilityMeasure (Fin (r+1) → I → ℝ)),
      Tendsto (fun n ↦ (μ n).map (fun x ↦ (X n x,Z n x))) atTop
        (𝓝 ((zeroMeanGaussianLaw σ).prod Q)) ∧
      Tendsto (fun n ↦ (μ n).map (Z n)) atTop (𝓝 Q) := by
  intro L μ X Z
  classical
  let w₀ := crossoverScalarInfiniteARWeight q₀
  let B (m : ℕ) := crossoverCompactWickTerms I (Finset.range m)
  let c := crossoverCompactWickCoefficient H w₀
  let s (m : ℕ) := (m+1)^2
  let Y (m n : ℕ) := crossoverNormalizedChannelWickSumOn (B m) crossoverCompactWickLag crossoverCompactWickLabel c
    (crossoverRetainedWickSites (L n) (s m) m)
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_succ (l n)) hl
  have hX (n : ℕ) : Measurable (X n) :=
    measurable_crossoverNormalizedChannelWickSumOn _ _ _ _ _
  have hY (m n : ℕ) : Measurable (Y m n) := measurable_crossoverNormalizedChannelWickSumOn _ _ _ _ _
  have hZ (n : ℕ) : Measurable (Z n) := measurable_crossoverChannelIidOpenGrid _ _
  obtain ⟨σ,h⟩ := exists_tendstoInDistribution_crossoverCompactWickScore H hδ hδ' h₀ h₀' q hq hBulk L hL
  have hMain : Tendsto (fun n ↦ (μ n).map (X n)) atTop (𝓝 (zeroMeanGaussianLaw σ)) := by
    have hh := h.tendsto
    simp only [Measure.map_id] at hh
    refine hh.congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    rfl
  have hModel (m : ℕ) : ∃ (G : ProbabilityMeasure ℝ) (Q : ProbabilityMeasure (Fin (r+1) → I → ℝ)),
      Tendsto (fun n ↦ (μ n).map (fun x ↦ (Y m n x,Z n x))) atTop (𝓝 (G.prod Q)) ∧
      Tendsto (fun n ↦ (μ n).map (Z n)) atTop (𝓝 Q) :=
    exists_tendsto_crossoverRetainedChannelWick_iidOpenGrid_productLaw (by unfold s; positivity)
      t ht h₀t h₁t (B m) crossoverCompactWickLag crossoverCompactWickLabel c
      (fun _ hb r ↦ crossoverCompactWickLag_le hb r) l hl
  choose Gm Qm hM hQ using hModel
  let Q := Qm 0
  have hMQ (m : ℕ) : Tendsto (fun n ↦ (μ n).map (fun x ↦ (Y m n x,Z n x))) atTop (𝓝 ((Gm m).prod Q)) := by
    have hqₘ : Qm m = Q := tendsto_nhds_unique (hQ m) (hQ 0)
    rw [← hqₘ]
    exact hM m
  let ν (n : ℕ) := (μ n : Measure (Fin (L n) × I → ℝ))
  obtain ⟨D,hD,hErr⟩ := exists_crossoverCompactWickScore_retained_sq_error
    H hδ hδ' h₀ h₀' q hq hBulk L hL
  refine ⟨σ,Q, tendsto_probabilityMeasure_map_prod_of_approximate_product μ X Y Z hX hY hZ
    (zeroMeanGaussianLaw σ) Gm Q hMain hMQ D hD ?_, hQ 0⟩
  intro m ε hε
  filter_upwards [hErr m] with n hB
  have hLX : MemLp (X n) 2 (ν n) := memLp_crossoverCompactWickScore _ _ _
  have hLY : MemLp (Y m n) 2 (ν n) := memLp_crossoverNormalizedChannelWickSumOn _ _ _ _ _
  have hI : Integrable (fun x ↦ (Y m n x-X n x)^2) (ν n) := (hLY.sub hLX).integrable_sq
  let A := {x : Fin (L n) × I → ℝ | ε<dist (Y m n x) (X n x)}
  have hSub : A⊆{x | ε^2≤(Y m n x-X n x)^2} := by
    intro x hx
    change ε<dist (Y m n x) (X n x) at hx
    rw [Real.dist_eq] at hx
    exact (le_of_lt ((sq_lt_sq₀ hε.le (abs_nonneg _)).mpr hx)).trans_eq (sq_abs _)
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all (ν n) fun x ↦ sq_nonneg (Y m n x-X n x)) hI (ε^2)
  change (ν n).real A≤D m/ε^2
  refine (measureReal_mono hSub).trans ((le_div_iff₀ (sq_pos_of_pos hε)).mpr ?_)
  rw [mul_comm]
  exact h.trans hB

end NHBandPoisson
