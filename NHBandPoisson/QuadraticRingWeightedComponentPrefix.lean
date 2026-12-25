module

public import NHBandPoisson.QuadraticRingWeightedPrefix
public import Mathlib.Algebra.Order.Chebyshev

/-! Fixed families of weighted bridge components have a common
prefix envelope with a uniform moment bound. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

variable {ι : Type*} [Fintype ι] {n : ℕ}
local notation "T" => RingIncrements (n+1)
local notation "I" => Fin (n+1)

def quadraticRingWeightedComponentPrefixSize (b : ι → I → ℝ) (x : ι → T) : ℝ :=
  ∑ c, ‖gaussianWeightedPrefixPath (b c) (WithLp.toLp 2 (x c).val)‖

theorem quadraticRingWeightedComponentPrefixSize_nonneg (b : ι → I → ℝ) (x : ι → T) :
    0 ≤ quadraticRingWeightedComponentPrefixSize b x :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

set_option maxHeartbeats 2000000 in
theorem measurable_quadraticRingWeightedComponentPrefixSize :
    Measurable (fun z : (ι → I → ℝ) × (ι → T) ↦
      quadraticRingWeightedComponentPrefixSize z.1 z.2) := by
  let u (z : T) : EuclideanSpace ℝ I := WithLp.toLp 2 z.val
  have hU : Measurable u := (MeasurableEquiv.toLp 2 (I → ℝ)).measurable.comp measurable_subtype_coe
  unfold quadraticRingWeightedComponentPrefixSize
  apply Finset.measurable_fun_sum
  intro c _
  let P := (ι → I → ℝ) × (ι → T)
  let F (z : P) : (I → ℝ) × EuclideanSpace ℝ I := (z.1 c, u (z.2 c))
  have h₁ : Measurable (fun z : P ↦ z.1 c) := (measurable_pi_apply c).comp measurable_fst
  have h₂ : Measurable (fun z : P ↦ u (z.2 c)) :=
    hU.comp ((measurable_pi_apply c).comp measurable_snd)
  have hF : Measurable F := h₁.prodMk h₂
  exact continuous_norm.measurable.comp (continuous_gaussianWeightedPrefixPath_joint.measurable.comp hF)

theorem measurable_quadraticRingWeightedComponentPrefixSize_fixed (b : ι → I → ℝ) :
    Measurable (quadraticRingWeightedComponentPrefixSize b) := by
  unfold quadraticRingWeightedComponentPrefixSize
  apply Finset.measurable_fun_sum
  intro c _
  let e (x : T) : EuclideanSpace ℝ I := WithLp.toLp 2 x.val
  have he : Measurable e :=
    (MeasurableEquiv.toLp 2 (I → ℝ)).measurable.comp measurable_subtype_coe
  have hc : Measurable (fun x : ι → T ↦ e (x c)) := he.comp (measurable_pi_apply c)
  exact (gaussianWeightedPrefixPath (b c)).continuous.norm.measurable.comp hc

theorem abs_sum_weightedComponent_prefix_le (b : ι → I → ℝ) (x : ι → T) (j : I) :
    |∑ i ∈ prefixBonds j, ∑ c, b c i * (x c).val i| ≤
      quadraticRingWeightedComponentPrefixSize b x := by
  rw [Finset.sum_comm]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro c _
  rw [← gaussianWeightedPrefixPath_apply_site (b c) (WithLp.toLp 2 (x c).val) j]
  let t : unitInterval := ⟨(j.val : ℝ)/((n+1:ℕ):ℝ),
    ⟨by positivity, (div_le_one₀ (Nat.cast_pos.mpr j.pos)).mpr (by exact_mod_cast j.isLt.le)⟩⟩
  simpa only [Real.norm_eq_abs] using
    ContinuousMap.norm_coe_le_norm (gaussianWeightedPrefixPath (b c) (WithLp.toLp 2 (x c).val)) t

theorem abs_sum_weightedComponent_le (b : ι → I → ℝ) (x : ι → T) :
    |∑ i, ∑ c, b c i * (x c).val i| ≤ quadraticRingWeightedComponentPrefixSize b x := by
  rw [Finset.sum_comm]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro c _
  rw [← gaussianWeightedPrefixPath_one (b c) (WithLp.toLp 2 (x c).val)]
  simpa only [Real.norm_eq_abs] using
    ContinuousMap.norm_coe_le_norm (gaussianWeightedPrefixPath (b c) (WithLp.toLp 2 (x c).val))
      (1 : unitInterval)

set_option maxHeartbeats 2200000 in
theorem exists_quadraticRingWeightedComponentPrefixSize_evenMoments
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (p : ℕ) :
    ∃ K > (0:ℝ), ∀ {q W : ℝ}, 0≤q → q≤1-δ → 0<W →
      ∀ (n : ℕ) {ι : Type*} [Fintype ι] (b : ι → Fin (n+1) → ℝ) {A : ℝ},
      0<A → (∀ c i, |b c i| ≤ A) →
      let ρ : Measure (RingIncrements (n+1)) := quadraticRingGaussianIncrementLaw q W n
      let μ := Measure.pi (fun _ : ι ↦ ρ)
      let G := quadraticRingWeightedComponentPrefixSize b
      Integrable (fun x ↦ (G x)^((p+1)*2)) μ ∧
        (∫ x, (G x)^((p+1)*2) ∂μ) ≤
          K * (Fintype.card ι:ℝ)^((p+1)*2) * (A*Real.sqrt ((n+1:ℝ)/W))^((p+1)*2) := by
  obtain ⟨K,hK,hMoment⟩ := exists_quadraticRingWeightedPrefix_evenMoments hδ hδ' (p+1)
  refine ⟨K,hK,?_⟩
  intro q W hq hq' hW n ι _ b A hA hb ρ μ G
  let m := (p+1)*2
  let V (c : ι) (x : ι → RingIncrements (n+1)) :=
    ‖gaussianWeightedPrefixPath (b c) (WithLp.toLp 2 (x c).val)‖
  let B := (Fintype.card ι:ℝ)^(m-1)
  let a := A*Real.sqrt ((n+1:ℝ)/W)
  have huv (c : ι) :
      Integrable (fun x ↦ (V c x)^m) μ ∧
        (∫ x, (V c x)^m ∂μ)≤K*a^m := by
    let f (x : RingIncrements (n+1)) :=
      ‖gaussianWeightedPrefixPath (b c) (WithLp.toLp 2 x.val)‖^m
    have hEval : MeasurePreserving (fun x : ι → RingIncrements (n+1) ↦ x c) μ ρ :=
      measurePreserving_eval (fun _ : ι ↦ ρ) c
    have he : (Measure.map (fun x : ι → RingIncrements (n+1) ↦ x c) μ) = ρ := hEval.map_eq
    have h := hMoment hq hq' hW n (b c) hA (hb c)
    have hf : Integrable f (Measure.map (fun x : ι → RingIncrements (n+1) ↦ x c) μ) := by
      rw [he]
      exact h.1
    refine ⟨hf.comp_measurable hEval.measurable,?_⟩
    change (∫ x, f (x c) ∂μ)≤_
    rw [← integral_map hEval.measurable.aemeasurable hf.aestronglyMeasurable,he]
    exact h.2
  have hDom (x : ι → RingIncrements (n+1)) :
      (G x)^m ≤ B * ∑ c, (V c x)^m := by
    have hm : m-1+1=m := by unfold m; omega
    have h := pow_sum_le_card_mul_sum_pow (s:=Finset.univ)
      (f:=fun c ↦ V c x) (fun c _ ↦ norm_nonneg _) (m-1)
    rw [hm, Finset.card_univ] at h
    change (∑ c, V c x)^m ≤ (Fintype.card ι:ℝ)^(m-1) * ∑ c, (V c x)^m
    exact h
  have hB : 0≤B := by unfold B; positivity
  have hI := (integrable_finsetSum _ (fun c (_ : c ∈ Finset.univ) ↦ (huv c).1)).const_mul B
  have hG : Measurable G := measurable_quadraticRingWeightedComponentPrefixSize_fixed b
  have hG₀ (x : ι → RingIncrements (n+1)) : 0≤G x :=
    quadraticRingWeightedComponentPrefixSize_nonneg b x
  have hGI : Integrable (fun x ↦ (G x)^m) μ := hI.mono' (hG.pow_const m).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (pow_nonneg (hG₀ x) _)]; exact hDom x)
  refine ⟨hGI,(integral_mono hGI hI hDom).trans ?_⟩
  rw [integral_const_mul,integral_finsetSum _ (fun c _ ↦ (huv c).1)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun c _ ↦ (huv c).2)) hB).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hm : m-1+1=m := by unfold m; omega
  change (Fintype.card ι:ℝ)^(m-1)*((Fintype.card ι:ℝ)*(K*a^m))=K*(Fintype.card ι:ℝ)^m*a^m
  have hPow : (Fintype.card ι:ℝ)^m = (Fintype.card ι:ℝ)^(m-1)*(Fintype.card ι:ℝ) :=
    hm ▸ pow_succ _ (m-1)
  rw [hPow]
  ring

end NHBandPoisson
