module

public import NHBandPoisson.CrossoverCriticalFrameTransferMGF
public import NHBandPoisson.GinibreFrameGreedyTransferTail

/-! A linear exponential of the greedy count has a bounded moment at a
bounded aspect ratio, for any fixed power. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem exists_lintegral_exp_count_le_of_exp_tail (p : ℝ) {C : ℝ≥0∞} (hC : C≠⊤) :
    ∃ D : ℝ≥0∞, D≠⊤ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (_hμ : μ Set.univ≤1)
        (N : Ω → ℕ) (_hN : Measurable N),
        (∀ j : ℕ, μ {x | j<N x}≤C*ENNReal.ofReal (Real.exp (-(p+1)*(j:ℝ)))) →
        (∫⁻ x, ENNReal.ofReal (Real.exp (p*(N x:ℝ))) ∂μ)≤D := by
  let r := ENNReal.ofReal (Real.exp (-1))
  let S := C*ENNReal.ofReal (Real.exp p)
  have hr : r<1 := by
    rw [← ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff zero_lt_one,Real.exp_lt_one_iff]
    norm_num
  have hS : S≠⊤ := ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top
  refine ⟨1+S*(1-r)⁻¹,ENNReal.add_ne_top.mpr ⟨by simp,ENNReal.mul_ne_top hS
    (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hr).ne')⟩,?_⟩
  intro Ω _ μ hμ N hN hTail
  let E (j : ℕ) : Set Ω := {x | j<N x}
  let K (j : ℕ) := ENNReal.ofReal (Real.exp (p*((j+1:ℕ):ℝ)))
  let f (j : ℕ) := (E j).indicator (fun _ : Ω ↦ K j)
  have hE (j : ℕ) : MeasurableSet (E j) := measurableSet_lt measurable_const hN
  have hf (j : ℕ) : Measurable (f j) := measurable_const.indicator (hE j)
  have hDom (x : Ω) : ENNReal.ofReal (Real.exp (p*(N x:ℝ)))≤1+∑' j, f j x := by
    cases h : N x with
    | zero =>
      simp only [Nat.cast_zero,mul_zero,Real.exp_zero,ENNReal.ofReal_one]
      exact le_self_add
    | succ j =>
      have hj : x∈E j := by change j<N x; omega
      change K j≤1+∑' j, f j x
      have he : f j x≤∑' a, f a x := ENNReal.le_tsum (f:=fun a ↦ f a x) j
      change (E j).indicator (fun _ : Ω ↦ K j) x≤_ at he
      rw [Set.indicator_of_mem hj] at he
      exact he.trans le_add_self
  have hTerm (j : ℕ) : (∫⁻ x, f j x ∂μ)≤S*r^j := by
    unfold f
    rw [lintegral_indicator_const (hE j),mul_comm (K j) (μ (E j))]
    have hTail' := mul_le_mul' (show μ (E j)≤_ from hTail j) (le_refl (K j))
    refine hTail'.trans ?_
    have he : p*((j+1:ℕ):ℝ)-(p+1)*(j:ℝ)=p+(j:ℝ)*(-1) := by
      rw [Nat.cast_succ]
      ring
    unfold S r K
    rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul,mul_assoc,mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_nonneg (-(p+1)*(j:ℝ))),
      ← ENNReal.ofReal_mul (Real.exp_nonneg p),← Real.exp_add,← Real.exp_add]
    apply mul_le_mul' le_rfl
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [he]))
  refine (lintegral_mono hDom).trans ?_
  rw [lintegral_add_left measurable_const,lintegral_const,one_mul,lintegral_tsum (fun j ↦ (hf j).aemeasurable)]
  refine add_le_add hμ ((ENNReal.tsum_le_tsum hTerm).trans_eq ?_)
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]



theorem ginibreMeasure_ge_of_lintegral_exp_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {H : Ω → ℝ} (hH : Measurable H)
    {C : ℝ≥0∞} {t a u : ℝ} (ht : 0≤t)
    (hM : (∫⁻ x, ENNReal.ofReal (Real.exp (t*H x)) ∂μ)≤C*ENNReal.ofReal (Real.exp a)) :
    μ {x | u≤H x}≤C*ENNReal.ofReal (Real.exp (a-t*u)) := by
  let F (x : Ω) := ENNReal.ofReal (Real.exp (t*H x))
  let r := ENNReal.ofReal (Real.exp (t*u))
  have hF : Measurable F := (Real.measurable_exp.comp (hH.const_mul t)).ennreal_ofReal
  have hr : r≠0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hSub : {x | u≤H x}⊆{x | r≤F x} := fun x hx ↦
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ht))
  refine (measure_mono hSub).trans ((meas_ge_le_lintegral_div hF.aemeasurable hr ENNReal.ofReal_ne_top).trans ?_)
  refine (ENNReal.div_le_div_right hM r).trans_eq ?_
  unfold r
  rw [div_eq_mul_inv,mul_assoc,← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
    ← Real.exp_neg,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,sub_eq_add_neg]

theorem exists_lintegral_exp_ginibreFrameTangentGreedyIntervalCount_le_of_ratio_le
    {δ D : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hD : 0≤D) (k : ℕ) {m : ℝ≥0∞} (hm : m≠0) :
    ∃ ε₀ τ : ℝ, 0<ε₀ ∧ 0<τ ∧ ∀ p : ℝ, 0≤p → ∃ C : ℝ≥0∞, C≠⊤ ∧
      ∀ {n W : ℕ}, 3≤n+1 → 0<W →
        ∀ {q ε : ℝ}, 0≤q → q≤1-δ → 0<ε → ε≤ε₀ → (n+1:ℝ)/W≤D →
        m≤ginibreFrameTrueTangentMeasure k n W q Set.univ →
        (∫⁻ x in ginibreFrameClippingBox (k:=k) (n:=n) ε,
          ENNReal.ofReal (Real.exp (p*(ginibreFrameTangentGreedyIntervalCount τ x:ℝ)))
            ∂ginibreFrameNormalizedTrueTangentMeasure k n W q)≤C := by
  obtain ⟨ε₀,E,A,B,hε,hE,hA,hB,H⟩ :=
    exists_lintegral_exp_ginibreFrameTrueTransfer_le_of_ratio_le (D:=D) hδ hδ' k hm
  let τ := A*Real.sqrt D+1
  refine ⟨ε₀,τ,hε,by dsimp only [τ]; positivity,?_⟩
  intro p hp
  let t := p+1
  let E₁ := E*ENNReal.ofReal (Real.exp (B*t^2*D))
  have ht : 0≤t := by dsimp only [t]; positivity
  have hE₁ : E₁≠⊤ := ENNReal.mul_ne_top hE ENNReal.ofReal_ne_top
  obtain ⟨C,hC,Hcount⟩ := exists_lintegral_exp_count_le_of_exp_tail p hE₁
  refine ⟨C,hC,?_⟩
  intro n W hL hW q ε hq hBulk hε' hCut hh hMass
  let x₀ := ginibreFrameTrueTangentMeasure k n W q Set.univ
  let μ₀ := ginibreFrameNormalizedTrueTangentMeasure k n W q
  let μ := μ₀.restrict (ginibreFrameClippingBox ε)
  have hμ₀ : μ₀ Set.univ≤1 := by
    unfold μ₀ ginibreFrameNormalizedTrueTangentMeasure
    change x₀⁻¹*x₀≤1
    by_cases h : x₀=0
    · simp [h]
    by_cases hTop : x₀=⊤
    · simp [hTop]
    rw [ENNReal.inv_mul_cancel h hTop]
  have hμ : μ Set.univ≤1 := (Measure.restrict_le_self _).trans hμ₀
  apply Hcount μ hμ (ginibreFrameTangentGreedyIntervalCount τ)
    (measurable_ginibreFrameTangentGreedyIntervalCount τ)
  intro j
  let h := (n+1:ℝ)/W
  have hSub : {x : GinibreHermitianComponent (k+1) → RingIncrements (n+1) |
      j<ginibreFrameTangentGreedyIntervalCount τ x}⊆
      {x | (j:ℝ)*τ≤ginibreFrameTangentDisjointTransferLog j x} := fun x hx ↦
    ginibreFrameTangentGreedyIntervalCount_gt_imp_transfer τ j x hx
  refine (measure_mono hSub).trans ((ginibreMeasure_ge_of_lintegral_exp_le μ
    (measurable_ginibreFrameTangentDisjointTransferLog j) ht
    (H hL hW hq hBulk hε' hCut hh hMass j ht)).trans ?_)
  unfold E₁
  conv_rhs => rw [mul_assoc,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
  apply mul_le_mul' le_rfl
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have h₁ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh)
    (show 0≤A*t*(j:ℝ) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hh (mul_nonneg hB.le (sq_nonneg t))
  change A*t*(j:ℝ)*Real.sqrt h+B*t^2*h-t*((j:ℝ)*τ)≤B*t^2*D+(-(p+1))*(j:ℝ)
  dsimp only [τ,t] at *
  linarith only [h₁,h₂,show (p+1)*((j:ℝ)*(A*Real.sqrt D+1))=
    A*(p+1)*(j:ℝ)*Real.sqrt D+(p+1)*j by ring]

end NHBandPoisson
