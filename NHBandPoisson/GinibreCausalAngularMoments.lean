module

public import NHBandPoisson.GinibreCausalAngularReadout
public import NHBandPoisson.GinibreAngularCovarianceReplacement

/-! The geometric causal tail controls the cubic replacement in L².
The independent-step variance is linear in the window length. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

variable {m k : ℕ}
local notation "J" => Fin m
local notation "M" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 2200000 in
theorem ginibreCausalAngularCubic_Lp_bounds
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (z : J → Ω → M) (hz : ∀ j, MemLp (z j) 6 μ)
    {v a r : ℝ} (hv : 0≤v) (hNorm : ∀ j, eLpNorm (z j) 6 μ≤ENNReal.ofReal v)
    (ha : |a|≤r) (hhalf : 1/2≤r) (hr : r<1) (N : ℕ) :
    let B := v/(1-r)
    let D := 384*(k:ℝ)*B^3
    (∀ i, MemLp (fun x ↦ ginibreCausalAngularCubic a N (fun j ↦ z j x) i) 2 μ ∧
      (∫ x, (ginibreCausalAngularCubic a N (fun j ↦ z j x) i)^2 ∂μ)≤D^2) ∧
    ∀ i j : J, i<j →
      let F (x : Ω) := ginibreCausalAngularCubic a N (fun d ↦ z d x) j-
        ginibreCausalAngularCubicAfter a N (i.val+1) (fun d ↦ z d x) j
      MemLp (fun x ↦ ginibreCausalAngularCubicAfter a N (i.val+1) (fun d ↦ z d x) j) 2 μ ∧
        (∫ x, (F x)^2 ∂μ)≤(D*r^(j.val-i.val))^2 := by
  intro B D
  let V (i : J) (Q : ℕ) (x : Ω) := ginibreCausalFilterWindow a 0 Q (fun j ↦ z j x) i
  have hr₀ : 0≤r := (abs_nonneg _).trans ha
  have hB : 0≤B := div_nonneg hv (sub_pos.mpr hr).le
  have hD : 0≤D := by unfold D; positivity
  have hV (i : J) (Q : ℕ) : AEStronglyMeasurable (V i Q) μ :=
    (memLp_ginibreCausalFilterWindow z hz a 0 Q i).aestronglyMeasurable
  have hVn (i : J) (Q : ℕ) : eLpNorm (V i Q) 6 μ≤ENNReal.ofReal B := by
    have h := eLpNorm_ginibreCausalFilterWindow_le (by norm_num : (1:ℝ≥0∞)≤6)
      z hNorm ha hr 0 Q i
    refine h.trans_eq ?_
    rw [pow_zero,one_mul,← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_pos.mpr hr).le)]
    congr 1
    unfold B
    simp only [div_eq_mul_inv]
    ring
  have hTail (i : J) (Q : ℕ) : eLpNorm (V i N-V i (min Q N)) 6 μ≤ENNReal.ofReal (B*r^Q) := by
    have h := eLpNorm_ginibreCausalFilterWindow_sub_take_le (by norm_num : (1:ℝ≥0∞)≤6)
      z hNorm ha hr Q N i
    refine h.trans_eq ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hr₀ _) (inv_nonneg.mpr (sub_pos.mpr hr).le))]
    congr 1
    unfold B
    simp only [div_eq_mul_inv]
    ring
  have hSingle (i : J) (Q P : ℕ) :
      let F (x : Ω) := (ginibreAngularMixedCubic (V (ginibreLinePrevious i) Q x) (V i P x)).re
      MemLp F 2 μ ∧ (∫ x, (F x)^2 ∂μ)≤D^2 := by
    intro F
    let S (x : Ω) := ‖V (ginibreLinePrevious i) Q x‖+‖V i P x‖
    have h₁ := hV (ginibreLinePrevious i) Q
    have h₂ := hV i P
    have hS : AEStronglyMeasurable S μ := h₁.norm.add h₂.norm
    have hSn : eLpNorm S 6 μ≤ENNReal.ofReal (2*B) := by
      refine (eLpNorm_norm_add_norm_le (by norm_num) h₁ h₂).trans
        ((add_le_add (hVn _ _) (hVn _ _)).trans_eq ?_)
      rw [← ENNReal.ofReal_add hB hB,two_mul]
    have hF := eLpNorm_ginibreAngularMixedCubic_re_le h₁ h₂ hS
      (fun x ↦ ⟨le_add_of_nonneg_right (norm_nonneg _),le_add_of_nonneg_left (norm_nonneg _)⟩)
    apply ginibreMemLp_two_and_integral_sq_le (aestronglyMeasurable_ginibreAngularMixedCubic_re h₁ h₂) hD
    refine hF.trans ((mul_le_mul' le_rfl (pow_le_pow_left' hSn 3)).trans ?_)
    rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold D
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (pow_nonneg hB 3)]
  constructor
  · intro i
    exact hSingle i N N
  intro i j hij F
  let p := ginibreLinePrevious j
  let K := p.val+1-(i.val+1)
  let L := j.val+1-(i.val+1)
  let X := V p N
  let Y := V j N
  let U := V p (min K N)
  let T := V j (min L N)
  refine ⟨(hSingle j (min K N) (min L N)).1,?_⟩
  let R (x : Ω) := (‖X x‖+‖Y x‖)+(‖U x‖+‖T x‖)
  let Z (x : Ω) := ‖X x-U x‖+‖Y x-T x‖
  have hX : AEStronglyMeasurable X μ := hV _ _
  have hY : AEStronglyMeasurable Y μ := hV _ _
  have hU : AEStronglyMeasurable U μ := hV _ _
  have hT : AEStronglyMeasurable T μ := hV _ _
  have hR : AEStronglyMeasurable R μ := (hX.norm.add hY.norm).add (hU.norm.add hT.norm)
  have hZ : AEStronglyMeasurable Z μ := (hX.sub hU).norm.add (hY.sub hT).norm
  have hRn : eLpNorm R 6 μ≤ENNReal.ofReal (4*B) := by
    have h := eLpNorm_add_le (f:=fun x ↦ ‖X x‖+‖Y x‖) (g:=fun x ↦ ‖U x‖+‖T x‖)
      (μ:=μ) (by norm_num : (1:ℝ≥0∞)≤6)
    refine h.trans ((add_le_add (eLpNorm_norm_add_norm_le (by norm_num) hX hY)
      (eLpNorm_norm_add_norm_le (by norm_num) hU hT)).trans ?_)
    refine (add_le_add (add_le_add (hVn _ _) (hVn _ _))
      (add_le_add (hVn _ _) (hVn _ _))).trans_eq ?_
    rw [← ENNReal.ofReal_add hB hB,← ENNReal.ofReal_add (add_nonneg hB hB) (add_nonneg hB hB)]
    congr 1
    ring
  have hKL : K+1=L := by
    have h' : i.val<j.val := hij
    unfold K L p ginibreLinePrevious
    dsimp only
    omega
  have hPow : r^L≤r^K := by
    rw [← hKL,pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hr₀ _) hr.le
  have hZn : eLpNorm Z 6 μ≤ENNReal.ofReal (2*B*r^K) := by
    refine (eLpNorm_norm_add_norm_le (by norm_num) (hX.sub hU) (hY.sub hT)).trans
      ((add_le_add (hTail _ _) ((hTail j L).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hPow hB)))).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hf : AEStronglyMeasurable F μ :=
    (aestronglyMeasurable_ginibreAngularMixedCubic_re hX hY).sub
      (aestronglyMeasurable_ginibreAngularMixedCubic_re hU hT)
  have hF := eLpNorm_ginibreAngularMixedCubic_difference_le hX hY hU hT hR hZ
    (fun x ↦ by
      have hxn := norm_nonneg (X x)
      have hyn := norm_nonneg (Y x)
      have hun := norm_nonneg (U x)
      have htn := norm_nonneg (T x)
      unfold R
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩)
    (fun x ↦ ⟨le_add_of_nonneg_right (norm_nonneg _),le_add_of_nonneg_left (norm_nonneg _)⟩)
  have hl : 0≤D*r^(j.val-i.val) := mul_nonneg hD (pow_nonneg hr₀ _)
  apply (ginibreMemLp_two_and_integral_sq_le hf hl ?_).2
  refine hF.trans ((mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hRn 2)) hZn).trans ?_)
  rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hL : j.val-i.val=L := by unfold L; omega
  rw [hL,← hKL,pow_succ r K]
  calc
    _ = (D*r^K)*(1/2) := by unfold D; ring
    _ ≤ (D*r^K)*r := mul_le_mul_of_nonneg_left hhalf (mul_nonneg hD (pow_nonneg hr₀ K))
    _ = _ := by ring

private theorem ginibre_memLp_and_eLpNorm_comp {Ω β E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [NormedAddCommGroup E] {μ : Measure Ω} {ν : Measure β}
    {p : ℝ≥0∞} {f : Ω → β} {g : β → E}
    (hf : MeasurePreserving f μ ν) (hg : MemLp g p ν) :
    MemLp (g ∘ f) p μ ∧ eLpNorm (g ∘ f) p μ = eLpNorm g p ν :=
  ⟨hg.comp_measurePreserving hf,eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hf⟩

set_option maxHeartbeats 1200000 in
theorem memLp_and_integral_sq_finsetSum_ginibreCausalAngularCubic_le {μ : Measure M} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (fun z : M ↦ -z) μ μ)
    (hMom : MemLp (id : M → M) 6 μ)
    {v a r : ℝ} (hv : 0 ≤ v) (hNorm : eLpNorm (id : M → M) 6 μ ≤ ENNReal.ofReal v)
    (ha : |a| ≤ r) (hhalf : 1/2 ≤ r) (hr : r < 1) (N : ℕ) (s : Finset J) :
    MemLp (fun z : J → M ↦ ∑ i ∈ s, ginibreCausalAngularCubic a N z i) 2
      (Measure.pi (fun _ : J ↦ μ)) ∧
    (∫ z : J → M, (∑ i ∈ s, ginibreCausalAngularCubic a N z i)^2 ∂Measure.pi (fun _ : J ↦ μ)) ≤
      (m:ℝ)*(384*(k:ℝ)*(v/(1-r))^3)^2*(2*(1-r)⁻¹) := by
  let P := Measure.pi (fun _ : J ↦ μ)
  let z (i : J) : (J → M) → M := Function.eval i
  have hp (i : J) : MeasurePreserving (z i) P μ := measurePreserving_eval _ i
  have hEval (i : J) : MemLp (z i) 6 P ∧ eLpNorm (z i) 6 P = eLpNorm (id : M → M) 6 μ :=
    ginibre_memLp_and_eLpNorm_comp (hp i) hMom
  have hLp (i : J) : MemLp (z i) 6 P := (hEval i).1
  have hn (i : J) : eLpNorm (z i) 6 P ≤ ENNReal.ofReal v := (hEval i).2.le.trans hNorm
  obtain ⟨hSingle,hTail⟩ := ginibreCausalAngularCubic_Lp_bounds z hLp hv hn ha hhalf hr N
  let X (i : J) (x : J → M) := if i ∈ s then ginibreCausalAngularCubic a N x i else 0
  have hX (i : J) : MemLp (X i) 2 P := by
    by_cases hi : i ∈ s
    · simpa only [X,ite_eq_left hi] using (hSingle i).1
    · rw [show X i = 0 by funext x; simp [X,hi]]
      exact MemLp.zero
  have hMean (i : J) : (∫ x, X i x ∂P) = 0 := by
    by_cases hi : i ∈ s
    · simpa only [X,ite_eq_left hi] using integral_ginibreCausalAngularCubic_eq_zero hμ a N i
    · simp only [X,ite_eq_right hi,integral_zero]
  let D := 384*(k:ℝ)*(v/(1-r))^3
  have hD : 0 ≤ D := by unfold D; positivity
  have hSq (i : J) : (∫ x, (X i x)^2 ∂P) ≤ D^2 := by
    by_cases hi : i ∈ s
    · simpa only [X,ite_eq_left hi] using (hSingle i).2
    · simpa only [X,ite_eq_right hi,zero_pow (by decide : (2:ℕ) ≠ 0),integral_zero] using sq_nonneg D
  have hTail' (i j : J) (hij : i < j) :
      ∃ Z : (J → M) → ℝ, MemLp Z 2 P ∧ IndepFun (X i) Z P ∧
        (∫ x, (X j x-Z x)^2 ∂P) ≤ (D*r^(j.val-i.val))^2 := by
    by_cases hj : j ∈ s
    · let Z (x : J → M) := ginibreCausalAngularCubicAfter a N (i.val+1) x j
      refine ⟨Z,(hTail i j hij).1,?_,?_⟩
      · by_cases hi : i ∈ s
        · simpa only [X,ite_eq_left hi] using indepFun_ginibreCausalAngularCubic_after (μ:=μ) a N i j
        · simpa only [X,ite_eq_right hi] using indepFun_const_left (μ:=P) (0:ℝ) Z
      · simpa only [X,ite_eq_left hj] using (hTail i j hij).2
    · refine ⟨fun _ ↦ 0,MemLp.zero,indepFun_const_right (X i) (0:ℝ),?_⟩
      simpa only [X,ite_eq_right hj,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),integral_zero] using
        sq_nonneg (D*r^(j.val-i.val))
  have h := integral_sq_sum_le_of_ginibreIndependentReplacements P X hX hMean
    hD ((abs_nonneg _).trans ha) hr hSq hTail'
  have hs : (Finset.univ : Finset J).filter (· ∈ s) = s := by ext; simp
  refine ⟨memLp_finsetSum _ (fun i _ ↦ (hSingle i).1),?_⟩
  simpa only [X,← Finset.sum_filter,hs,P,D] using h

set_option maxHeartbeats 1200000 in
theorem integral_sq_finsetSum_ginibreCausalAngularCubic_le {μ : Measure M} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (fun z : M ↦ -z) μ μ)
    (hMom : MemLp (id : M → M) 6 μ)
    {v a r : ℝ} (hv : 0 ≤ v) (hNorm : eLpNorm (id : M → M) 6 μ ≤ ENNReal.ofReal v)
    (ha : |a| ≤ r) (hhalf : 1/2 ≤ r) (hr : r < 1) (N : ℕ) (s : Finset J) :
    (∫ z : J → M, (∑ i ∈ s, ginibreCausalAngularCubic a N z i)^2 ∂Measure.pi (fun _ : J ↦ μ)) ≤
      (m:ℝ)*(384*(k:ℝ)*(v/(1-r))^3)^2*(2*(1-r)⁻¹) := by
  exact (memLp_and_integral_sq_finsetSum_ginibreCausalAngularCubic_le hμ hMom hv hNorm ha hhalf hr N s).2

set_option maxHeartbeats 1200000 in
theorem integral_sq_sum_ginibreCausalAngularCubic_le {μ : Measure M} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (fun z : M ↦ -z) μ μ)
    (hMom : MemLp (id : M → M) 6 μ)
    {v a r : ℝ} (hv : 0 ≤ v) (hNorm : eLpNorm (id : M → M) 6 μ ≤ ENNReal.ofReal v)
    (ha : |a| ≤ r) (hhalf : 1/2 ≤ r) (hr : r < 1) (N : ℕ) :
    (∫ z : J → M, (∑ i : J, ginibreCausalAngularCubic a N z i)^2 ∂Measure.pi (fun _ : J ↦ μ)) ≤
      (m:ℝ)*(384*(k:ℝ)*(v/(1-r))^3)^2*(2*(1-r)⁻¹) := by
  simpa using
    integral_sq_finsetSum_ginibreCausalAngularCubic_le hμ hMom hv hNorm ha hhalf hr N Finset.univ

end NHBandPoisson
