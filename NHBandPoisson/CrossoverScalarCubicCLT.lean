module

public import NHBandPoisson.CrossoverFiniteRangeWickCLT
public import NHBandPoisson.CrossoverScalarWickFilter

/-! The regular-chart cyclic scalar cubic has a centered Gaussian
limit under the pinned reference, including the winding shift. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ProbabilityTheory NNReal

namespace NHBandPoisson

def crossoverScalarInfiniteARWeight (q : ℝ) (j : ℕ) : ℝ :=
  (Real.sqrt (crossoverScalarARScale q))⁻¹ * (crossoverScalarARParameter q)^j

theorem tendsto_crossoverScalarARWeight {δ q₀ : ℝ}
    (hδ : 0<δ) (hδ₁ : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop, 0≤q n ∧ q n≤1-δ)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (j : ℕ) :
    Tendsto (fun n ↦ crossoverScalarARWeight (q n) (L n) j)
      atTop (𝓝 (crossoverScalarInfiniteARWeight q₀ j)) := by
  let r (n : ℕ) := crossoverScalarARParameter (q n)
  let r₀ := crossoverScalarARParameter q₀
  let κ₀ := crossoverScalarARScale q₀
  let b := 1-δ/2
  have hκ₀ : 0<κ₀ := (by norm_num : (0:ℝ)<1/9).trans_le
    (crossoverScalarAR_coefficients h₀ hδ hδ₁ h₀').1
  have hr : Tendsto r atTop (𝓝 r₀) :=
    (continuousAt_crossoverScalarARParameter h₀ hδ hδ₁ h₀').tendsto.comp hq
  have hκ := (continuous_crossoverScalarARScale.continuousAt.tendsto.comp hq).sqrt.inv₀
    (Real.sqrt_pos.mpr hκ₀).ne'
  have hb : 0≤b := by unfold b; linarith
  have hb' : b<1 := by unfold b; linarith
  have hU := (tendsto_pow_atTop_nhds_zero_of_lt_one hb hb').comp hL
  have hD := hU.neg
  rw [neg_zero] at hD
  have hAbs : ∀ᶠ n in atTop, |r n ^ L n| ≤ b^L n := by
    filter_upwards [hBulk] with n hn
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (crossoverScalarAR_coefficients hn.1 hδ hδ₁ hn.2).2.1 _
  have hP : Tendsto (fun n ↦ (r n)^(L n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hD hU
      (hAbs.mono fun _ hn ↦ (abs_le.mp hn).1) (hAbs.mono fun _ hn ↦ (abs_le.mp hn).2)
  have hDen := (hP.const_sub 1).inv₀ (by norm_num : (1:ℝ)-0≠0)
  simpa only [crossoverScalarARWeight,crossoverScalarInfiniteARWeight,sub_zero,inv_one,mul_one,r,r₀,κ₀,Function.comp_apply]
    using (hκ.mul hDen).mul (hr.pow j)

abbrev CrossoverScalarCubicLag := ℕ × ℕ × ℕ

def crossoverScalarCubicLagSet (m : ℕ) : Finset (CrossoverScalarCubicLag ⊕ CrossoverScalarCubicLag) :=
  let S := Finset.range m
  (S ×ˢ (S ×ˢ S)).disjSum (S ×ˢ (S ×ˢ S))

def crossoverScalarCubicLag : CrossoverScalarCubicLag ⊕ CrossoverScalarCubicLag → Fin 3 → ℕ :=
  Sum.elim (fun j ↦ ![j.1+1,j.2.1,j.2.2]) (fun j ↦ ![j.1,j.2.1+1,j.2.2+1])

def crossoverScalarCubicLagWeight (w : ℕ → ℝ) :
    CrossoverScalarCubicLag ⊕ CrossoverScalarCubicLag → ℝ :=
  Sum.elim (fun j ↦ w j.1*w j.2.1*w j.2.2/54) (fun j ↦ -(w j.1*w j.2.1*w j.2.2/54))

theorem crossoverScalarCubicLag_le {m : ℕ} {a : CrossoverScalarCubicLag ⊕ CrossoverScalarCubicLag}
    (ha : a ∈ crossoverScalarCubicLagSet m) (j : Fin 3) : crossoverScalarCubicLag a j ≤ m := by
  cases a with
  | inl a =>
    simp only [crossoverScalarCubicLagSet,Finset.inl_mem_disjSum,Finset.mem_product,Finset.mem_range] at ha
    fin_cases j <;> simp [crossoverScalarCubicLag] <;> omega
  | inr a =>
    simp only [crossoverScalarCubicLagSet,Finset.inr_mem_disjSum,Finset.mem_product,Finset.mem_range] at ha
    fin_cases j <;> simp [crossoverScalarCubicLag] <;> omega

theorem sum_abs_crossoverScalarCubicLagWeight (w : ℕ → ℝ) (m : ℕ) :
    (∑ a ∈ crossoverScalarCubicLagSet m, |crossoverScalarCubicLagWeight w a|) =
      (∑ j ∈ Finset.range m, |w j|)^3/27 := by
  simp only [crossoverScalarCubicLagSet,Finset.sum_disjSum,crossoverScalarCubicLagWeight,
    Sum.elim_inl,Sum.elim_inr,abs_neg,abs_div,abs_mul,abs_of_nonneg (show (0:ℝ)≤54 by norm_num),
    ← Finset.sum_div,Finset.sum_product]
  simp_rw [mul_assoc,← Finset.mul_sum,← Finset.sum_mul]
  ring

theorem crossoverFilteredScalarCubic_eq_normalizedWickSumOn {L : ℕ} (m : ℕ)
    (w : ℕ → ℝ) (q t : ℝ) (x : Fin L → ℝ) :
    let e := (finRotate L).symm
    let X := crossoverFilteredInnovation e (Finset.range m) w x
    (Real.sqrt L)⁻¹ * (∑ i, crossoverScalarActionCubic q (X (e i)+t) (X i+t)) =
      crossoverNormalizedWickSumOn (crossoverScalarCubicLagSet m) crossoverScalarCubicLag
        (crossoverScalarCubicLagWeight w) Finset.univ x := by
  intro e X
  rw [show (Real.sqrt L)⁻¹*(∑ i, crossoverScalarActionCubic q (X (e i)+t) (X i+t)) = _ by
    simpa only [Fintype.card_fin] using crossoverFilteredScalarCubic_eq_wick e (Finset.range m) w q t x]
  unfold crossoverFilteredWickSum crossoverNormalizedShiftedWickSum crossoverNormalizedWickSumOn
    crossoverScalarCubicLagSet
  simp only [Finset.sum_disjSum,crossoverScalarCubicLagWeight,crossoverScalarCubicLag,
    Sum.elim_inl,Sum.elim_inr,neg_mul,Finset.sum_neg_distrib,← sub_eq_add_neg,
    Finset.sum_sub_distrib,Fintype.card_fin]
  rw [Finset.sum_comm (s := Finset.univ),Finset.sum_comm (s := Finset.univ)]
  simp_rw [← Finset.mul_sum]
  rw [sub_div,mul_sub]
  apply congrArg₂ (· - ·)
  all_goals
    rw [Finset.sum_div,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp only [Matrix.cons_val_zero,
      show (![1,0,0] : Fin 3 → ℕ) 1 = 0 from rfl,
      show (![1,0,0] : Fin 3 → ℕ) 2 = 0 from rfl,
      show (![0,1,1] : Fin 3 → ℕ) 1 = 1 from rfl,
      show (![0,1,1] : Fin 3 → ℕ) 2 = 1 from rfl,
      Nat.add_comm,Nat.zero_add,Nat.add_zero]
    ring

set_option maxHeartbeats 3000000 in
theorem exists_crossoverScalarCubic_frozenLag_sq_error
    {δ q₀ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop, 0≤q n ∧ q n≤1-δ)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop)
    (t : ∀ n, (Fin (L n) → ℝ) → ℝ) :
    let e (n : ℕ) := (finRotate (L n)).symm
    let w (n : ℕ) := crossoverScalarARWeight (q n) (L n)
    let X (n : ℕ) (x : Fin (L n) → ℝ) :=
      let y := crossoverFilteredInnovation (e n) (Finset.range (L n)) (w n) x
      (Real.sqrt (L n))⁻¹ * (∑ i, crossoverScalarActionCubic (q n) (y (e n i)+t n x) (y i+t n x))
    let Z (m : ℕ) (n : ℕ) := crossoverNormalizedWickSumOn (L := L n)
      (crossoverScalarCubicLagSet m) crossoverScalarCubicLag
      (crossoverScalarCubicLagWeight (crossoverScalarInfiniteARWeight q₀)) Finset.univ
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ m, ∀ᶠ n in atTop, (∫ x, (X n x-Z m n x)^2 ∂crossoverGaussianBlockLaw (L n))≤ε m := by
  intro e w X Z
  let w₀ := crossoverScalarInfiniteARWeight q₀
  let P := 12/δ^2
  let b := 1-δ/2
  let C := (2/9:ℝ)*P^6
  let μ (n : ℕ) := crossoverGaussianBlockLaw (L n)
  let Y (m : ℕ) (n : ℕ) := crossoverNormalizedWickSumOn (L := L n)
    (crossoverScalarCubicLagSet m) crossoverScalarCubicLag (crossoverScalarCubicLagWeight (w n)) Finset.univ
  have hb : 0<b := by unfold b; linarith
  have hb' : b<1 := by unfold b; linarith
  have hw (j : ℕ) : Tendsto (fun n ↦ w n j) atTop (𝓝 (w₀ j)) :=
    tendsto_crossoverScalarARWeight hδ hδ₁ h₀ h₀' q hq hBulk L hL j
  have hX (n : ℕ) : X n = Y (L n) n := by
    funext x
    exact crossoverFilteredScalarCubic_eq_normalizedWickSumOn (L n) (w n) (q n) (t n x) x
  have hLPY (m n : ℕ) : MemLp (Y m n) 2 (μ n) := memLp_crossoverNormalizedWickSumOn _ _ _ _
  have hLPZ (m n : ℕ) : MemLp (Z m n) 2 (μ n) := memLp_crossoverNormalizedWickSumOn _ _ _ _
  have hLPX (n : ℕ) : MemLp (X n) 2 (μ n) := hX n ▸ hLPY (L n) n
  have hCWeight (a : CrossoverScalarCubicLag ⊕ CrossoverScalarCubicLag) :
      Tendsto (fun n ↦ crossoverScalarCubicLagWeight (w n) a)
        atTop (𝓝 (crossoverScalarCubicLagWeight w₀ a)) := by
    cases a with
    | inl a => exact (((hw a.1).mul (hw a.2.1)).mul (hw a.2.2)).div_const 54
    | inr a => exact ((((hw a.1).mul (hw a.2.1)).mul (hw a.2.2)).div_const 54).neg
  let E (m n : ℕ) := 18*(∑ a ∈ crossoverScalarCubicLagSet m,
    |crossoverScalarCubicLagWeight (w n) a-crossoverScalarCubicLagWeight w₀ a|)^2
  have hE (m : ℕ) : Tendsto (E m) atTop (𝓝 0) := by
    have h := ((tendsto_finsetSum (crossoverScalarCubicLagSet m) fun a _ ↦
      ((hCWeight a).sub_const (crossoverScalarCubicLagWeight w₀ a)).abs).pow 2).const_mul (18:ℝ)
    simpa only [sub_self,abs_zero,Finset.sum_const_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero] using h
  let ε (m : ℕ) := 2*C*b^(2*m)+2*b^m
  have hε : Tendsto ε atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one hb.le hb'
    have h' := ((h.pow 2).const_mul (2*C)).add (h.const_mul 2)
    simpa only [ε,← pow_mul,Nat.mul_comm _ 2,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_add] using h'
  have hApprox (m : ℕ) : ∀ᶠ n in atTop, (∫ x, (X n x-Z m n x)^2 ∂μ n)≤ε m := by
    filter_upwards [hBulk,hL.eventually_ge_atTop m,hL.eventually_gt_atTop 0,
      (hE m).eventually_lt_const (pow_pos hb m)] with n hB hLm hL₀ hEn
    have hXY : (∫ x, (X n x-Y m n x)^2 ∂μ n)≤C*b^(2*m) := by
      have h := integral_sq_crossoverScalarFilteredCubic_truncate_le hB.1 hδ hδ₁ hB.2 hL₀ hLm (e n)
        (t n) (fun _ ↦ 0)
      have hY (x : Fin (L n) → ℝ) :=
        crossoverFilteredScalarCubic_eq_normalizedWickSumOn m (w n) (q n) 0 x
      simpa only [X,Y,C,P,b,μ,crossoverGaussianBlockLaw,e,w,hY] using h
    have hYZ : (∫ x, (Y m n x-Z m n x)^2 ∂μ n)≤E m n := by
      have hEq (x : Fin (L n) → ℝ) : Y m n x-Z m n x =
          crossoverNormalizedWickSumOn (crossoverScalarCubicLagSet m) crossoverScalarCubicLag
            (fun a ↦ crossoverScalarCubicLagWeight (w n) a-crossoverScalarCubicLagWeight w₀ a) Finset.univ x := by
        simp only [Y,Z,w₀,crossoverNormalizedWickSumOn,sub_mul,Finset.sum_sub_distrib,mul_sub]
      simp_rw [hEq]
      have hn : (L n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL₀.ne'
      simpa only [E,μ,Finset.card_univ,Fintype.card_fin,div_self hn,mul_one] using
        integral_sq_crossoverNormalizedWickSumOn_le hL₀ (crossoverScalarCubicLagSet m) crossoverScalarCubicLag
          (fun a ↦ crossoverScalarCubicLagWeight (w n) a-crossoverScalarCubicLagWeight w₀ a) Finset.univ
    have hI (f g : (Fin (L n) → ℝ) → ℝ) (hf : MemLp f 2 (μ n)) (hg : MemLp g 2 (μ n)) :
        Integrable (fun x ↦ (f x-g x)^2) (μ n) := (hf.sub hg).integrable_sq
    have hI₁ := hI _ _ (hLPX n) (hLPY m n)
    have hI₂ := hI _ _ (hLPY m n) (hLPZ m n)
    calc
      _ ≤ ∫ x, 2*(X n x-Y m n x)^2+2*(Y m n x-Z m n x)^2 ∂μ n := by
        apply integral_mono (hI _ _ (hLPX n) (hLPZ m n)) ((hI₁.const_mul _).add (hI₂.const_mul _))
        intro x
        change (X n x-Z m n x)^2≤2*(X n x-Y m n x)^2+2*(Y m n x-Z m n x)^2
        nlinarith only [sq_nonneg (X n x-2*Y m n x+Z m n x)]
      _ ≤ ε m := by
        have hSum : (∫ x, 2*(X n x-Y m n x)^2+2*(Y m n x-Z m n x)^2 ∂μ n) =
            (∫ x, 2*(X n x-Y m n x)^2 ∂μ n)+(∫ x, 2*(Y m n x-Z m n x)^2 ∂μ n) :=
          integral_add (hI₁.const_mul _) (hI₂.const_mul _)
        rw [hSum,integral_const_mul,integral_const_mul]
        unfold ε
        linarith only [hXY,hYZ,hEn]
  exact ⟨ε,hε,hApprox⟩

set_option maxHeartbeats 3000000 in
theorem exists_tendstoInDistribution_crossoverScalarCubic
    {δ q₀ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop, 0≤q n ∧ q n≤1-δ)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop)
    (t : ∀ n, (Fin (L n) → ℝ) → ℝ) :
    let e (n : ℕ) := (finRotate (L n)).symm
    let w (n : ℕ) := crossoverScalarARWeight (q n) (L n)
    let X (n : ℕ) (x : Fin (L n) → ℝ) :=
      let y := crossoverFilteredInnovation (e n) (Finset.range (L n)) (w n) x
      (Real.sqrt (L n))⁻¹ * (∑ i, crossoverScalarActionCubic (q n) (y (e n i)+t n x) (y i+t n x))
    ∃ σ : ℝ≥0, TendstoInDistribution X atTop (id : ℝ → ℝ)
      (fun n ↦ crossoverGaussianBlockLaw (L n)) (gaussianReal 0 σ) := by
  intro e w X
  let w₀ := crossoverScalarInfiniteARWeight q₀
  let P := 12/δ^2
  let μ (n : ℕ) := crossoverGaussianBlockLaw (L n)
  let Y (m : ℕ) (n : ℕ) := crossoverNormalizedWickSumOn (L := L n)
    (crossoverScalarCubicLagSet m) crossoverScalarCubicLag (crossoverScalarCubicLagWeight (w n)) Finset.univ
  let Z (m : ℕ) (n : ℕ) := crossoverNormalizedWickSumOn (L := L n)
    (crossoverScalarCubicLagSet m) crossoverScalarCubicLag (crossoverScalarCubicLagWeight w₀) Finset.univ
  have hw (j : ℕ) : Tendsto (fun n ↦ w n j) atTop (𝓝 (w₀ j)) :=
    tendsto_crossoverScalarARWeight hδ hδ₁ h₀ h₀' q hq hBulk L hL j
  have hX (n : ℕ) : X n = Y (L n) n := by
    funext x
    exact crossoverFilteredScalarCubic_eq_normalizedWickSumOn (L n) (w n) (q n) (t n x) x
  have hLPY (m n : ℕ) : MemLp (Y m n) 2 (μ n) := memLp_crossoverNormalizedWickSumOn _ _ _ _
  have hLPZ (m n : ℕ) : MemLp (Z m n) 2 (μ n) := memLp_crossoverNormalizedWickSumOn _ _ _ _
  have hLPX (n : ℕ) : MemLp (X n) 2 (μ n) := hX n ▸ hLPY (L n) n
  have hW₀ (m : ℕ) : (∑ j ∈ Finset.range m, |w₀ j|)≤P := by
    apply le_of_tendsto (tendsto_finsetSum _ fun j _ ↦ (hw j).abs)
    filter_upwards [hBulk,hL.eventually_ge_atTop m,hL.eventually_gt_atTop 0] with n hB hLm hLn
    have hSum := sum_abs_crossoverScalarARWeight_tail_le hB.1 hδ hδ₁ hB.2 hLn (Nat.zero_le _)
    simp only [Nat.Ico_zero_eq_range,pow_zero,mul_one] at hSum
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hLm)
      (fun j _ _ ↦ abs_nonneg _)).trans hSum
  have hZ (m : ℕ) : ∃ σ : ℝ≥0, (σ:ℝ)≤18*(P^3/27)^2 ∧
      TendstoInDistribution (Z m) atTop (id : ℝ → ℝ) μ (gaussianReal 0 σ) := by
    obtain ⟨σ,hσ,hT⟩ := exists_tendstoInDistribution_crossoverFiniteRangeWickSum m
      (crossoverScalarCubicLagSet m) crossoverScalarCubicLag (crossoverScalarCubicLagWeight w₀)
      (fun a ha j ↦ crossoverScalarCubicLag_le ha j)
    refine ⟨σ,hσ.trans ?_,⟨fun n ↦ hT.forall_aemeasurable (L n),measurable_id.aemeasurable,hT.tendsto.comp hL⟩⟩
    rw [sum_abs_crossoverScalarCubicLagWeight]
    gcongr
    exact hW₀ m
  choose v hv hCLT using hZ
  obtain ⟨ε,hε,hApprox⟩ := exists_crossoverScalarCubic_frozenLag_sq_error
    hδ hδ₁ h₀ h₀' q hq hBulk L hL t
  obtain ⟨σ,_,hσ⟩ := exists_tendstoInDistribution_gaussian_of_L2_approximations μ X Z hLPX hLPZ v
    (18*(P^3/27)^2).toNNReal (fun m ↦ by simpa only [Real.toNNReal_coe] using Real.toNNReal_mono (hv m))
    hCLT ε hε hApprox
  exact ⟨σ,hσ⟩

end NHBandPoisson
