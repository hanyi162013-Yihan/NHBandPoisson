module

public import NHBandPoisson.CrossoverArcMarkedZeroReadout

/-! A change of a vanishing fraction of the sampled values does not
affect the zero-field marked mesh limit. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace NHBandPoisson

local notation "PC" => C(unitInterval,ℂ)

def crossoverArcMarkedMeshDiscrepancy (N : ℕ) (g h : ℝ→ℂ) : ℝ :=
  (∑ j∈Finset.range (N+1),
    |‖g (crossoverArcMeshTime N j)‖^2-‖h (crossoverArcMeshTime N j)‖^2|)/(N+1:ℝ)

theorem norm_crossoverArcZeroMarkedMeshReadout_sub_le (N : ℕ) (g h : ℝ→ℂ) (p : PC×PC) :
    ‖crossoverArcZeroMarkedMeshReadout N g p-crossoverArcZeroMarkedMeshReadout N h p‖ ≤
      crossoverArcMarkedMeshDiscrepancy N g h*‖p.1‖*‖p.2‖ := by
  let δ : ℂ := (1/(N+1:ℝ):ℝ)
  let t := crossoverArcMeshTime N
  let u (j : ℕ) := projIcc 0 1 zero_le_one (t j)
  let A (g : ℝ→ℂ) := δ*∑ j∈Finset.range (N+1),(‖g (t j)‖^2:ℝ)*p.1 (u j)
  let B := δ*∑ j∈Finset.range (N+1),p.2 (u j)
  have hδ : ‖δ‖=1/(N+1:ℝ) := by
    unfold δ
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have hB : ‖B‖≤‖p.2‖ := by
    unfold B
    rw [norm_mul,hδ]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ ↦ p.2.norm_coe_le_norm (u j))) (by positivity)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ]
    field_simp
  have hA : ‖A g-A h‖≤crossoverArcMarkedMeshDiscrepancy N g h*‖p.1‖ := by
    unfold A
    rw [← mul_sub,← Finset.sum_sub_distrib,norm_mul,hδ]
    have hTerm (j : ℕ) : ‖(‖g (t j)‖^2:ℝ)*p.1 (u j)-(‖h (t j)‖^2:ℝ)*p.1 (u j)‖ ≤
        |‖g (t j)‖^2-‖h (t j)‖^2| * ‖p.1‖ := by
      rw [← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (p.1.norm_coe_le_norm _) (abs_nonneg _)
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ ↦ hTerm j)) (by positivity)).trans_eq ?_
    rw [← Finset.sum_mul]
    unfold crossoverArcMarkedMeshDiscrepancy
    change (1/(N+1:ℝ))*(_*‖p.1‖)=_/(N+1:ℝ)*‖p.1‖
    ring
  change ‖A g*B-A h*B‖≤_
  rw [← sub_mul,norm_mul]
  exact mul_le_mul hA hB (norm_nonneg _)
    ((norm_nonneg _).trans hA)

theorem tendsto_crossoverArcZeroMarkedMeshReadout_of_discrepancy
    (g : ℝ→ℂ) (hg : Measurable g) (hg₁ : ∀ t,‖g t‖≤1)
    (hgc : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt g t)
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (G : ℕ→ℝ→ℂ)
    (hG : Tendsto (fun n ↦ crossoverArcMarkedMeshDiscrepancy (N n) (G n) g) atTop (𝓝 0))
    {p : ℕ→PC×PC} {p₀ : PC×PC} (hp : Tendsto p atTop (𝓝 p₀)) :
    Tendsto (fun n ↦ crossoverArcZeroMarkedMeshReadout (N n) (G n) (p n)) atTop
      (𝓝 (crossoverArcZeroMarkedPathReadout g p₀)) := by
  have h₁ := ((continuous_fst.tendsto p₀).comp hp).norm
  have h₂ := ((continuous_snd.tendsto p₀).comp hp).norm
  have hD : Tendsto (fun n ↦ crossoverArcZeroMarkedMeshReadout (N n) (G n) (p n)-
      crossoverArcZeroMarkedMeshReadout (N n) g (p n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (Eventually.of_forall fun n ↦
      norm_crossoverArcZeroMarkedMeshReadout_sub_le (N n) (G n) g (p n))
    simpa only [zero_mul,Function.comp_apply] using (hG.mul h₁).mul h₂
  simpa only [sub_add_cancel,zero_add] using
    hD.add (tendsto_crossoverArcZeroMarkedMeshReadout g hg hg₁ hgc N hN hp)

@[simp] theorem crossoverArcMarkedMeshDiscrepancy_self (N : ℕ) (g : ℝ→ℂ) :
    crossoverArcMarkedMeshDiscrepancy N g g=0 := by
  simp [crossoverArcMarkedMeshDiscrepancy]

theorem crossoverArcMarkedMeshDiscrepancy_le_of_card
    (N : ℕ) (g h : ℝ→ℂ) (hg : ∀ t,‖g t‖≤1) (hh : ∀ t,‖h t‖≤1) (K : ℕ)
    (hCard : ((Finset.range (N+1)).filter fun j ↦
      g (crossoverArcMeshTime N j)≠h (crossoverArcMeshTime N j)).card≤K) :
    crossoverArcMarkedMeshDiscrepancy N g h≤(K:ℝ)/(N+1:ℝ) := by
  classical
  let S := Finset.range (N+1)
  let t := crossoverArcMeshTime N
  let d (j : ℕ) := |‖g (t j)‖^2-‖h (t j)‖^2|
  have hd (j : ℕ) : d j≤1 := by
    have h₁ := pow_le_one₀ (norm_nonneg _) (hg (t j)) (n:=2)
    have h₂ := pow_le_one₀ (norm_nonneg _) (hh (t j)) (n:=2)
    unfold d
    rw [abs_le]
    exact ⟨by linarith only [h₂,sq_nonneg ‖g (t j)‖],by linarith only [h₁,sq_nonneg ‖h (t j)‖]⟩
  unfold crossoverArcMarkedMeshDiscrepancy
  apply div_le_div_of_nonneg_right _ (by positivity)
  change (∑ j∈S,d j)≤(K:ℝ)
  rw [← Finset.sum_filter_add_sum_filter_not (p:=fun j ↦ g (t j)≠h (t j)) S]
  have hZero : (∑ j∈S.filter (fun j ↦ ¬ g (t j)≠h (t j)),d j)=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have he := not_ne_iff.mp (Finset.mem_filter.mp hj).2
    simp [d,he]
  rw [hZero,add_zero]
  refine (Finset.sum_le_sum fun j _ ↦ hd j).trans ?_
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hCard

end NHBandPoisson
