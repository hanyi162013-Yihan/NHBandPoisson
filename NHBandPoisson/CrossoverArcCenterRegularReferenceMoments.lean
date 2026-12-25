module

public import NHBandPoisson.CrossoverArcCenterRegularReferenceChart

/-! At the microscopic source scale, the regular Gibbs-reference determinant
has bounded power moments simultaneously for all windings. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace NHBandPoisson

local notation "Ω[" l "]" => (RingIncrements (l+1)×(Fin (l+1)→ℝ))

def crossoverArcCenterRegularReferenceValue {l : ℕ} (ρ : ℝ) (k : ℕ) (W : ℝ)
    (w : ℂ) (d : ℝ) (m : ℤ) (a : Fin (l+1)→ℂ) : Ω[l]→ℂ :=
  (crossoverArcCenterRegularReferenceChart W m ρ).indicator
    (crossoverArcCenterCompanionReferenceValue k W w d m a)

theorem measurable_crossoverArcCenterRegularReferenceValue {l : ℕ} (hl : 3≤l+1)
    (ρ : ℝ) (k : ℕ) (W : ℝ) (w : ℂ) (d : ℝ) (m : ℤ) (a : Fin (l+1)→ℂ) :
    Measurable (crossoverArcCenterRegularReferenceValue ρ k W w d m a) :=
  (measurable_crossoverArcCenterCompanionReferenceValue hl k W w d m a).indicator
    (measurableSet_crossoverArcCenterRegularReferenceChart W m ρ)

theorem exists_eventually_integral_pow_crossoverArcCenterRegularReferenceValue_both_laws_le
    (l k : ℕ→ℕ) (hl : ∀ j,3≤l j+1) (hk : Tendsto k atTop atTop)
    {τ : ℝ} (hRatio : Tendsto (fun j ↦ (l j+1:ℝ)/(k j+1)) atTop (𝓝 τ))
    (w : ℂ) (d : ℝ) (a : ∀ j,Fin (l j+1)→ℂ) {B : ℝ} (hB : 0≤B) (ha : ∀ j i,‖a j i‖≤B)
    {n : ℕ} (hn : 0<n) :
    ∃ r M : ℝ, 0<r ∧ 0<M ∧ ∀ ρ≤r, ∀ᶠ j in atTop, ∀ m : ℤ,
      let W := (k j+1:ℝ)
      let μ := (crossoverArcCenterReferenceLaw (l j) (show 0<W by positivity) : Measure Ω[l j])
      let F := crossoverArcCenterRegularReferenceValue ρ (k j) W w d m (a j)
      (Integrable (fun z ↦ ‖F z‖^n) μ ∧ (∫ z,‖F z‖^n ∂μ)≤M) ∧
      (Integrable (fun z ↦ ‖F z‖^(n*2)) (crossoverArcCenterTangentLaw (l j) W) ∧
        (∫ z,‖F z‖^(n*2) ∂crossoverArcCenterTangentLaw (l j) W)≤M) := by
  let L (j : ℕ) : ℝ := l j+1
  let W (j : ℕ) : ℝ := k j+1
  let ε (j : ℕ) := (Real.sqrt (L j*W j))⁻¹
  let T := τ+1
  let K := Real.sqrt T*(‖w‖+4*B)
  have hW (j : ℕ) : 0<W j := by unfold W; positivity
  have hL (j : ℕ) : 0<L j := by unfold L; positivity
  have hε (j : ℕ) : 0≤ε j := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hWidth : Tendsto W atTop atTop := tendsto_atTop_mono (fun j ↦ le_add_of_nonneg_right (by norm_num : 0≤(1:ℝ)))
    (tendsto_natCast_atTop_atTop.comp hk)
  have hprod : Tendsto (fun j ↦ L j*W j) atTop atTop := tendsto_atTop_mono
    (fun j ↦ le_mul_of_one_le_left (hW j).le (by unfold L; linarith [Nat.cast_nonneg (α:=ℝ) (l j)])) hWidth
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hprod)
  have hqLim : Tendsto (fun j ↦ (ε j*(B+‖w‖))^2) atTop (𝓝 0) := by simpa using (hεlim.mul_const (B+‖w‖)).pow 2
  obtain ⟨r,q,M,W₀,hr,hq,hM,N,H⟩ := exists_integral_pow_crossoverArcCenterGibbs_and_tangent_companion_le T K hn
  refine ⟨r,M,hr,hM,?_⟩
  intro ρ hρ
  filter_upwards [hk.eventually_ge_atTop N,hWidth.eventually_ge_atTop W₀,
    hRatio.eventually_le_const (lt_add_one τ),hqLim.eventually_le_const hq] with j hj hWide htime hSmall
  intro m
  let g (i : Fin (l j+1)) := crossoverArcIntervalMark d (quadraticRingSiteTime i)
  let y (z : Ω[l j]) (i : Fin (l j+1)) := crossoverRankOneScalarReference 0 (W j) z.2 i+crossoverRankOneWindingMean (l j+1) m
  let S := crossoverArcCenterRegularReferenceChart (l:=l j) (W j) m ρ
  have hy : Measurable y := measurable_pi_iff.mpr fun i ↦
    (((measurable_pi_apply i).comp (continuous_crossoverRankOneScalarReference 0 (W j)).measurable).comp measurable_snd).add_const _
  have hg (i) : ‖g i‖≤1 := norm_crossoverArcIntervalMark_le_one _ _
  have hnorm (v : ℂ) : ‖(ε j:ℂ)*v‖=ε j*‖v‖ := by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hε j)]
  have hbase (i) : ‖(ε j:ℂ)*a j i‖≤ε j*B := (hnorm _).le.trans (mul_le_mul_of_nonneg_left (ha j i) (hε j))
  have hK : L j*(‖(ε j:ℂ)*w‖+4*(ε j*B))≤K := by
    have hs : (L j*ε j)^2=L j/W j := by
      unfold ε
      rw [mul_pow,inv_pow,Real.sq_sqrt (mul_nonneg (hL j).le (hW j).le)]
      field_simp [(hL j).ne',(hW j).ne']
    have h := Real.le_sqrt_of_sq_le (hs.le.trans htime)
    rw [hnorm]
    calc
      _ = (L j*ε j)*(‖w‖+4*B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
  have hsrc (i) : ‖(ε j:ℂ)*a j i+((ε j:ℂ)*w)*g i‖^2≤q := by
    rw [mul_assoc,← mul_add,hnorm]
    refine (pow_le_pow_left₀ (mul_nonneg (hε j) (norm_nonneg _)) (mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add (ha j i) ?_)) (hε j)) 2).trans hSmall
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hg i)
  exact H (k j) hj (l j) (hl j) (hW j) hWide htime (mul_nonneg (hε j) hB)
    (fun i ↦ (ε j:ℂ)*a j i) g ((ε j:ℂ)*w) hK hbase hg hsrc y hy S
    (measurableSet_crossoverArcCenterRegularReferenceChart _ _ _)
    (fun z hz i ↦ ⟨((le_add_of_nonneg_right (abs_nonneg _)).trans (hz i)).trans hρ,
      ((le_add_of_nonneg_left (abs_nonneg _)).trans (hz i)).trans hρ⟩)

theorem exists_eventually_integral_pow_crossoverArcCenterRegularReferenceValue_le
    (l k : ℕ→ℕ) (hl : ∀ j,3≤l j+1) (hk : Tendsto k atTop atTop)
    {τ : ℝ} (hRatio : Tendsto (fun j ↦ (l j+1:ℝ)/(k j+1)) atTop (𝓝 τ))
    (w : ℂ) (d : ℝ) (a : ∀ j,Fin (l j+1)→ℂ) {B : ℝ} (hB : 0≤B) (ha : ∀ j i,‖a j i‖≤B)
    {n : ℕ} (hn : 0<n) :
    ∃ r M : ℝ, 0<r ∧ 0<M ∧ ∀ ρ≤r, ∀ᶠ j in atTop, ∀ m : ℤ,
      let W := (k j+1:ℝ)
      let μ := (crossoverArcCenterReferenceLaw (l j) (show 0<W by positivity) : Measure Ω[l j])
      let F := crossoverArcCenterRegularReferenceValue ρ (k j) W w d m (a j)
      Integrable (fun z ↦ ‖F z‖^n) μ ∧ (∫ z,‖F z‖^n ∂μ)≤M := by
  obtain ⟨r,M,hr,hM,H⟩ := exists_eventually_integral_pow_crossoverArcCenterRegularReferenceValue_both_laws_le l k hl hk hRatio w d a hB ha hn
  refine ⟨r,M,hr,hM,?_⟩
  intro ρ hρ
  exact (H ρ hρ).mono fun j hj m ↦ (hj m).1

end NHBandPoisson
