module

public import NHBandPoisson.CrossoverRankOneScalarCorrectionMoments

/-! Absolute moments of the regular rank-one integrand, with
constants uniform in the width and winding. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace NHBandPoisson

variable {l : ℕ}
local notation "V" => (Fin (l+1) → ℝ) × (Fin (l+1) → ℝ)

def crossoverRankOneCutRegularLikelihood (ρ : ℝ) (k : ℕ) (a : ℂ) (m : ℤ) (x : V) : ℂ :=
  crossoverRankOneCutScalarLikelihood ρ k a m x*crossoverRankOneCutDeterminantNormal ρ k a m x

theorem measurable_crossoverRankOneCutRegularLikelihood (hL : 3≤l+1)
    (ρ : ℝ) (k : ℕ) (a : ℂ) (m : ℤ) :
    Measurable (crossoverRankOneCutRegularLikelihood (l:=l) ρ k a m) :=
  (measurable_crossoverRankOneCutScalarLikelihood _ _ _ _).mul
    (measurable_crossoverRankOneCutDeterminantNormal hL _ _ _ _)

theorem crossoverRankOneRegularChartReference_mono {k : ℕ} {a : ℂ} {m : ℤ} {ρ r : ℝ} (hρ : ρ≤r) :
    crossoverRankOneRegularChartReference (l:=l) ρ k a m ⊆
      crossoverRankOneRegularChartReference r k a m :=
  fun _ hx i ↦ (hx i).trans hρ

theorem norm_crossoverRankOneCutDeterminantNormal_mono {k : ℕ} {a : ℂ} {m : ℤ} {ρ r : ℝ}
    (hρ : ρ≤r) (x : V) :
    ‖crossoverRankOneCutDeterminantNormal ρ k a m x‖≤‖crossoverRankOneCutDeterminantNormal r k a m x‖ := by
  unfold crossoverRankOneCutDeterminantNormal
  by_cases hx : x∈crossoverRankOneRegularChartReference ρ k a m
  · rw [indicator_of_mem hx,indicator_of_mem (crossoverRankOneRegularChartReference_mono hρ hx)]
  · rw [indicator_of_notMem hx,norm_zero]
    exact norm_nonneg _

theorem norm_pow_crossoverRankOneCutScalarLikelihood {p : ℕ} (hp : 0<p)
    (ρ : ℝ) (k : ℕ) (a : ℂ) (m : ℤ) (x : V) :
    ‖crossoverRankOneCutScalarLikelihood ρ k a m x‖^p =
      (crossoverRankOneRegularChartReference ρ k a m).indicator
        (fun x ↦ ‖Complex.exp (crossoverRankOneScalarLogReference k a m x)‖^p) x := by
  unfold crossoverRankOneCutScalarLikelihood
  by_cases hx : x∈crossoverRankOneRegularChartReference ρ k a m
  · rw [indicator_of_mem hx,indicator_of_mem hx]
  · rw [indicator_of_notMem hx,indicator_of_notMem hx,norm_zero,zero_pow hp.ne']

set_option maxHeartbeats 1500000 in
theorem exists_integral_norm_pow_crossoverRankOneCutRegularLikelihood_le
    {δ A : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hA : 0<A) {p : ℕ} (hp : 0<p) :
    ∃ r C K : ℝ, 0<r ∧ 0<C ∧ 0<K ∧ ∃ N : ℕ, ∀ k≥N,
      ∀ l : ℕ, 3≤l+1 → ((l+1:ℕ):ℝ)/((k+1:ℕ):ℝ)≤A →
      ∀ a : ℂ, δ≤1-‖a‖^2 → ∀ m : ℤ, ∀ {ρ : ℝ}, 0<ρ → ρ≤r →
      let W := ((k+1:ℕ):ℝ)
      let L := ((l+1:ℕ):ℝ)
      let d := crossoverRankOneWindingMean (l+1) m
      let ν := crossoverGaussianBlockLaw (l+1)
      let F (x : (Fin (l+1) → ℝ) × (Fin (l+1) → ℝ)) :=
        ‖crossoverRankOneCutRegularLikelihood ρ k a m x‖^p
      Integrable F (ν.prod ν) ∧
        (∫ x, F x ∂ν.prod ν)≤K*Real.exp (C*(L/W+W*L*d^4+L*d^2)) := by
  obtain ⟨rD,CD,KD,hrD,hCD,hKD,ND,hD⟩ :=
    exists_integral_norm_pow_crossoverRankOneCutDeterminantNormal_le hδ hδ₁ hA (2*p)
  obtain ⟨rS,CS,hrS,hCS,NS,hS⟩ :=
    exists_integral_cut_crossoverRankOneScalarLikelihood_pow_le hδ hδ₁ (2*p)
  let r := min rD rS
  let C := max CD CS
  let K := max KD 1
  refine ⟨r,C,K,lt_min hrD hrS,hCD.trans_le (le_max_left _ _),
    hKD.trans_le (le_max_left _ _),max ND NS,?_⟩
  intro k hk l hL hR a hBulk m ρ hρ hρ' W L d ν F
  let Ω := (Fin (l+1) → ℝ) × (Fin (l+1) → ℝ)
  let S (x : Ω) := ‖crossoverRankOneCutScalarLikelihood ρ k a m x‖^(2*p)
  let D (x : Ω) := ‖crossoverRankOneCutDeterminantNormal rD k a m x‖^(2*p)
  let M := K*Real.exp (C*(L/W+W*L*d^4+L*d^2))
  have hW : 0<W := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hL₀ : 0≤L := Nat.cast_nonneg _
  have hK₁ : 1≤K := le_max_right _ _
  have hp' : 0<2*p := Nat.mul_pos (by decide) hp
  obtain ⟨hDi,hDb⟩ := hD k ((le_max_left _ _).trans hk) l hL hR a hBulk m
  obtain ⟨hSi,hSb⟩ := hS k ((le_max_right _ _).trans hk) l hL a hBulk m hρ
    (hρ'.trans (min_le_right _ _))
  have hSId : S = (crossoverRankOneRegularChartReference ρ k a m).indicator
      (fun x ↦ ‖Complex.exp (crossoverRankOneScalarLogReference k a m x)‖^(2*p)) :=
    funext (norm_pow_crossoverRankOneCutScalarLikelihood hp' _ _ _ _)
  have hSi' : Integrable S (ν.prod ν) := hSId ▸ hSi
  have hSb' : (∫ x, S x ∂ν.prod ν)≤M := by
    rw [hSId]
    refine hSb.trans ?_
    calc
      _ ≤ Real.exp (C*(L/W+W*L*d^4+L*d^2)) := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      _ ≤ _ := le_mul_of_one_le_left (Real.exp_nonneg _) hK₁
  have hDb' : (∫ x, D x ∂ν.prod ν)≤M := by
    refine hDb.trans ?_
    apply mul_le_mul (le_max_left _ _) _ (Real.exp_nonneg _) (zero_le_one.trans hK₁)
    apply Real.exp_le_exp.mpr
    calc
      _ = CD*(L*d^2) := by ring
      _ ≤ C*(L*d^2) := mul_le_mul_of_nonneg_right (show CD≤C from le_max_left _ _) (by positivity)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (hCD.le.trans (le_max_left _ _))
        exact le_add_of_nonneg_left (by positivity)
  let H (x : Ω) := (S x+D x)/2
  have hHI : Integrable H (ν.prod ν) := (hSi'.add hDi).div_const _
  have hPt (x : Ω) : F x≤H x := by
    let s := ‖crossoverRankOneCutScalarLikelihood ρ k a m x‖^p
    let t := ‖crossoverRankOneCutDeterminantNormal rD k a m x‖^p
    have h : ‖crossoverRankOneCutDeterminantNormal ρ k a m x‖^p≤t :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_crossoverRankOneCutDeterminantNormal_mono
        (hρ'.trans (min_le_left _ _)) x) p
    change ‖crossoverRankOneCutRegularLikelihood ρ k a m x‖^p≤H x
    rw [crossoverRankOneCutRegularLikelihood,norm_mul,mul_pow]
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    change s*t≤(S x+D x)/2
    rw [show S x=s^2 by unfold S s; rw [← pow_mul,mul_comm],
      show D x=t^2 by unfold D t; rw [← pow_mul,mul_comm]]
    nlinarith only [sq_nonneg (s-t)]
  have hFi : Integrable F (ν.prod ν) := hHI.mono'
    ((measurable_crossoverRankOneCutRegularLikelihood hL _ _ _ _).norm.pow_const p).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact hPt x)
  refine ⟨hFi,(integral_mono hFi hHI hPt).trans ?_⟩
  change (∫ x, (S x+D x)/2 ∂ν.prod ν)≤M
  rw [integral_div,integral_add hSi' hDi]
  linarith only [hSb',hDb']

end NHBandPoisson
