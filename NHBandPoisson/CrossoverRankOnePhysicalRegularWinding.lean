module

public import NHBandPoisson.CrossoverRankOnePhysicalFreeIntegral
public import NHBandPoisson.CrossoverRankOnePhysicalGaussianNormalization
public import NHBandPoisson.CrossoverRankOneRegularPalmLimit

/-! The normalized physical regular-chart winding integral
has the exact Gaussian representation and the Palm limit. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set Filter
open scoped BigOperators ENNReal Topology NNReal

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "Ω" => (J → ℝ) × (J → ℝ)
local notation "P" => C(unitInterval,ℝ)

def crossoverRankOnePhysicalNormalization (l k : ℕ) (a : ℂ) : ℝ :=
  let q := ‖a‖^2
  let W := (k+1:ℝ)
  ginibreTangentFourierDeterminant l q*(crossoverRadialGammaConstant k W q)^(l+1)*
    (ginibreScalarTangentPartition l q W).toReal^2

theorem crossoverRankOnePhysicalNormalization_eq {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (l k : ℕ) (a : ℂ) (ha : δ≤1-‖a‖^2) :
    crossoverRankOnePhysicalNormalization l k a =
      (crossoverRadialGammaConstant k (k+1:ℝ) (‖a‖^2))^(l+1)*
        ((l+1:ℝ)*(2*Real.pi/(k+1:ℝ))^l) := by
  have hN := ginibreScalarTangentPartition_sq_mul_fourierDeterminant l
    (sq_nonneg ‖a‖) hδ hδ₁ (show ‖a‖^2≤1-δ by linarith only [ha]) (show 0<(k+1:ℝ) by positivity)
  unfold crossoverRankOnePhysicalNormalization
  rw [mul_assoc,mul_comm _ ((ginibreScalarTangentPartition l (‖a‖^2) (k+1:ℝ)).toReal^2),← mul_assoc,
    mul_comm (ginibreTangentFourierDeterminant l (‖a‖^2)),hN,mul_comm]

theorem crossoverRankOnePhysicalNormalization_pos {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (l k : ℕ) (a : ℂ) (ha : δ≤1-‖a‖^2) :
    0<crossoverRankOnePhysicalNormalization l k a := by
  rw [crossoverRankOnePhysicalNormalization_eq hδ hδ₁ l k a ha]
  unfold crossoverRadialGammaConstant
  positivity

theorem crossoverRankOneExactRadialWindingIntegral_eq_sum {ρ : ℝ} (hρ : ρ≤Real.pi)
    (k : ℕ) (a : ℂ) (φ : P × P → ℂ) :
    let ν := (crossoverRankOneInnovationLaw l).prod (crossoverRankOneInnovationLaw l)
    crossoverRankOneExactRadialWindingIntegral (l:=l) ρ k a φ =
      ∑ m ∈ crossoverRankOneAdmissibleWindings (l+1),
        (crossoverRankOneReferenceWindingWeight (‖a‖^2) ((k+1:ℕ):ℝ) (l+1) m:ℂ)*
          (∫ x, crossoverRankOneCutRegularTest (l:=l) ρ k a m φ x*
            crossoverRankOneReferenceRadialRatio k a m x ∂ν.toMeasure) := by
  intro ν
  unfold crossoverRankOneExactRadialWindingIntegral
  apply tsum_eq_sum
  intro m hm
  have h (x : Ω) : x∉crossoverRankOneRegularChartReference ρ k a m := by
    intro hx
    let w := crossoverPinnedScalarFilter (l+1) (crossoverScalarARWeight (‖a‖^2) (l+1))
    let W := ((k+1:ℕ):ℝ)
    let y i := crossoverRankOneReferenceIncrement w W false x i+crossoverRankOneWindingMean (l+1) m
    apply hm (mem_crossoverRankOneAdmissibleWindings y m (sum_crossoverRankOneReferenceIncrement_winding _ _ _ _) ?_)
    intro i
    exact ((le_add_of_nonneg_left (abs_nonneg
      (crossoverRankOneScalarReference (‖a‖^2) W x.1 i))).trans (hx i)).trans hρ
  have hU (x : Ω) : crossoverRankOneCutRegularTest (l:=l) ρ k a m φ x=0 := by
    unfold crossoverRankOneCutRegularTest crossoverRankOneCutRegularLikelihood crossoverRankOneCutScalarLikelihood
    rw [indicator_of_notMem (h x),zero_mul,zero_mul]
  simp only [hU,zero_mul,integral_zero,mul_zero]

def crossoverRankOnePhysicalRegularWindingIntegral (l : ℕ) (ρ : ℝ) (k : ℕ) (a : ℂ) (g : P → ℂ) : ℂ :=
  (∑ m ∈ crossoverRankOneAdmissibleWindings (l+1),
    ∫ x : (Fin l → ℝ) × (Fin l → ℝ), crossoverRankOnePhysicalFreeRegularTest ρ k a m g x
      ∂(volume : Measure (Fin l → ℝ)).prod volume)/(crossoverRankOnePhysicalNormalization l k a:ℂ)

theorem exists_crossoverRankOnePhysicalRegularWindingIntegral_eq
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ r : ℝ, 0<r ∧ ∃ N : ℕ, ∀ k≥N, ∀ l : ℕ, 3≤l+1 →
      ∀ a : ℂ, δ≤1-‖a‖^2 → ∀ ρ≤r, ∀ (g : P → ℂ), Measurable g →
      crossoverRankOnePhysicalRegularWindingIntegral l ρ k a g =
        crossoverRankOneExactRadialWindingIntegral (l:=l) ρ k a
          (fun p ↦ g (unitIntervalNormalizedExponentialPath 1 p.1)) := by
  obtain ⟨r,hr,N,H⟩ := exists_crossoverRankOnePhysicalRegularAdmissibility hδ hδ₁
  refine ⟨min r Real.pi,lt_min hr Real.pi_pos,N,?_⟩
  intro k hk l hL a ha ρ hρ g hg
  rw [crossoverRankOneExactRadialWindingIntegral_eq_sum (hρ.trans (min_le_right _ _))]
  have hM (m : ℤ) := integral_crossoverRankOnePhysicalFreeRegularTest hδ hδ₁ hL ρ k a ha m g hg
    (fun x hx ↦ (H k hk l hL a ha _ _ (fun i ↦ (hx i).trans (hρ.trans (min_le_left _ _)))).2)
  simp only at hM
  simp only [crossoverRankOneRadialCommonFactor_eq_gamma,Nat.cast_add,Nat.cast_one] at hM
  unfold crossoverRankOnePhysicalRegularWindingIntegral
  have hC : (crossoverRankOnePhysicalNormalization l k a:ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (crossoverRankOnePhysicalNormalization_pos hδ hδ₁ l k a ha).ne'
  apply (div_eq_iff hC).mpr
  rw [mul_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  simpa only [crossoverRankOnePhysicalNormalization,Complex.ofReal_mul,Complex.ofReal_pow,
    Nat.cast_add,Nat.cast_one] using (hM m).symm

set_option maxHeartbeats 1300000 in
theorem exists_tendsto_crossoverRankOnePhysicalRegularPalmProfile
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ → ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ n, δ≤1-‖a n‖^2)
    (l k : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n, 3≤l n+1)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((k n+1:ℕ):ℝ)) atTop (𝓝 τ)) :
    let T := (3*τ/(2*(1-‖a₀‖^2))).toNNReal
    ∃ r d : ℝ, 0<r ∧ 0<d ∧ ∀ {ρ : ℝ}, 0<ρ → ρ≤r →
      let F (n : ℕ) (g : P → ℂ) := crossoverRankOnePhysicalRegularWindingIntegral (l n) ρ (k n) (a n) g
      Tendsto (fun n ↦ F n (fun _ ↦ 1)) atTop (𝓝 (d:ℂ)) ∧
      ∀ (g : P → ℂ), Continuous g → ∀ {M : ℝ}, 0≤M → (∀ p, ‖g p‖≤M) →
        Tendsto (fun n ↦ F n g/F n (fun _ ↦ 1)) atTop
          (𝓝 (∫ p, g p ∂crossoverRankOnePalmProfileLaw T)) := by
  intro T
  obtain ⟨r₀,hr₀,N,H₀⟩ := exists_crossoverRankOnePhysicalRegularWindingIntegral_eq hδ hδ₁
  obtain ⟨r,d,hr,hd,H⟩ := exists_tendsto_crossoverRankOneExactRadialPalmProfile
    hδ hδ₁ hτ a a₀ ha hA hBulk l k hl hk hLen hAspect
  refine ⟨min r r₀,d,lt_min hr hr₀,hd,?_⟩
  intro ρ hρ hCut F
  obtain ⟨hUnit,hTest⟩ := H hρ (hCut.trans (min_le_left _ _))
  have hEq : ∀ᶠ n in atTop, ∀ (g : P → ℂ), Measurable g →
      F n g=crossoverRankOneExactRadialWindingIntegral (l:=l n) ρ (k n) (a n)
        (fun p ↦ g (unitIntervalNormalizedExponentialPath 1 p.1)) := by
    filter_upwards [(tendsto_atTop.1 hk) N] with n hn g hg
    exact H₀ (k n) hn (l n) (hLen n) (a n) (hBulk n) ρ (hCut.trans (min_le_right _ _)) g hg
  refine ⟨hUnit.congr' (hEq.mono fun n h ↦ (h (fun _ ↦ 1) measurable_const).symm),?_⟩
  intro g hg M hM hBd
  refine (hTest g hg hM hBd).congr' ?_
  filter_upwards [hEq] with n hn
  rw [hn g hg.measurable,hn (fun _ ↦ 1) measurable_const]

end NHBandPoisson
