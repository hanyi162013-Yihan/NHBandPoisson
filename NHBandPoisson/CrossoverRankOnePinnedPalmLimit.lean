module

public import NHBandPoisson.CrossoverRankOnePinnedWindingError

/-! The full normalized physical signed winding integral, with
all defect sectors included, converges to the rank-one Palm law. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology NNReal

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

set_option maxHeartbeats 2100000 in
theorem exists_tendsto_crossoverRankOnePinnedPalmIntegral
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ → ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ n, δ≤1-‖a n‖^2)
    (l k : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n, 3≤l n+1)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((k n+1:ℕ):ℝ)) atTop (𝓝 τ)) :
    let T := (3*τ/(2*(1-‖a₀‖^2))).toNNReal
    ∃ d : ℝ, 0<d ∧ ∀ (g : P → ℂ), Continuous g → ∀ {M : ℝ}, 0≤M → (∀ p, ‖g p‖≤M) →
      Tendsto (fun n ↦ crossoverRankOnePinnedWindingIntegral (l n) (k n) (a n) g) atTop
        (𝓝 ((d:ℂ)*(∫ p, g p ∂crossoverRankOnePalmProfileLaw T))) := by
  intro T
  let A := τ+1
  have hA₀ : 0≤A := by unfold A; positivity
  have hAs : ∀ᶠ n in atTop, ((l n+1:ℕ):ℝ)≤A*(k n+1:ℝ) := by
    filter_upwards [hAspect.eventually_le_const (lt_add_one τ)] with n hn
    have hW : 0<((k n+1:ℕ):ℝ) := by positivity
    simpa only [A,Nat.cast_add,Nat.cast_one] using (div_le_iff₀ hW).mp hn
  obtain ⟨r₀,hr₀,H₀⟩ := exists_tendsto_crossoverRankOnePinnedWindingDifference
    hδ hδ₁ hA₀ l k a hk hLen hBulk hAs
  obtain ⟨r,d,hr,hd,H⟩ := exists_tendsto_crossoverRankOnePhysicalRegularPalmProfile
    hδ hδ₁ hτ a a₀ ha hA hBulk l k hl hk hLen hAspect
  let ρ := min r r₀
  have hρ : 0<ρ := lt_min hr hr₀
  let R (n : ℕ) (g : P → ℂ) := crossoverRankOnePhysicalRegularWindingIntegral (l n) ρ (k n) (a n) g
  obtain ⟨hUR,hRatio⟩ := H hρ (min_le_left _ _)
  refine ⟨d,hd,?_⟩
  intro g hg M hM hBd
  let F (n : ℕ) := crossoverRankOnePinnedWindingIntegral (l n) (k n) (a n) g
  have hError : Tendsto (fun n ↦ F n-R n g) atTop (𝓝 0) :=
    H₀ hρ (min_le_right _ _) (fun _ ↦ g) (fun _ ↦ hg.measurable) hM (fun _ ↦ hBd)
  have hNZ : ∀ᶠ n in atTop, R n (fun _ ↦ 1)≠0 :=
    hUR.eventually (isOpen_ne.mem_nhds (Complex.ofReal_ne_zero.mpr hd.ne'))
  have hG := ((hRatio g hg hM hBd).mul hUR).congr' (hNZ.mono fun n hn ↦
    div_mul_cancel₀ (R n g) hn)
  rw [mul_comm _ (d:ℂ)] at hG
  have hF := hG.add hError
  rw [add_zero] at hF
  refine hF.congr fun n ↦ ?_
  change R n g+(F n-R n g)=F n
  rw [add_comm,sub_add_cancel]

set_option maxHeartbeats 1600000 in
theorem exists_tendsto_crossoverRankOnePinnedPalmProfile
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ → ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ n, δ≤1-‖a n‖^2)
    (l k : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n, 3≤l n+1)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((k n+1:ℕ):ℝ)) atTop (𝓝 τ)) :
    let T := (3*τ/(2*(1-‖a₀‖^2))).toNNReal
    let F (n : ℕ) (g : P → ℂ) := crossoverRankOnePinnedWindingIntegral (l n) (k n) (a n) g
    ∃ d : ℝ, 0<d ∧ Tendsto (fun n ↦ F n (fun _ ↦ 1)) atTop (𝓝 (d:ℂ)) ∧
      ∀ (g : P → ℂ), Continuous g → ∀ {M : ℝ}, 0≤M → (∀ p, ‖g p‖≤M) →
        Tendsto (fun n ↦ F n g/F n (fun _ ↦ 1)) atTop
          (𝓝 (∫ p, g p ∂crossoverRankOnePalmProfileLaw T)) := by
  intro T F
  obtain ⟨d,hd,H⟩ := exists_tendsto_crossoverRankOnePinnedPalmIntegral
    hδ hδ₁ hτ a a₀ ha hA hBulk l k hl hk hLen hAspect
  have hT : 0<T := Real.toNNReal_pos.mpr (div_pos (mul_pos (by norm_num) hτ)
    (mul_pos (by norm_num) (hδ.trans_le hA)))
  let : IsProbabilityMeasure (crossoverRankOnePalmProfileLaw T) :=
    isProbabilityMeasure_crossoverRankOnePalmProfileLaw hT
  have hU := H (fun _ ↦ 1) continuous_const zero_le_one (fun _ ↦ by simp)
  simp only [integral_const,probReal_univ,one_smul,mul_one] at hU
  refine ⟨d,hd,hU,?_⟩
  intro g hg M hM hBd
  have hdc : (d:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have h := (H g hg hM hBd).div hU hdc
  rwa [mul_div_cancel_left₀ _ hdc] at h

end NHBandPoisson
