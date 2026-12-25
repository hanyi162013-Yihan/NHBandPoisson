module

public import NHBandPoisson.CrossoverArcGaugedMomentLimit

/-! The original signed, principal-chart companion integral at the microscopic
ring center has the short-arc second-moment limit up to a positive
normalization, with no retained chart or determinant cutoff. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology NNReal ComplexConjugate

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)

def crossoverArcPrincipalIntervalMoment (k : ℕ) (w : ℂ) (d : unitInterval) (a : J→ℂ) : ℂ :=
  let ε : ℂ := ((Real.sqrt ((l+1:ℝ)*(k+1:ℝ)))⁻¹:ℝ)
  crossoverArcCompanionChartIntegral k (fun i ↦ ε*a i) (fun i ↦ crossoverArcIntervalMark d (quadraticRingSiteTime i))
    (ε*w) (crossoverArcIntervalGauge d a w) (fun _ _ ↦ 1) crossoverPinnedRankOnePrincipalChart

theorem norm_crossoverArcIntervalGauge_le (d : unitInterval) (a : J→ℂ) (w : ℂ)
    {B : ℝ} (hB : 0≤B) (ha : ∀ i,‖a i‖≤B) : ‖crossoverArcIntervalGauge d a w‖≤‖w‖*B := by
  let A := crossoverArcDiscreteInterval l d
  have hs : ‖∑ i∈A,a i‖≤(l+1:ℝ)*B := by
    calc
      _ ≤ ∑ i∈A,‖a i‖ := norm_sum_le _ _
      _ ≤ ∑ _i∈A,B := Finset.sum_le_sum fun i _ ↦ ha i
      _ = (A.card:ℝ)*B := by simp only [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (show A.card≤l+1 by
                simpa only [Fintype.card_fin] using Finset.card_le_univ A)) hB
  have hn : ‖(l+1:ℂ)‖=(l+1:ℝ) := by rw [← Nat.cast_add_one,Complex.norm_natCast,Nat.cast_add_one]
  unfold crossoverArcIntervalGauge
  rw [norm_neg,norm_mul,RCLike.norm_conj,norm_div,hn]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (div_le_iff₀ (by positivity)).mpr (hs.trans_eq (mul_comm _ _))

def crossoverArcIntervalMicroscopicScale (l k : ℕ) : ℝ :=
  (Real.sqrt ((l+1:ℝ)*(k+1:ℝ)))⁻¹

theorem crossoverArcIntervalMicroscopicScale_normalization (l k : ℕ) :
    ((k+1:ℝ)*(l+1:ℝ))*(crossoverArcIntervalMicroscopicScale l k)^2=1 := by
  unfold crossoverArcIntervalMicroscopicScale
  rw [inv_pow,Real.sq_sqrt (by positivity)]
  field_simp

theorem eventually_crossoverArcPrincipalInterval_source_bounds {τ : ℝ} (l k : ℕ→ℕ)
    (hLen : ∀ n, 3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (w : ℂ) (d : unitInterval) (a : ∀ n, Fin (l n+1)→ℂ)
    {B : ℝ} (hB : 0≤B) (ha : ∀ n i, ‖a n i‖≤B) :
    let ε n := crossoverArcIntervalMicroscopicScale (l n) (k n)
    ∀ᶠ n in atTop,
      3≤l n+1 ∧ ((l n+1:ℕ):ℝ)≤(τ+1)*(k n+1:ℝ) ∧
      (k n+1:ℝ)*((l n+1:ℕ):ℝ)*(ε n*B+‖(ε n:ℂ)*w‖)^2≤(B+‖w‖)^2 ∧
      ‖Complex.exp (crossoverArcIntervalGauge d (a n) w)‖^2≤Real.exp (2*(‖w‖*B)) ∧
      (∀ i, ‖(ε n:ℂ)*a n i‖≤ε n*B) ∧
      (∀ i : Fin (l n+1), ‖crossoverArcIntervalMark d (quadraticRingSiteTime i)‖≤1) := by
  dsimp only
  let L (n : ℕ) : ℝ := l n+1
  let W (n : ℕ) : ℝ := k n+1
  let ε (n : ℕ) := (Real.sqrt (L n*W n))⁻¹
  let γ n := crossoverArcIntervalGauge d (a n) w
  have hW n : 0<W n := by unfold W; positivity
  have hε n : 0≤ε n := by unfold ε; positivity
  have hnorm n (z : ℂ) : ‖(ε n:ℂ)*z‖ = ε n*‖z‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hε n)]
  have hCal n : (W n*L n)*(ε n)^2=1 := crossoverArcIntervalMicroscopicScale_normalization _ _
  filter_upwards [hRatio.eventually_le_const (lt_add_one τ)] with n hn
  refine ⟨hLen n,?_,?_,?_,?_,fun i ↦ norm_crossoverArcIntervalMark_le_one _ _⟩
  · simpa only [Nat.cast_add_one] using (div_le_iff₀ (hW n)).mp hn
  · change W n*((l n+1:ℕ):ℝ)*(ε n*B+‖(ε n:ℂ)*w‖)^2≤(B+‖w‖)^2
    rw [hnorm,← mul_add,mul_pow,Nat.cast_add_one]
    change W n*L n*((ε n)^2*(B+‖w‖)^2)≤_
    rw [← mul_assoc,hCal,one_mul]
  · rw [Complex.norm_exp,← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h := (Complex.re_le_norm (γ n)).trans (norm_crossoverArcIntervalGauge_le d (a n) w hB (ha n))
    simpa only [Nat.cast_ofNat] using mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤2)
  · intro i
    change ‖(ε n:ℂ)*a n i‖≤ε n*B
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left (ha n i) (hε n)

theorem exists_tendsto_crossoverArcPrincipalIntervalMoment_shortArc_allMarks_withIntensity
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ)) :
    let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
    ∃ c : ℝ, 0<c ∧
      Tendsto (fun n ↦ crossoverArcCenterIntensityRatio (l n) (k n)) atTop (𝓝 (c)) ∧
      ∀ (w : ℂ) (d : unitInterval) (a : ∀ n,Fin (l n+1)→ℂ)
        {B : ℝ} (_hB : 0≤B) (_ha : ∀ n i,‖a n i‖≤B),
        Tendsto (fun n ↦ crossoverArcPrincipalIntervalMoment (k n) w d (a n)) atTop
          (𝓝 ((c:ℂ)*(crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue S⁻¹) S d (‖w‖^2):ℂ))) := by
  intro S
  obtain ⟨c,hc,hMass,H₀⟩ := exists_tendsto_crossoverArcIntervalGaussianMoment_shortArc_allMarks_withIntensity hτ l k hl hk hLen hRatio
  refine ⟨c,hc,hMass,?_⟩
  intro w d a B hB ha
  obtain ⟨r,hr,H⟩ := H₀ w d a hB ha
  obtain ⟨s,hs,Hcut⟩ := exists_tendsto_crossoverArcCompanionChartIntegral_sub_gaussian
  let ρ := min r s
  have hρ : 0<ρ := lt_min hr hs
  let L (n : ℕ) : ℝ := l n+1
  let W (n : ℕ) : ℝ := k n+1
  let ε (n : ℕ) := (Real.sqrt (L n*W n))⁻¹
  let β n (i : Fin (l n+1)) := (ε n:ℂ)*a n i
  let g n (i : Fin (l n+1)) := crossoverArcIntervalMark d (quadraticRingSiteTime i)
  let γ n := crossoverArcIntervalGauge d (a n) w
  let Γ := Real.exp (2*(‖w‖*B))
  have hCompare := Hcut ρ ⟨hρ,min_le_right _ _⟩ l k β g (fun n ↦ (ε n:ℂ)*w) γ (fun n ↦ ε n*B)
    hk (T:=τ+1) (G:=(B+‖w‖)^2) (Γ:=Γ) (by positivity) (sq_nonneg _) (Real.exp_nonneg _) (eventually_crossoverArcPrincipalInterval_source_bounds l k hLen hRatio w d a hB ha) (fun _ _ _ ↦ 1) (Eventually.of_forall fun _ ↦
          ⟨fun _ ↦ measurable_const,fun _ _ ↦ (norm_one (α:=ℂ)).le⟩)
  change Tendsto (fun n ↦ crossoverArcPrincipalIntervalMoment (k n) w d (a n)-
    crossoverArcIntervalGaussianMoment ρ (k n) w d (a n)) atTop (𝓝 0) at hCompare
  simpa only [sub_add_cancel,zero_add] using hCompare.add (H ρ ⟨hρ,min_le_left _ _⟩)

theorem exists_tendsto_crossoverArcPrincipalIntervalMoment_shortArc_allMarks
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ)) :
    let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
    ∃ c : ℝ, 0<c ∧
      ∀ {w : ℂ} (_hw : w≠0) (d : unitInterval) (a : ∀ n,Fin (l n+1)→ℂ)
        {B : ℝ} (_hB : 0≤B) (_ha : ∀ n i,‖a n i‖≤B),
        Tendsto (fun n ↦ crossoverArcPrincipalIntervalMoment (k n) w d (a n)) atTop
          (𝓝 ((c:ℂ)*(crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue S⁻¹) S d (‖w‖^2):ℂ))) := by
  obtain ⟨c,hc,_,H⟩ := exists_tendsto_crossoverArcPrincipalIntervalMoment_shortArc_allMarks_withIntensity hτ l k hl hk hLen hRatio
  exact ⟨c,hc,fun {w} _ ↦ H w⟩

theorem exists_tendsto_crossoverArcPrincipalIntervalMoment_shortArc
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    {w : ℂ} (hw : w≠0) (d : unitInterval) (a : ∀ n,Fin (l n+1)→ℂ) {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B) :
    let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
    ∃ c : ℝ, 0<c ∧ Tendsto (fun n ↦ crossoverArcPrincipalIntervalMoment (k n) w d (a n)) atTop
      (𝓝 ((c:ℂ)*(crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue S⁻¹) S d (‖w‖^2):ℂ))) := by
  obtain ⟨c,hc,H⟩ := exists_tendsto_crossoverArcPrincipalIntervalMoment_shortArc_allMarks hτ l k hl hk hLen hRatio
  exact ⟨c,hc,H hw d a hB ha⟩

end NHBandPoisson
