module

public import NHBandPoisson.CrossoverArcRegularSpatialIntegral
public import NHBandPoisson.CrossoverArcCompanionChartRemoval

/-! The principal-chart signed integral differs by a vanishing error from a
finite Gaussian winding sum for arbitrary sequences of bounded tests. -/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "P" => Fin l → ℝ × ℝ

def crossoverArcPhysicalGaussianWindingSum (ρ : ℝ) (k : ℕ) (a g : J→ℂ)
    (w gauge : ℂ) (f : ℤ→P→ℂ) : ℂ :=
  let W := (k+1:ℝ)
  let T := crossoverRankOneFreeReferenceCoordinates (l:=l) 0 W
  let ν := crossoverGaussianBlockLaw (l+1)
  ∑ m ∈ crossoverRankOneAdmissibleWindings (l+1), (crossoverRankOneReferenceWindingWeight 0 W (l+1) m:ℂ)*
    ∫ z, crossoverArcCenteredCompanionReferenceLikelihood k m (T z)*
      crossoverArcRegularSpatialTest ρ k m a g w gauge (f m) (T z) ∂ν.prod ν

theorem exists_crossoverArcCompanionChartIntegral_regular_eq_gaussian :
    ∃ r q : ℝ, 0<r ∧ 0<q ∧ ∃ N : ℕ, ∀ k≥N, ∀ l : ℕ, 3≤l+1 → ∀ ρ≤r,
    ∀ (a g : Fin (l+1)→ℂ) (w gauge : ℂ), (∀ i, ‖a i+w*g i‖^2≤q) →
    ∀ (f : ℤ→(Fin l→ℝ×ℝ)→ℂ), (∀ m, Measurable (f m)) →
      crossoverArcCompanionChartIntegral k a g w gauge f (fun m ↦ crossoverPinnedRankOneRegularChart m ρ)=
        crossoverArcPhysicalGaussianWindingSum ρ k a g w gauge f := by
  obtain ⟨r,q,hr,hq,N,H⟩ := exists_integral_crossoverArcCompanionPinnedSignedFactor_regular_eq_gaussian
  refine ⟨r,q,hr,hq,N,?_⟩
  intro k hk l hl ρ hρ a g w gauge hs f hf
  have hC := crossoverRankOnePhysicalNormalization_pos (δ:=1) zero_lt_one le_rfl l k 0 (by norm_num)
  unfold crossoverArcCompanionChartIntegral crossoverArcPhysicalGaussianWindingSum
  dsimp only
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m _
  rw [H k hk l hl ρ hρ m a g w gauge hs (f m) (hf m)]
  field_simp [Complex.ofReal_ne_zero.mpr hC.ne']

theorem exists_tendsto_crossoverArcCompanionChartIntegral_sub_gaussian :
    ∃ r : ℝ, 0<r ∧ ∀ ρ ∈ Ioc 0 r, ∀ (l k : ℕ→ℕ)
      (a g : (n : ℕ)→Fin (l n+1)→ℂ) (w gauge : ℕ→ℂ) (B : ℕ→ℝ),
      Tendsto k atTop atTop → ∀ {T G Γ : ℝ}, 0<T → 0≤G → 0≤Γ →
      (∀ᶠ n in atTop,
        let L := ((l n+1:ℕ):ℝ)
        let W := (k n+1:ℝ)
        3≤l n+1 ∧ L≤T*W ∧ W*L*(B n+‖w n‖)^2≤G ∧ ‖Complex.exp (gauge n)‖^2≤Γ ∧
          (∀ i, ‖a n i‖≤B n) ∧ (∀ i, ‖g n i‖≤1)) →
      ∀ f : (n : ℕ)→ℤ→(Fin (l n)→ℝ×ℝ)→ℂ,
      (∀ᶠ n in atTop, (∀ m, Measurable (f n m)) ∧ (∀ m v, ‖f n m v‖≤1)) →
      Tendsto (fun n ↦ crossoverArcCompanionChartIntegral (k n) (a n) (g n) (w n) (gauge n) (f n)
        crossoverPinnedRankOnePrincipalChart -
        crossoverArcPhysicalGaussianWindingSum ρ (k n) (a n) (g n) (w n) (gauge n) (f n)) atTop (𝓝 0) := by
  obtain ⟨r,q,hr,hq,N,H⟩ := exists_crossoverArcCompanionChartIntegral_regular_eq_gaussian
  obtain ⟨s,hs,Hcut⟩ := exists_tendsto_crossoverArcCompanionChartIntegral_sub_regular
  refine ⟨min r s,lt_min hr hs,?_⟩
  intro ρ hρ l k a g w gauge B hk T G Γ hT hG hΓ hctrl f hf
  have h := Hcut ρ ⟨hρ.1,hρ.2.trans (min_le_right _ _)⟩ l k a g w gauge B hk hT hG hΓ hctrl f hf
  have hWidth : Tendsto (fun n ↦ (k n+1:ℝ)) atTop atTop := tendsto_atTop_mono
    (fun n ↦ le_add_of_nonneg_right (by norm_num : 0≤(1:ℝ))) (tendsto_natCast_atTop_atTop.comp hk)
  apply h.congr'
  filter_upwards [hk.eventually_ge_atTop N,hctrl,hf,hWidth.eventually_ge_atTop (G/q)] with n hn hc hfn hw
  rw [H (k n) hn (l n) hc.1 ρ (hρ.2.trans (min_le_left _ _)) (a n) (g n) (w n) (gauge n) ?_ (f n) hfn.1]
  intro i
  have hW : 0<(k n+1:ℝ) := by positivity
  have hL : 1≤((l n+1:ℕ):ℝ) := by exact_mod_cast Nat.le_add_left 1 (l n)
  have hmul := mul_le_mul_of_nonneg_left hL hW.le
  have henergy := (mul_le_mul_of_nonneg_right hmul (sq_nonneg (B n+‖w n‖))).trans hc.2.2.1
  rw [mul_one] at henergy
  have hq' : (B n+‖w n‖)^2≤q := by
    apply le_of_mul_le_mul_left _ hW
    exact henergy.trans ((div_le_iff₀ hq).mp hw)
  apply (pow_le_pow_left₀ (norm_nonneg _) _ 2).trans hq'
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact add_le_add (hc.2.2.2.2.1 i) (mul_le_of_le_one_right (norm_nonneg _) (hc.2.2.2.2.2 i))

end NHBandPoisson
