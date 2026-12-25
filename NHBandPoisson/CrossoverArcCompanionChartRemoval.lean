module

public import NHBandPoisson.CrossoverArcCompanionSignedChart
public import NHBandPoisson.CrossoverArcCompanionDefectLimit
public import NHBandPoisson.GinibreFlatScalarCalibration

/-! Removing the exceptional charts from the signed winding sum costs o(1)
in physical units, uniformly over all bounded winding-dependent tests. -/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "V" => Fin l → ℝ × ℝ

theorem crossoverRankOneMixedPhysicalScale_zero_eq (l k : ℕ) :
    crossoverRankOneMixedPhysicalScale l k 0 0 = (2/3)*crossoverRankOnePhysicalNormalization l k 0 := by
  have hD := ginibreTangentFourierDeterminant_pos (q:=0) le_rfl (δ:=1) zero_lt_one le_rfl (by norm_num) l
  have h := congrArg (fun z : ℂ ↦ ‖z‖) (ginibreFlatAugmentedSiteEdge_scalar_calibration (l:=l) 0 (by norm_num))
  have hF : ((l+1:ℕ):ℝ)^2*‖(ginibreFlatAugmentedSiteEdge (l+1) 0).det‖*(3/2) =
      ginibreTangentFourierDeterminant l 0 := by
    simp only [norm_mul,norm_pow,Complex.norm_natCast,norm_zero,zero_pow (by decide : (2:ℕ)≠0),
      sub_zero,Complex.ofReal_one,inv_one,mul_one,Complex.norm_real,Real.norm_of_nonneg hD.le,
      norm_div,Complex.norm_ofNat] at h
    exact h
  unfold crossoverRankOneMixedPhysicalScale crossoverRankOnePhysicalNormalization
  simp only [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  rw [← hF]
  ring

def crossoverArcCompanionChartIntegral (k : ℕ) (a g : J → ℂ) (w gauge : ℂ)
    (f : ℤ → V → ℂ) (S : ℤ → Set V) : ℂ :=
  (∑ m ∈ crossoverRankOneAdmissibleWindings (l+1), ∫ v : V,(S m).indicator
    (fun u ↦ crossoverArcCompanionPinnedSignedFactor m k a g w gauge u*f m u) v)/
      (crossoverRankOnePhysicalNormalization l k 0:ℂ)

theorem norm_crossoverArcCompanionChartIntegral_sub_regular_le
    (hl : 3≤l+1) (k : ℕ) (a g : J → ℂ) (w gauge : ℂ) {ε ρ : ℝ} (hρ : 2*ε≤ρ) (hπ : ρ≤Real.pi)
    (f : ℤ → V → ℂ) (hf : ∀ m, Measurable (f m)) (hf₁ : ∀ m v, ‖f m v‖≤1)
    (hTop : ∀ (D : Finset J) (m : ℤ), (∫⁻ v,crossoverArcCompanionDefectSector ε D k a g w gauge m v) ≠ ⊤) :
    ‖crossoverArcCompanionChartIntegral k a g w gauge f crossoverPinnedRankOnePrincipalChart-
      crossoverArcCompanionChartIntegral k a g w gauge f (fun m ↦ crossoverPinnedRankOneRegularChart m ρ)‖ ≤
        (2/3)*crossoverArcCompanionDefectSum l k a g w gauge ε := by
  let C := crossoverRankOnePhysicalNormalization l k 0
  let U := crossoverRankOneAdmissibleWindings (l+1)
  let F (m : ℤ) (v : V) := crossoverArcCompanionPinnedSignedFactor m k a g w gauge v*f m v
  let A (m : ℤ) := ∫ v : V,(crossoverPinnedRankOnePrincipalChart m).indicator (F m) v
  let B (m : ℤ) := ∫ v : V,(crossoverPinnedRankOneRegularChart m ρ).indicator (F m) v
  let d (m : ℤ) (D : Finset J) := (∫⁻ v,crossoverArcCompanionDefectSector ε D k a g w gauge m v).toReal
  let T := (Finset.univ : Finset J).powerset.erase ∅
  have hC : 0<C := crossoverRankOnePhysicalNormalization_pos (δ:=1) zero_lt_one le_rfl l k 0 (by norm_num)
  have hA (m : ℤ) : ‖A m-B m‖ ≤ ∑ D∈T,d m D :=
    (integrable_and_norm_integral_crossoverArcCompanionPrincipal_sub_regular_le hl m k a g w gauge
      hρ hπ (f m) (hf m) (hf₁ m) (fun D ↦ hTop D m)).2
  change ‖(∑ m∈U,A m)/(C:ℂ)-(∑ m∈U,B m)/(C:ℂ)‖ ≤ _
  rw [← sub_div,← Finset.sum_sub_distrib,norm_div,Complex.norm_real,Real.norm_of_nonneg hC.le]
  have hSum := (norm_sum_le U (fun m ↦ A m-B m)).trans (Finset.sum_le_sum fun m _ ↦ hA m)
  refine (div_le_div_of_nonneg_right hSum hC.le).trans_eq ?_
  unfold crossoverArcCompanionDefectSum
  simp_rw [← Finset.sum_div]
  rw [crossoverRankOneMixedPhysicalScale_zero_eq]
  change _ / C = (2/3)*(_ / ((2/3)*C))
  field_simp
  rfl

theorem exists_tendsto_crossoverArcCompanionChartIntegral_sub_regular :
    ∃ ρ₀ : ℝ, 0<ρ₀ ∧ ∀ ρ ∈ Ioc 0 ρ₀, ∀ (l k : ℕ → ℕ)
      (a g : (n : ℕ) → Fin (l n+1) → ℂ) (w gauge : ℕ → ℂ) (B : ℕ → ℝ),
      Tendsto k atTop atTop → ∀ {T G Γ : ℝ}, 0<T → 0≤G → 0≤Γ →
      (∀ᶠ n in atTop,
        let L := ((l n+1:ℕ):ℝ)
        let W := (k n+1:ℝ)
        3≤l n+1 ∧ L≤T*W ∧ W*L*(B n+‖w n‖)^2≤G ∧ ‖Complex.exp (gauge n)‖^2≤Γ ∧
          (∀ i, ‖a n i‖≤B n) ∧ (∀ i, ‖g n i‖≤1)) →
      ∀ f : (n : ℕ) → ℤ → (Fin (l n) → ℝ × ℝ) → ℂ,
      (∀ᶠ n in atTop, (∀ m, Measurable (f n m)) ∧ (∀ m v, ‖f n m v‖≤1)) →
      Tendsto (fun n ↦ crossoverArcCompanionChartIntegral (k n) (a n) (g n) (w n) (gauge n) (f n)
        crossoverPinnedRankOnePrincipalChart - crossoverArcCompanionChartIntegral (k n) (a n) (g n)
          (w n) (gauge n) (f n) (fun m ↦ crossoverPinnedRankOneRegularChart m ρ)) atTop (𝓝 0) := by
  obtain ⟨ε₀,hε₀,H⟩ := exists_tendsto_crossoverArcCompanionDefectSum
  refine ⟨min (2*ε₀) Real.pi,lt_min (by positivity) Real.pi_pos,?_⟩
  intro ρ hρ l k a g w gauge B hk T G Γ hT hG hJ hCtrl f hf
  let ε := ρ/2
  have hε : ε∈Ioc 0 ε₀ := ⟨half_pos hρ.1,by unfold ε; linarith only [hρ.2.trans (min_le_left _ _)]⟩
  obtain ⟨hTop,hSum⟩ := H ε hε l k a g w gauge B hk hT hG hJ hCtrl
  have hLimit := hSum.const_mul (2/3)
  rw [mul_zero] at hLimit
  apply squeeze_zero_norm' _ hLimit
  filter_upwards [hTop,hCtrl,hf] with n hfin hn hfn
  exact norm_crossoverArcCompanionChartIntegral_sub_regular_le hn.1 (k n) (a n) (g n) (w n) (gauge n)
    (by unfold ε; linarith) (hρ.2.trans (min_le_right _ _)) (f n) hfn.1 hfn.2 hfin

end NHBandPoisson
