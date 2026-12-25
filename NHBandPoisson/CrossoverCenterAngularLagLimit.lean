module

public import NHBandPoisson.CrossoverCenterAngularEdgeTrace
public import NHBandPoisson.CrossoverCompactCriticalFilterVariance
public import NHBandPoisson.CrossoverWeightedPairLagLimit

/-! The finite center angular trace-log coefficients have uniformly
summable tails and explicit infinite-ring limits. -/

@[expose] public noncomputable section

open Filter Matrix
open scoped Topology Fin.IntCast Fin.NatCast Fin.CommRing

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)

def crossoverCenterAngularInfinitePair (d e h : ℤ) : ℂ :=
  crossoverRankOneInfiniteFlatAugmentedInverse 0 false false (h+e) *
    crossoverRankOneInfiniteFlatAugmentedInverse 0 false false (d-h)

def crossoverCenterAngularInfiniteLag (h : ℤ) : ℂ :=
  (2/9)^2*crossoverCenterAngularInfinitePair 0 0 h +
  (2/9)*(1/9)*crossoverCenterAngularInfinitePair 0 1 h +
  (1/9)*(2/9)*crossoverCenterAngularInfinitePair 1 0 h +
  (1/9)^2*crossoverCenterAngularInfinitePair 1 1 h

def crossoverCenterAngularTraceLogLag (h : J) : ℂ :=
  let G := ginibreFlatAugmentedSiteEdge (l+1) 0
  crossoverCenterAngularEdgeLag h -
    if h=0 then (2/9)*G⁻¹ (.inr 0) (.inr 0)+(1/9)*G⁻¹ (.inr 1) (.inr 0) else 0

def crossoverCenterAngularInfiniteTraceLogLag (h : ℤ) : ℂ :=
  crossoverCenterAngularInfiniteLag h -
    if h=0 then (2/9)*crossoverRankOneInfiniteFlatAugmentedInverse 0 false false 0 +
      (1/9)*crossoverRankOneInfiniteFlatAugmentedInverse 0 false false 1 else 0

theorem tendsto_crossoverCenterAngularTraceLogLag (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) (h : ℤ) :
    Tendsto (fun n ↦ crossoverCenterAngularTraceLogLag (l:=l n) (Int.cast h)) atTop
      (𝓝 (crossoverCenterAngularInfiniteTraceLogLag h)) := by
  have h₁ : ∀ᶠ n : ℕ in atTop, (1:ℝ) ≤ 1-‖(0:ℂ)‖^2 := by simp
  have hPair (d e : ℤ) := tendsto_crossoverFlatBlockQuadraticLagCoefficient
    (by norm_num : (0:ℝ)<1) le_rfl (fun _ ↦ 0) 0 tendsto_const_nhds
    (by simp) h₁ l hl false false false false d e h
  have hT (d : ℤ) := tendsto_crossoverRankOneFlatAugmentedInverse_int_lag
    (by norm_num : (0:ℝ)<1) le_rfl (fun _ ↦ 0) 0 tendsto_const_nhds
    (by simp) h₁ l hl (fun _ ↦ 0) false false d
  have hEdge := ((((hPair 0 0).const_mul ((2/9:ℂ)^2)).add
      ((hPair 0 1).const_mul ((2/9:ℂ)*(1/9)))).add
      ((hPair 1 0).const_mul ((1/9:ℂ)*(2/9)))).add
      ((hPair 1 1).const_mul ((1/9:ℂ)^2))
  have hLag : Tendsto (fun n ↦ crossoverCenterAngularEdgeLag (l:=l n) (Int.cast h)) atTop
      (𝓝 (crossoverCenterAngularInfiniteLag h)) := by
    simpa only [crossoverCenterAngularEdgeLag, crossoverCenterAngularInfiniteLag,
      crossoverCenterAngularInfinitePair, Int.cast_zero, Int.cast_one] using hEdge
  by_cases hh : h=0
  · subst h
    have ht := hLag.sub (((hT 0).const_mul (2/9:ℂ)).add ((hT 1).const_mul (1/9:ℂ)))
    simpa only [crossoverCenterAngularTraceLogLag, crossoverCenterAngularInfiniteTraceLogLag,
      Int.cast_zero, Int.cast_one, zero_add, ginibreSiteEdgeLabel, Bool.false_eq_true,
      ite_false, ite_true] using ht
  · refine (show Tendsto
      (fun n ↦ crossoverCenterAngularEdgeLag (l:=l n) (Int.cast h)) atTop
      (𝓝 (crossoverCenterAngularInfiniteTraceLogLag h)) by
        simpa only [crossoverCenterAngularInfiniteTraceLogLag, hh, ite_false, sub_zero] using hLag).congr' ?_
    filter_upwards [eventually_fin_intCast_eq_zero_iff l hl h] with n hn
    simp only [crossoverCenterAngularTraceLogLag, hn, hh, ite_false, sub_zero]

theorem exists_crossoverCenterAngularTraceLogLag_geometric :
    ∃ C r : ℝ, 0<C ∧ 0<r ∧ r<1 ∧ ∀ l : ℕ, 3≤l+1 → ∀ h : Fin (l+1),
      ‖crossoverCenterAngularTraceLogLag h‖≤C*r^(cyclicBlockDistance h 0) := by
  obtain ⟨C,r,hC,hr,hr₁,H⟩ :=
    exists_crossoverFlatBlockQuadraticLagCoefficient_geometric (by norm_num : (0:ℝ)<1)
  obtain ⟨D,s,hD,hs,hs₁,HD⟩ :=
    exists_crossoverRankOneFlatInverse_entry_geometric (by norm_num : (0:ℝ)<1)
  refine ⟨C+D,r,by positivity,hr,hr₁,?_⟩
  intro l hl h
  let G := ginibreFlatAugmentedSiteEdge (l+1) 0
  let B := C*r^(cyclicBlockDistance h 0)
  have hB : 0≤B := by unfold B; positivity
  have hPair (d e : Fin (l+1)) (he : e=0 ∨ e=1 ∨ e= -1) :
      ‖crossoverFlatBlockQuadraticLagCoefficient 0 false false false false d e h‖≤B :=
    H l hl 0 (by simp) false false false false d e h he
  have hDiag : ‖G⁻¹ (.inr 0) (.inr 0)‖≤D := by
    simpa only [G, ginibreSiteEdgeLabel, Bool.false_eq_true, ite_false,
      cyclicBlockDistance_self, pow_zero, mul_one] using HD l hl 0 (by simp) false false 0 0
  have hAhead : ‖G⁻¹ (.inr 1) (.inr 0)‖≤D := by
    refine (HD l hl 0 (by simp) false false 1 0).trans ?_
    exact mul_le_of_le_one_right hD.le (pow_le_one₀ hs.le hs₁.le)
  have hCoeff : ‖crossoverCenterAngularEdgeLag h‖≤B := by
    unfold crossoverCenterAngularEdgeLag
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) le_rfl).trans ?_
    simp only [norm_mul, norm_pow, norm_div]
    norm_num
    nlinarith only [hB,hPair 0 0 (Or.inl rfl),hPair 0 1 (Or.inr (Or.inl rfl)),
      hPair 1 0 (Or.inl rfl),hPair 1 1 (Or.inr (Or.inl rfl))]
  by_cases hh : h=0
  · subst h
    have hB₀ : B=C := by simp [B,cyclicBlockDistance_self]
    have hLocal : ‖(2/9:ℂ)*G⁻¹ (.inr 0) (.inr 0)+(1/9:ℂ)*G⁻¹ (.inr 1) (.inr 0)‖≤D := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, norm_div]
      norm_num
      nlinarith only [hD,hDiag,hAhead]
    simpa only [crossoverCenterAngularTraceLogLag, ite_true, cyclicBlockDistance_self, pow_zero,
      mul_one, hB₀] using (norm_sub_le _ _).trans (add_le_add hCoeff hLocal)
  · simp only [crossoverCenterAngularTraceLogLag, hh, ite_false, sub_zero]
    exact hCoeff.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) (by positivity))

end NHBandPoisson
