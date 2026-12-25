module

public import NHBandPoisson.CrossoverRankOneRegularTraceLagDecay
public import NHBandPoisson.GinibreFlatShiftedTrace
public import NHBandPoisson.GinibreRingInverseSummability

/-! Only local lag traces are needed to calibrate the ordinary trace
of the compressed perturbation. Geometric decay of the flat inverse
suppresses the remaining lags uniformly in the circle length. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker BigOperators Fin.CommRing

namespace NHBandPoisson

set_option maxHeartbeats 4000000 in
theorem exists_norm_trace_ginibreFlatInverse_mul_blocks_le_of_lag_traces
    {δ : ℝ} (hδ : 0<δ) :
    ∃ C r : ℝ, 0<C ∧ 0<r ∧ r<1 ∧
      ∀ {l : ℕ}, 3≤l+1 → ∀ a : ℂ, δ≤1-‖a‖^2 →
      ∀ {F : Type*} [Fintype F] [DecidableEq F],
      ∀ (T : Matrix ((Fin (l+1)⊕Fin (l+1))×F) ((Fin (l+1)⊕Fin (l+1))×F) ℂ)
        (m : ℕ) {B ε : ℝ}, 0≤B → 0≤ε →
      let b (s t : Bool) (d : Fin (l+1)) := ∑ i : Fin (l+1),
        (ginibreSiteEdgeBlock T (ginibreSiteEdgeLabel s i) (ginibreSiteEdgeLabel t (i+d))).trace
      (∀ s t d, ‖b s t d‖≤B) →
      (∀ s t d, cyclicBlockDistance d 0≤m → ‖b s t d‖≤ε) →
      let G := ginibreFlatAugmentedSiteEdge (l+1) a ⊗ₖ (1:Matrix F F ℂ)
      ‖(G⁻¹*T).trace‖≤C*(ε+B*r^m) := by
  obtain ⟨K,ρ,hK,hρ,hρ₁,H⟩ := exists_crossoverRankOneFlatInverse_entry_geometric hδ
  let r := Real.sqrt ρ
  have hr : 0<r := Real.sqrt_pos.mpr hρ
  have hr₂ : r^2=ρ := Real.sq_sqrt hρ.le
  have hr₁ : r<1 := (sq_lt_sq₀ hr.le zero_le_one).mp (by rw [hr₂,one_pow]; exact hρ₁)
  refine ⟨8*K*(1-r)⁻¹,r,by positivity [sub_pos.mpr hr₁],hr,hr₁,?_⟩
  intro l hL a ha F _ _ T m B ε hB hε b hAll hNear G
  let G₀ := ginibreFlatAugmentedSiteEdge (l+1) a
  let p (s t : Bool) (d : Fin (l+1)) :=
    G₀⁻¹ (ginibreSiteEdgeLabel t d) (ginibreSiteEdgeLabel s 0)*b s t d
  have hUnit := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l a hδ ha).1
  have hEq : (G⁻¹*T).trace=∑ s : Bool,∑ t : Bool,∑ d : Fin (l+1),p s t d :=
    trace_ginibreFlatInverse_mul_fixed_offsets a hUnit T Finset.univ
      (fun _ _ _ _ hd ↦ (hd (Finset.mem_univ _)).elim)
  let c := K*(ε+B*r^m)
  have hc : 0≤c := mul_nonneg hK.le (add_nonneg hε (mul_nonneg hB (pow_nonneg hr.le _)))
  have hPoint (s t : Bool) (d : Fin (l+1)) : ‖p s t d‖≤c*r^(cyclicBlockDistance d 0) := by
    let n := cyclicBlockDistance d 0
    have h0 := H l hL a ha t s d 0
    change ‖G₀⁻¹ (ginibreSiteEdgeLabel t d) (ginibreSiteEdgeLabel s 0)‖≤K*ρ^n at h0
    have hPow : ρ^n=r^n*r^n := by rw [← hr₂,pow_two,mul_pow]
    unfold p
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right h0 (norm_nonneg _)).trans ?_
    by_cases hm : n≤m
    · calc
        _ ≤ (K*ρ^n)*ε := mul_le_mul_of_nonneg_left (hNear s t d hm) (by positivity)
        _ = (K*ε)*r^n*r^n := by rw [hPow]; ring
        _ ≤ (K*ε)*r^n*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr.le hr₁.le) (by positivity)
        _ ≤ _ := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hB (pow_nonneg hr.le _))) hK.le)
            (pow_nonneg hr.le _)
    · calc
        _ ≤ (K*ρ^n)*B := mul_le_mul_of_nonneg_left (hAll s t d) (by positivity)
        _ = (K*(B*r^n))*r^n := by rw [hPow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr₁.le (le_of_not_ge hm)) hB).trans
            (le_add_of_nonneg_left hε)) hK.le) (pow_nonneg hr.le _)
  have hs (s t : Bool) : ‖∑ d,p s t d‖≤c*(2*(1-r)⁻¹) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun d _ ↦ hPoint s t d).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [cyclicBlockDistance_comm _ (0:Fin (l+1))] using
        (sum_pow_cyclicBlockDistance_le (0:Fin (l+1)) hr.le hr₁)) hc
  rw [hEq]
  calc
    _ ≤ ∑ s : Bool,∑ t : Bool, c*(2*(1-r)⁻¹) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ hs s t)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
      unfold c
      ring

end NHBandPoisson
