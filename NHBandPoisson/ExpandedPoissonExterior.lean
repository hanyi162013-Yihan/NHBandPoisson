module

public import NHBandPoisson.PoissonDirectionOpenShare

/-! Extension of the exterior shift estimate to all sufficiently long
paths. When the width exceeds the number of blocks, reflection puts each
marked row in the region of validity of the short-path branch estimate. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace NHBandPoisson.ExpandedPoisson

variable {W n : ℕ} {δ : ℝ}

theorem share_reflection (hW : 0 < W) (z : ℂ) (r : Fin n) (a : Fin W) :
    (∫⁻ X, ENNReal.ofReal (W*probeMatrixShare (r,a) z X) ∂openMatrixLaw W n) =
      ∫⁻ X, ENNReal.ofReal (W*probeMatrixShare (r.rev,a) z X) ∂openMatrixLaw W n := by
  have h (i : Site W n) : Measurable (fun X ↦ W*probeMatrixShare i z X) :=
    (measurable_probeMatrixShare i z).const_mul _
  have h₀ (i : Site W n) (X) : 0 ≤ W*probeMatrixShare i z X :=
    mul_nonneg (Nat.cast_nonneg _) (growingDensityPinShare_pinned_mem_Ioc _ _ _).1.le
  rw [lintegral_eq_lintegral_meas_lt _ (ae_of_all _ (h₀ (r,a))) (h _).aemeasurable,
    lintegral_eq_lintegral_meas_lt _ (ae_of_all _ (h₀ (r.rev,a))) (h _).aemeasurable]
  exact lintegral_congr fun t ↦ direction_open_share_relabel hW z (r,a)
    Fin.revPerm (Equiv.refl _) (directionReverse_law _ _).map_eq t

theorem exterior_shift_short (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ C>0, ∃ N : ℕ, ∀ W n : ℕ, 0<W → N≤n → n≤W^2 → ∀ z∈bulk δ, ∀ i : Site W n,
      (∫⁻ p, ENNReal.ofReal (probeOpenShift i z p) ∂probeExteriorLaw i) ≤ ENNReal.ofReal C := by
  obtain ⟨d,C,hC,h⟩ := eventually_probeMatrixShare_mean hδ hδ'
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  refine ⟨3*C,by positivity,(K+2)^2+4*d+8,?_⟩
  intro W n hW hn hsize z hz i
  have hw : K+2 ≤ W := by
    by_contra! hlt
    have := Nat.pow_le_pow_left hlt.le 2
    omega
  obtain ⟨k,rfl⟩ : ∃ k, W=k+2 := ⟨W-2,by omega⟩
  obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
  have hm : (m:ℝ) ≤ ((k:ℝ)+2)^2 := by exact_mod_cast (show m ≤ (k+2)^2 by omega)
  have hr (r : Fin (m+1)) (h : r.val + 2*d + 3 ≤ m) :
      (∫⁻ X, ENNReal.ofReal ((k+2:ℕ)*probeMatrixShare (r,0) z X) ∂openMatrixLaw (k+2) (m+1))
        ≤ ENNReal.ofReal C := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using hK k (by omega) r h hm z hz
  obtain ⟨r,a⟩ := i
  refine (probeOpenShift_row_le hW (r,a) hδ hz).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3),probeMatrixShare_mean_eq hW z r a 0]
  apply mul_le_mul_right
  by_cases hb : r.val + 2*d + 3 ≤ m
  · exact hr r hb
  rw [share_reflection hW]
  exact hr r.rev (by simp only [Fin.val_rev]; omega)

/-- A single length threshold suffices for all widths. -/
theorem exterior_shift (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ c>0, ∃ C>0, ∀ᶠ n : ℕ in atTop, ∀ W : ℕ, 0<W → Real.log (2*n) ≤ c*W →
      ∀ z∈bulk δ, ∀ i : Site W n,
      (∫⁻ p, ENNReal.ofReal (probeOpenShift i z p) ∂probeExteriorLaw i) ≤ ENNReal.ofReal C := by
  obtain ⟨c,hc,C,hC,h⟩ := direction_open_shift_exterior hδ hδ'
  obtain ⟨D,hD,N,hN⟩ := exterior_shift_short hδ hδ'
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  refine ⟨c,hc,max C D,lt_max_of_lt_left hC,?_⟩
  have hs : Tendsto (fun n : ℕ ↦ Real.log (2*n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop
      (by norm_num : (0:ℝ)<2))
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop N,
    hs.eventually (eventually_ge_atTop (c*K))] with n hn hn' hk
  intro W hW hsize z hz i
  by_cases hw : W ≤ n
  · have hkw : K ≤ W := by exact_mod_cast (mul_le_mul_iff_right₀ hc).mp (hk.trans hsize)
    have hp : (0:ℝ)<n := by exact_mod_cast hn
    have hl : (n:ℝ) ≤ Real.exp (c*W) :=
      (show (n:ℝ) ≤ 2*n by linarith).trans ((Real.log_le_iff_le_exp (by positivity)).mp hsize)
    exact (hK W hkw n hw hl z hz i).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · have hr : n ≤ W^2 := (le_of_not_ge hw).trans (Nat.le_self_pow (by decide : 2≠0) _)
    exact (hN W n hW hn' hr z hz i).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))

end NHBandPoisson.ExpandedPoisson
