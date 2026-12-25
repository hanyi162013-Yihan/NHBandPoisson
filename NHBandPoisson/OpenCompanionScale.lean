module

public import NHBandPoisson.OpenCompanionRegionBound
public import NHBandPoisson.OpenMarkedPairLocalAverage
public import NHBandPoisson.OpenMultipleHitsFromMarkedBounds

/-! Normalize the marked companion estimate at the scale
`R = c / sqrt(W * ℓ)`. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 1400000 in
theorem exists_openRowMarkedCompanion_regionIntegral_le_atScale {δ B : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (hB : 0≤B) :
    ∃ C>0, ∀ W ℓ : ℕ, 0<W → ∀ (i : Site W ℓ) (u : ℂ) {R r : ℝ},
      0<r → 8*r≤R → ball u (4*R)⊆bulk δ → ((W*ℓ:ℕ):ℝ)*R^2≤1 →
      (∀ w∈ball u (4*R), finiteOpenDensity W ℓ w≤ENNReal.ofReal B) →
      (∫⁻ x in ball u (2*R),
        boxRowMarkedDensity (fun p ↦ OpenAdjacent p.1.1 p.2.1) i (eigenvalueCompanionMark r) x) ≤
      ENNReal.ofReal (C*r*R*Real.log (2*((W*ℓ:ℕ):ℝ))) := by
  obtain ⟨C,hC,K,hK,h⟩ := exists_openRowMarkedCompanion_regionIntegral_le hδ hδ'
  refine ⟨C*(16*Real.pi)*(K+B/Real.log 2), by positivity,?_⟩
  intro W ℓ hW i u R r hr hrR hBulk hScale hDensity
  let m := ((W*ℓ:ℕ):ℝ)
  let L := Real.log (2*m)
  have hm : 1≤m := by
    change (1:ℝ)≤((W*ℓ:ℕ):ℝ)
    exact_mod_cast (Nat.succ_le_of_lt (Nat.mul_pos hW (Nat.zero_lt_of_lt i.1.isLt)))
  have hL : Real.log 2≤L := Real.log_le_log (by norm_num) (by linarith only [hm])
  have hL₀ : 0<L := (Real.log_pos (by norm_num : (1:ℝ)<2)).trans_le hL
  have hR : 0<R := lt_of_lt_of_le (by positivity : 0<8*r) hrR
  refine (h W ℓ hW i u hr hrR hBulk (ENNReal.ofReal B) hDensity).trans ?_
  rw [complexVolume_ball_eq_ofReal u (by positivity : 0≤4*R),← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg (W*ℓ)),← ENNReal.ofReal_mul (by positivity : 0≤m*B),
    ← ENNReal.ofReal_mul (by positivity : 0≤r*R),← ENNReal.ofReal_mul (by positivity : 0≤K*L),
    ← ENNReal.ofReal_mul (by positivity : 0≤r/R),← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hC.le]
  apply ENNReal.ofReal_le_ofReal
  change C*((r/R)*(K*L*(Real.pi*(4*R)^2))+
      r*R*(m*B*(Real.pi*(4*R)^2)))≤C*(16*Real.pi)*(K+B/Real.log 2)*r*R*L
  have hR₂ : m*R^2*B≤B := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hScale hB
  have hBL : B≤(B/Real.log 2)*L := by
    have h₂ : 0<Real.log 2 := Real.log_pos (by norm_num)
    exact ((div_mul_cancel₀ B h₂.ne').symm.le).trans
      (mul_le_mul_of_nonneg_left hL (div_nonneg hB h₂.le))
  have hAlg : C*((r/R)*(K*L*(Real.pi*(4*R)^2))+
      r*R*(m*B*(Real.pi*(4*R)^2)))=C*(16*Real.pi)*r*R*(K*L+m*R^2*B) := by
    field_simp [hR.ne']
    <;> ring
  rw [hAlg]
  calc
    _ ≤ C*(16*Real.pi)*r*R*(K*L+(B/Real.log 2)*L) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (hR₂.trans hBL)) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1300000 in
theorem exists_openRowMarkedCompanion_smallDisk_le_atScale {δ B A a : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (hB : 0≤B) (hA : 0<A) (ha : 0<a) (ha' : a≤1)
    (hPair : OpenMarkedPairLocalAverage A) :
    ∃ D>0, ∀ W ℓ : ℕ, 0<W → ∀ (i : Site W ℓ) (u : ℂ) {r : ℝ},
      let m := ((W*ℓ:ℕ):ℝ)
      let R := a/Real.sqrt m
      0<r → 8*r≤R → ball u (4*R)⊆bulk δ →
      (∀ w∈ball u (4*R), finiteOpenDensity W ℓ w≤ENNReal.ofReal B) →
      (∫⁻ x in ball u r,
        boxRowMarkedDensity (fun p ↦ OpenAdjacent p.1.1 p.2.1) i (eigenvalueCompanionMark r) x) ≤
      ENNReal.ofReal (D*(Real.pi*r^2)*(r*Real.sqrt m*Real.log (2*m))) := by
  obtain ⟨C,hC,hUse⟩ := exists_openRowMarkedCompanion_regionIntegral_le_atScale hδ hδ' hB
  refine ⟨A*C/a,by positivity,?_⟩
  intro W ℓ hW i u r m R hr hrR hBulk hDensity
  have hm : 0<m := by
    change (0:ℝ)<((W*ℓ:ℕ):ℝ)
    exact_mod_cast Nat.mul_pos hW (Nat.zero_lt_of_lt i.1.isLt)
  have hs : 0<Real.sqrt m := Real.sqrt_pos.mpr hm
  have hR : 0<R := div_pos ha hs
  have hScale : m*R^2≤1 := by
    have e : m*R^2=a^2 := by
      dsimp [R]
      rw [div_pow,Real.sq_sqrt hm.le]
      field_simp [hm.ne']
    rw [e]
    nlinarith only [sq_nonneg (1-a),mul_nonneg ha.le (sub_nonneg.mpr ha'),ha']
  have hScale' : m*R^2≤4 := hScale.trans (by norm_num)
  have hrr : r≤R := (by linarith only [hr] : r≤8*r).trans hrR
  have hL : 0≤Real.log (2*m) := by
    have hm₁ : 1≤m := by
      change (1:ℝ)≤((W*ℓ:ℕ):ℝ)
      exact_mod_cast (Nat.succ_le_of_lt (Nat.mul_pos hW (Nat.zero_lt_of_lt i.1.isLt)))
    exact Real.log_nonneg (by linarith only [hm₁])
  refine (lintegral_openRowMarkedCompanion_smallDisk_le_of_pairAverage hPair hW i u hR hrr hScale').trans ?_
  refine (mul_le_mul_of_nonneg_left (hUse W ℓ hW i u hr hrR hBulk hScale hDensity) zero_le).trans_eq ?_
  rw [complexVolume_ball_eq_ofReal u hr.le,← ENNReal.ofReal_mul (by positivity : 0≤A/R^2),
    ← ENNReal.ofReal_mul (by positivity : 0≤A/R^2*(Real.pi*r^2))]
  congr 1
  dsimp [R]
  field_simp [ha.ne',hs.ne']
  <;> ring

end NHBandPoisson
