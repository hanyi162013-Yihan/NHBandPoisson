module

public import NHBandPoisson.GinibreCyclicChartInverseMap
public import NHBandPoisson.GinibreGeometricMemoryMoments

/-! The two deterministic microscopic-source errors are both bounded
by the square root of L/W times one plus the normalized heat energy. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

set_option maxHeartbeats 1900000 in
theorem ginibreMicroscopicSourceEnergyEnvelope_le {I : Type*} [Fintype I] [Nonempty I]
    (prev : I ≃ I) {b D m A W τ : ℝ} (hb : 0≤b) (hb₁ : b<1)
    (hD : 0≤D) (hm : 0≤m) (hA : 0<A) (hW : 0<W) (hτ : 0<τ) (hτA : τ≤A/W)
    (x z e : I → ℝ) (hx : ∀ i, 0≤x i) (hz : ∀ i, 0≤z i) (he : ∀ i, 0≤e i)
    (hMem : ∀ i, x i≤D*ginibreGeometricMemory prev b z i)
    (hZ : ∀ i, z i≤m*Real.sqrt (e i)) :
    let L : ℝ := Fintype.card I
    let Q := (∑ i, e i)/(L*τ)
    let K := (D/(1-b))*m
    (W/(Real.sqrt (W*L)))*(∑ i, (x i)^2)+L⁻¹*(∑ i, x i)≤
      (K^2*A+K*Real.sqrt A)*Real.sqrt (L/W)*(1+Q) := by
  intro L Q K
  have hL : 0<L := by unfold L; exact_mod_cast Fintype.card_pos
  have hL₁ : 1≤L := by unfold L; exact_mod_cast Fintype.card_pos
  have hK : 0≤K := by unfold K; positivity
  have hQ : 0≤Q := div_nonneg (Finset.sum_nonneg (fun i _ ↦ he i)) (mul_nonneg hL.le hτ.le)
  have h₂ := (sum_pow_ginibreGeometricMemory_bounds prev hb hb₁ hD x z hx hz hMem).1
  have hZ₂ : (∑ i, (z i)^2)≤m^2*(∑ i, e i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h := pow_le_pow_left₀ (hz i) (hZ i) 2
    rwa [mul_pow,Real.sq_sqrt (he i)] at h
  have hX₂ : (∑ i, (x i)^2)≤K^2*(∑ i, e i) := by
    refine h₂.trans ((mul_le_mul_of_nonneg_left hZ₂ (sq_nonneg _)).trans_eq ?_)
    unfold K
    ring
  have hU : (∑ i, x i)^2≤L*(∑ i, (x i)^2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I ↦ (1:ℝ)) x
    simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,L] using h
  have hE₀ : (∑ i, e i)=L*τ*Q := by
    unfold Q
    field_simp
  have hAτ : W*τ≤A := by
    rw [mul_comm]
    exact (le_div_iff₀ hW).mp hτA
  have hC₁ : W/(Real.sqrt (W*L))*(L*τ)=Real.sqrt (L/W)*(W*τ) := by
    rw [Real.sqrt_div hL.le,Real.sqrt_mul hW.le]
    have hW₂ := Real.sq_sqrt hW.le
    have hL₂ := Real.sq_sqrt hL.le
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hW),ne_of_gt (Real.sqrt_pos.mpr hL)]
    nlinarith only [hL₂]
  have hTerm₁ : (W/(Real.sqrt (W*L)))*(∑ i, (x i)^2)≤K^2*A*Real.sqrt (L/W)*Q := by
    calc
      _ ≤ (W/(Real.sqrt (W*L)))*(K^2*(∑ i, e i)) :=
        mul_le_mul_of_nonneg_left hX₂ (by positivity)
      _ = K^2*((W/Real.sqrt (W*L))*(L*τ))*Q := by rw [hE₀]; ring
      _ = K^2*(W*τ)*Real.sqrt (L/W)*Q := by rw [hC₁]; ring
      _ ≤ _ := by gcongr
  have hLavg : L⁻¹*(∑ i, x i)≤K*Real.sqrt τ*Real.sqrt Q := by
    have hsq : (∑ i, x i)^2≤(L*(K*(Real.sqrt τ*Real.sqrt Q)))^2 := by
      refine hU.trans ((mul_le_mul_of_nonneg_left hX₂ hL.le).trans_eq ?_)
      rw [hE₀]
      simp only [mul_pow,Real.sq_sqrt hτ.le,Real.sq_sqrt hQ]
      ring
    have h' := (sq_le_sq₀ (Finset.sum_nonneg (fun i _ ↦ hx i)) (by positivity)).mp hsq
    refine (mul_le_mul_of_nonneg_left h' (inv_nonneg.mpr hL.le)).trans_eq ?_
    rw [← mul_assoc,inv_mul_cancel₀ hL.ne',one_mul]
    ring
  have hτL : τ≤A*(L/W) := by
    refine hτA.trans ?_
    calc
      _ = A*(1/W) := div_eq_mul_one_div _ _
      _ ≤ _ := by gcongr
  have hS : Real.sqrt τ≤Real.sqrt A*Real.sqrt (L/W) := by
    rw [← Real.sqrt_mul hA.le]
    exact Real.sqrt_le_sqrt hτL
  have hQ₁ : Real.sqrt Q≤1+Q := by
    have h := Real.sq_sqrt hQ
    nlinarith [sq_nonneg (Real.sqrt Q-1)]
  have hTerm₂ : L⁻¹*(∑ i, x i)≤K*Real.sqrt A*Real.sqrt (L/W)*(1+Q) := by
    refine hLavg.trans ?_
    calc
      _ = K*(Real.sqrt τ*Real.sqrt Q) := by ring
      _ ≤ K*((Real.sqrt A*Real.sqrt (L/W))*(1+Q)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hS hQ₁ (Real.sqrt_nonneg _) (by positivity)) hK
      _ = _ := by ring
  have hTerm₁' : (W/(Real.sqrt (W*L)))*(∑ i, (x i)^2)≤K^2*A*Real.sqrt (L/W)*(1+Q) :=
    hTerm₁.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))
  exact (add_le_add hTerm₁' hTerm₂).trans_eq (by ring)

end NHBandPoisson
