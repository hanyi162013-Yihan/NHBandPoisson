module

public import NHBandPoisson.WeightedBulkCorrelations

/-! A bound on the total weighted correlations gives simultaneous
exponential envelopes centered anywhere in a maximizing block. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem exists_coordinate_ge_inv_card_in_maxBlock (hW : 0<W) (hℓ : 0<ℓ)
    {v : BandVector W ℓ} (hv : totalMass v=1) (b : Fin ℓ)
    (hMax : ∀ k,blockMass v k≤blockMass v b) :
    ∃ a : Fin W, 1/((W*ℓ:ℕ):ℝ)≤‖v (b,a)‖ := by
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin W))
    (fun j ↦ ‖v (b,j)‖^2) ⟨⟨0,hW⟩,Finset.mem_univ _⟩
  have hb : blockMass v b≤(W:ℝ)*‖v (b,a)‖^2 := by
    unfold blockMass
    exact (Finset.sum_le_sum fun j _ ↦ ha j (Finset.mem_univ _)).trans_eq (by simp [nsmul_eq_mul])
  have htot : totalMass v≤(ℓ:ℝ)*blockMass v b := by
    unfold totalMass
    exact (Finset.sum_le_sum fun j _ ↦ hMax j).trans_eq (by simp [nsmul_eq_mul])
  have hn : ‖v (b,a)‖≤1 := by
    have h := norm_sq_le_totalMass v (b,a)
    rw [hv] at h
    nlinarith [norm_nonneg (v (b,a))]
  have hsq : ‖v (b,a)‖^2≤‖v (b,a)‖ := by
    nlinarith [mul_nonneg (norm_nonneg (v (b,a))) (sub_nonneg.mpr hn)]
  refine ⟨a,(div_le_iff₀ (by positivity : 0<((W*ℓ:ℕ):ℝ))).mpr ?_⟩
  calc
    1 = totalMass v := hv.symm
    _ ≤ (ℓ:ℝ)*blockMass v b := htot
    _ ≤ (ℓ:ℝ)*((W:ℝ)*‖v (b,a)‖^2) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ (ℓ:ℝ)*((W:ℝ)*‖v (b,a)‖) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)
    _ = _ := by push_cast; ring

set_option maxHeartbeats 1450000 in
theorem eigenvector_envelope_of_weightedBulkCorrelationSum_le (hW : 0<W) (hℓ : 0<ℓ)
    (i : Site W ℓ) (d : Site W ℓ → Site W ℓ → ℕ)
    (hTri : ∀ x y z,d x z≤d x y+d y z) (hSame : ∀ x y,x.1=y.1 → d x y≤W)
    {δ c T : ℝ} (hc : 0≤c) (hT : 0≤T) (A : BandMatrix W ℓ)
    (hSum : weightedBulkCorrelationSum i d δ c A≤ENNReal.ofReal T)
    {z : ℂ} (hz : z∈bulk δ) (hReg : (z,A)∈boxSpectralRegularSet W ℓ)
    (u v : Bool) {r s : BandVector W ℓ}
    (hr : totalMass r=1) (hs : totalMass s=1)
    (hR : RightEigenpair (eigenvectorSideMatrix u A) z r)
    (hS : RightEigenpair (eigenvectorSideMatrix v A) z s)
    (center y : Site W ℓ) (hMax : ∀ b,blockMass r b≤blockMass r center.1) :
    ‖s y‖≤T*((W*ℓ:ℕ):ℝ)*Real.exp (c/2)*Real.exp (-(c/2)*d center y/(W:ℝ)^2) := by
  obtain ⟨j,hj⟩ := (mem_roots_iff_exists_orderedEigenvalues A z).mp
    ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr hReg.2.1)
  obtain ⟨a,ha⟩ := exists_coordinate_ge_inv_card_in_maxBlock hW hℓ hr center.1 hMax
  let x : Site W ℓ := (center.1,a)
  let b : BulkCorrelationPair W ℓ := (u,v,x,y)
  let N := ((W*ℓ:ℕ):ℝ)
  let t := c/2
  let e := t*d x y/(W:ℝ)^2
  have ht : 0≤t := by unfold t; positivity
  have hN : 0<N := by unfold N; positivity
  have hWi : 1≤(W:ℝ) := by exact_mod_cast hW
  have hMi : (principalMinor (shiftedBandMatrix A z) i).det≠0 :=
    (eval_principalMinor_charpoly_ne_zero_iff A i z).mp (hReg.2.2 i)
  have hM (f : Bool) :
      (principalMinor (shiftedBandMatrix (eigenvectorSideMatrix f A) z) i).det≠0 := by
    rwa [eigenvectorSideMatrix_principalMinor_det]
  have hh₁ : weightedBulkCorrelationTerm i d δ c b A j≤
      ∑ k,weightedBulkCorrelationTerm i d δ c b A k :=
    Finset.single_le_sum (f := fun k ↦ weightedBulkCorrelationTerm i d δ c b A k)
      (fun _ _ ↦ zero_le) (Finset.mem_univ j)
  have hh₂ : (∑ k,weightedBulkCorrelationTerm i d δ c b A k)≤weightedBulkCorrelationSum i d δ c A :=
    Finset.single_le_sum (f := fun a : BulkCorrelationPair W ℓ ↦ ∑ k,weightedBulkCorrelationTerm i d δ c a A k)
      (fun _ _ ↦ zero_le) (Finset.mem_univ b)
  have hTerm := hh₁.trans (hh₂.trans hSum)
  change ENNReal.ofReal (Real.exp e)*
    (unitEigenvectorCoordinateMark i x y u v (orderedEigenvalues A j,A)*
      (bulk δ).indicator (fun _ ↦ 1) (orderedEigenvalues A j))≤ENNReal.ofReal T at hTerm
  rw [hj,indicator_of_mem hz,mul_one] at hTerm
  unfold unitEigenvectorCoordinateMark at hTerm
  change ENNReal.ofReal (Real.exp e)*
    ENNReal.ofReal (pinnedUnitMagnitude (eigenvectorSideMatrix u A) z i x*
      pinnedUnitMagnitude (eigenvectorSideMatrix v A) z i y)≤ENNReal.ofReal T at hTerm
  rw [pinnedUnitMagnitude_eq_of_unitEigenpair _ _ _ _ (hM u) hr hR,
    pinnedUnitMagnitude_eq_of_unitEigenpair _ _ _ _ (hM v) hs hS,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _)] at hTerm
  have hP : Real.exp e*(‖r x‖*‖s y‖)≤T := (ENNReal.ofReal_le_ofReal_iff hT).mp hTerm
  have hAx : 1/N≤‖r x‖ := ha
  have hScaled : ‖s y‖*(Real.exp e/N)≤T := by
    refine le_trans ?_ hP
    have H := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAx (norm_nonneg (s y))) (Real.exp_nonneg e)
    rw [one_div] at H
    rw [div_eq_mul_inv]
    exact (show ‖s y‖*(Real.exp e*N⁻¹)=Real.exp e*(N⁻¹*‖s y‖) by ring).le.trans H
  have hUnscale : ‖s y‖≤T*N*Real.exp (-e) := by
    have H := (le_div_iff₀ (by positivity : 0<Real.exp e/N)).mpr hScaled
    rw [div_div_eq_mul_div,div_eq_mul_inv,← Real.exp_neg] at H
    exact H
  have hDist : (d center y:ℝ)≤(W:ℝ)+d x y := by
    exact_mod_cast (hTri center x y).trans (add_le_add (hSame center x rfl) le_rfl)
  have hWsq : (W:ℝ)≤(W:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hWi) (Nat.cast_nonneg W : 0≤(W:ℝ))]
  have hExp : Real.exp (-e)≤Real.exp t*Real.exp (-t*d center y/(W:ℝ)^2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    unfold e
    have H := mul_le_mul_of_nonneg_left (hDist.trans (add_le_add hWsq le_rfl)) ht
    have hNum : -(t*(d x y:ℝ))≤t*(W:ℝ)^2-t*(d center y:ℝ) := by linarith only [H]
    calc
      _ = -(t*(d x y:ℝ))/(W:ℝ)^2 := by ring
      _ ≤ (t*(W:ℝ)^2-t*(d center y:ℝ))/(W:ℝ)^2 :=
        div_le_div_of_nonneg_right hNum (sq_nonneg _)
      _ = _ := by
        field_simp [Nat.cast_ne_zero.mpr hW.ne']
        ring
  exact hUnscale.trans ((mul_le_mul_of_nonneg_left hExp (mul_nonneg hT hN.le)).trans_eq (by
    unfold t N
    ring))

end NHBandPoisson
