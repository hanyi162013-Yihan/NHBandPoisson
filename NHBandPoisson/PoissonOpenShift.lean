module

public import NHBandPoisson.PoissonShiftShareSymmetry

/-! Appendix C.1. The shift is W times the pinned share times a tilt
bounded by three in the bulk. A bounded number of omitted blocks
contributes O(W/n) to the normalized sum. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace NHBandPoisson

variable {W n : ℕ}

theorem probeOpenShift_le_share (hW : 0 < W) (i : Site W n)
    {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ∈ bulk δ) (p : probeOpenExterior i) :
    probeOpenShift i z p ≤ 3 * (W * probeMatrixShare i z (probeOpenBase i p)) := by
  have he := growingDensityPinTilt_mul_share_eq hW z i p
  have ht := (growingDensityPinTilt_pinned_mem_Icc (probeOpenBase i p) z i).2
  have hz' : ‖z‖ ^ 2 ≤ 1 - δ := hz
  have hu := (growingDensityPinShare_pinned_mem_Ioc (probeOpenBase i p) z i).1
  have he' : probeOpenShift i z p = (W:ℝ) *
      growingDensityPinTilt z (pinnedRowCandidate (probeOpenBase i p) z i) i *
        probeMatrixShare i z (probeOpenBase i p) := by
    rw [probeOpenShift,probeShiftCost,probeGaussianScale_sq]
    exact he.symm
  rw [he',mul_left_comm (3:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hu.le) (by positivity)

theorem probeOpenShift_row_le (hW : 0 < W) (i : Site W n)
    {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ∈ bulk δ) :
    (∫⁻ p, ENNReal.ofReal (probeOpenShift i z p) ∂probeExteriorLaw i) ≤
      ENNReal.ofReal 3 *
        ∫⁻ A, ENNReal.ofReal (W * probeMatrixShare i z A) ∂openMatrixLaw W n := by
  rw [probeMatrixShare_mean_exterior,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun p ↦ (ENNReal.ofReal_le_ofReal
    (probeOpenShift_le_share hW i hδ hz p)).trans_eq (ENNReal.ofReal_mul (by norm_num))

private theorem probeEnd_card (W n D : ℕ) :
    (Finset.univ.filter (fun i : Site W n ↦ n ≤ i.1.val + D)).card ≤ D*W := by
  let S := Finset.univ.filter (fun i : Site W n ↦ n ≤ i.1.val + D)
  let f (i : S) : Fin D × Fin W :=
    (⟨n-1-i.val.1.val,by have := (Finset.mem_filter.mp i.property).2; omega⟩,i.val.2)
  have hf : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      have h := congrArg (fun p : Fin D × Fin W ↦ p.1.val) he
      simp only [f] at h
      omega
    · exact congrArg (fun p : Fin D × Fin W ↦ p.2) he
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] using
    Fintype.card_le_of_injective f hf

theorem probeShiftSum_le (hW : 0 < W) (hn : W ≤ n) (D : ℕ)
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C) {z : ℂ} (hz : z ∈ bulk δ)
    (h : ∀ i : Site W n, i.1.val + D < n →
      (∫⁻ A, ENNReal.ofReal (W * probeMatrixShare i z A) ∂openMatrixLaw W n) ≤ ENNReal.ofReal C) :
    probeShiftSum W n z ≤ ENNReal.ofReal ((3*C + 3*D) * ((W*n:ℕ):ℝ)) := by
  let S := Finset.univ.filter (fun i : Site W n ↦ n ≤ i.1.val + D)
  have hrow (i : Site W n) :
      (∫⁻ p, ENNReal.ofReal (probeOpenShift i z p) ∂probeExteriorLaw i) ≤
        ENNReal.ofReal (3*C) + if n ≤ i.1.val + D then ENNReal.ofReal (3*W) else 0 := by
    split_ifs with hi
    · apply le_add_left
      refine le_trans (b := ∫⁻ _p, ENNReal.ofReal (3*W) ∂probeExteriorLaw i) ?_
        (by rw [lintegral_const,measure_univ,mul_one])
      refine lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal
        ((probeOpenShift_le_share hW i hδ hz p).trans ?_)
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
        (growingDensityPinShare_pinned_mem_Ioc (probeOpenBase i p) z i).2) (by norm_num)
    · rw [add_zero,ENNReal.ofReal_mul (by norm_num)]
      exact (probeOpenShift_row_le hW i hδ hz).trans (mul_le_mul_right (h i (by omega)) _)
  refine (Finset.sum_le_sum fun i _ ↦ hrow i).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul,Finset.card_univ,card_site,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hcard : (S.card:ℝ) ≤ (D:ℝ)*W := by exact_mod_cast probeEnd_card W n D
  have hw' : (W:ℝ) ≤ n := by exact_mod_cast hn
  rw [Nat.cast_mul]
  change _ + (S.card:ℝ) * _ ≤ _
  linarith only [mul_le_mul_of_nonneg_right hcard (by positivity : (0:ℝ) ≤ W),
    mul_le_mul_of_nonneg_left hw' (by positivity : 0 ≤ (D:ℝ)*W)]

theorem poissonOpenShiftBound : PoissonOpenShiftBound := by
  intro δ hδ hδ'
  obtain ⟨d,C,hC,h⟩ := eventually_probeMatrixShare_mean hδ hδ'.le
  obtain ⟨K,hK⟩ := eventually_atTop.1 h
  refine ⟨3*C + 3*((2*d+3:ℕ):ℝ),by positivity,K+2,?_⟩
  intro W n hw hW hn hn' z hz
  refine probeShiftSum_le hW hn (2*d+3) hδ hC hz ?_
  obtain ⟨k,rfl⟩ : ∃ k, W = k+2 := ⟨W-2,by omega⟩
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  rintro ⟨r,j⟩ hr
  have hm : (m:ℝ) ≤ ((k:ℝ)+2)^2 := by
    exact_mod_cast (show m ≤ (k+2)^2 by omega)
  rw [probeMatrixShare_mean_eq hW z r j 0]
  simpa only [Nat.cast_add,Nat.cast_ofNat] using hK k (by omega) r (by simpa only [Nat.add_assoc,Nat.lt_succ_iff] using hr) hm z hz

end NHBandPoisson

