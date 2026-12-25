module

public import NHBandPoisson.CrossoverExtensiveRadialUpdate
public import NHBandPoisson.GinibreExtensiveDeterminantBound

/-! A radial update of inverse-length size and smaller trace leaves
the extensive matrix determinant unchanged asymptotically. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped BigOperators Kronecker Matrix.Norms.L2Operator Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "P" => F×F
local notation "J[" l "]" => Fin (l+1)
local notation "I[" l "]" => (J[l]×P)
local notation "M" => Matrix F F ℂ
local notation "S[" l "]" => I[l]⊕I[l]
local notation "A[" l "]" => Matrix S[l] S[l] ℂ
local notation "HS" => ginibreComplexFrobeniusSq

theorem sum_norm_crossoverExtensiveRadialUpdate_le {l : ℕ}
    (D : J[l]→M) {b : ℝ} (hb : 0≤b) (h : ∀ i,‖D i‖≤b) :
    (∑ j,∑ i,‖crossoverExtensiveRadialUpdate D i j‖)≤(l+1:ℝ)*(Fintype.card P:ℝ)^2*b := by
  have hE := crossoverExtensiveRadialUpdate_entry_le D hb h
  calc
    _ ≤ ∑ j : S[l],∑ i : S[l],match i,j with
        | .inl i,.inl j => if i.1=j.1 then b else 0
        | _,_ => 0 := by
      apply Finset.sum_le_sum
      rintro (j|j) _
      all_goals apply Finset.sum_le_sum; rintro (i|i) _
      · by_cases hh : i.1=j.1
        · simpa only [hh,ite_true] using hE (.inl i) (.inl j)
        · change ‖ginibreRingCausalSpatialBlock (crossoverFrameDiagonal (fun i ↦ (1:M) ⊗ₖ D i))
            i.1 j.1 i.2 j.2‖≤_
          simp [crossoverFrameDiagonal_spatialBlock,hh]
      · simp [crossoverExtensiveRadialUpdate]
      · simp [crossoverExtensiveRadialUpdate]
      · simp [crossoverExtensiveRadialUpdate]
    _ = _ := by
      simp only [Fintype.sum_sum_type,Finset.sum_const_zero,zero_add,add_zero]
      rw [sum_crossoverPhysical_sameSite]
      simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one]

set_option maxHeartbeats 5200000 in
theorem tendsto_det_crossoverExtensiveRadialUpdate_ratio
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (a : ℕ→ℂ) {δ B : ℝ}
    (hδ : 0<δ) (ha : ∀ n,δ≤1-‖a n‖^2) (hB : 0≤B)
    (G : ∀ n,A[l n]) (D : ∀ n,J[l n]→M)
    (η : ℕ→ℝ) (hη : Tendsto η atTop (𝓝 0)) :
    let F₀ n := ginibreRingGaugedAugmentedFlat (l n) (k+1) (a n)
    (∀ᶠ n in atTop,IsUnit (G n).det ∧ ‖(G n)⁻¹‖≤B) →
    Tendsto (fun n ↦ ‖(G n)⁻¹-(F₀ n)⁻¹‖) atTop (𝓝 0) →
    (∀ᶠ n in atTop,∀ i,‖D n i‖≤B/(l n+1:ℝ) ∧ ‖(D n i).trace‖≤η n/(l n+1:ℝ)) →
    Tendsto (fun n ↦ (G n+crossoverExtensiveRadialUpdate (D n)).det/(G n).det) atTop (𝓝 1) := by
  intro F₀ hG hFreeze hD
  let L n := (l n+1:ℝ)
  let R n := crossoverExtensiveRadialUpdate (D n)
  let E n := (G n)⁻¹*R n
  let b := (Fintype.card P:ℝ)^2
  let K := (2+(2/3)*δ⁻¹)^2*(δ⁻¹+9/2)
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun n ↦ le_add_of_nonneg_right zero_le_one)
    (tendsto_natCast_atTop_atTop.comp hl)
  have hL₀ (n : ℕ) : 0<L n := by unfold L; positivity
  have hDnorm : ∀ᶠ n in atTop,HS (E n)≤B^4*b*(L n)⁻¹ := by
    filter_upwards [hG,hD] with n hn hd
    have hb : 0≤B/L n := div_nonneg hB (hL₀ n).le
    calc
      _ ≤ ‖(G n)⁻¹‖^2*HS (R n) := ginibreComplexFrobeniusSq_mul_le _ _
      _ ≤ B^2*(L n*b*(B/L n)^2) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hn.2 2)
          (ginibreComplexFrobeniusSq_crossoverExtensiveRadialUpdate_le (D n) hb (fun i ↦ (hd i).1))
          (ginibreComplexFrobeniusSq_nonneg _) (sq_nonneg _)
      _ = _ := by field_simp [(hL₀ n).ne']
  have hHS : Tendsto (fun n ↦ HS (E n)) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun _ ↦ ginibreComplexFrobeniusSq_nonneg _) hDnorm
    simpa only [mul_zero,Function.comp_apply] using (tendsto_inv_atTop_zero.comp hL).const_mul (B^4*b)
  have hTRflat : Tendsto (fun n ↦ ((F₀ n)⁻¹*R n).trace) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h := hη.const_mul ((k+1:ℝ)*K)
    rw [mul_zero] at h
    apply squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ h
    filter_upwards [hD] with n hn
    rw [trace_crossoverExtensiveRadialUpdate_flat (a n) (D n),norm_mul,
      show ‖(k+1:ℂ)‖=(k+1:ℝ) by
        rw [← Nat.cast_succ,Complex.norm_natCast,Nat.cast_succ]]
    have hK : 0≤K := by unfold K; positivity
    have hC (i : J[l n]) :
        ‖(ginibreFlatAugmentedSiteEdge (l n+1) (a n))⁻¹ (.inl i) (.inl i)‖≤K :=
      (norm_entry_le_ginibreL2OperatorNorm _ _ _).trans
        (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le (l n) (a n) hδ (ha n)).2
    have hS : ‖∑ i : J[l n],(ginibreFlatAugmentedSiteEdge (l n+1) (a n))⁻¹ (.inl i) (.inl i)*(D n i).trace‖≤
        K*η n := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _i : J[l n],K*(η n/L n) := Finset.sum_le_sum fun i _ ↦ by
          rw [norm_mul]
          exact mul_le_mul (hC i) (hn i).2 (norm_nonneg _) hK
        _ = _ := by
          simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
          change L n*(K*(η n/L n))=_
          field_simp [(hL₀ n).ne']
    exact (mul_le_mul_of_nonneg_left hS (by positivity)).trans_eq (by ring)
  have hTRerr : Tendsto (fun n ↦ (((G n)⁻¹-(F₀ n)⁻¹)*R n).trace) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h := hFreeze.mul_const (b*B)
    rw [zero_mul] at h
    apply squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ h
    filter_upwards [hD] with n hn
    refine (norm_trace_mul_le_ginibreEntrySum _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (sum_norm_crossoverExtensiveRadialUpdate_le (D n) (div_nonneg hB (hL₀ n).le)
      (fun i ↦ (hn i).1)).trans_eq ?_
    change L n*b*(B/L n)=b*B
    field_simp [(hL₀ n).ne']
  have hTR : Tendsto (fun n ↦ (E n).trace) atTop (𝓝 0) := by
    simpa only [Matrix.sub_mul,Matrix.trace_sub,sub_add_cancel,zero_add,E] using hTRerr.add hTRflat
  have hDet : Tendsto (fun n ↦ (1+E n).det) atTop (𝓝 1) := by
    refine tendsto_det_crossoverMesh_of_HS_trace (C:=1) (H:=1) E (fun n ↦ (0:A[l n]))
      (hHS.eventually_le_const zero_lt_one) (.of_forall fun n ↦ by simp [ginibreComplexFrobeniusSq])
      ?_ (by simpa only [sub_zero] using hHS) (by simpa only [sub_zero] using hTR) ?_
    · filter_upwards [hTR.norm.eventually_le_const (by norm_num : ‖(0:ℂ)‖<1)] with n hn
      exact (Complex.re_le_norm _).trans hn
    · simpa only [add_zero,Matrix.det_one] using (tendsto_const_nhds (x:=1) (f:=atTop))
  apply hDet.congr'
  filter_upwards [hG] with n hn
  have h : G n*(1+E n)=G n+R n := by
    simp only [E,Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hn.1,Matrix.one_mul]
  rw [← h,Matrix.det_mul,mul_comm, mul_div_cancel_right₀ _ hn.1.ne_zero]

end NHBandPoisson
