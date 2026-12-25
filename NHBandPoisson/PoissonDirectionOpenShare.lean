module

public import NHBandPoisson.PoissonDirectionOpenMax
public import NHBandPoisson.PoissonOpenShift

/-! Appendix C.1, the second estimate of (C.2). Reflection of the
deleted-row kernel gives uniform tails for the missing share at all
sites, including both end blocks. Integrating gives a uniform bound
for the exterior mean of q divided by the row variance. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology Matrix

namespace NHBandPoisson

variable {W n : ℕ}

/-- A block permutation and a coordinate permutation act together on
the pinned row. The share is unchanged after relabeling. -/
theorem direction_open_share_relabel (hW : 0<W) (z : ℂ) (i : Site W n)
    (ρ : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin W))
    (hL : let τ := Equiv.prodCongr ρ σ
          (openMatrixLaw W n).map (fun A ↦ A.submatrix τ τ)=openMatrixLaw W n)
    (t : ℝ) :
    openMatrixLaw W n {A | t < W*probeMatrixShare i z A} =
      openMatrixLaw W n {A | t < W*probeMatrixShare (ρ i.1,σ i.2) z A} := by
  let τ := Equiv.prodCongr ρ σ
  let T (A : BandMatrix W n) := A.submatrix τ τ
  have hT : Measurable T := (continuous_id.matrix_submatrix τ τ).measurable
  change (openMatrixLaw W n).map T=openMatrixLaw W n at hL
  have h := ae_openShiftedPrincipalMinor_ne_zero hW z i
  rw [← hL] at h
  nth_rw 1 [← hL]
  rw [Measure.map_apply hT (measurableSet_lt measurable_const
    ((measurable_probeMatrixShare i z).const_mul _))]
  apply measure_congr
  filter_upwards [ae_openShiftedPrincipalMinor_ne_zero hW z (τ i),ae_of_ae_map hT.aemeasurable h]
    with A ha hb
  let v := pinnedRowCandidate A z (τ i)
  have he : v ∘ τ=pinnedRowCandidate (T A) z i := by
    refine eq_pinnedRowCandidate_of_retainedEquations _ _ _ hb _ (pinnedRowCandidate_at_pin _ _ _) ?_
    intro l hl
    have hne := τ.injective.ne hl
    rw [show T A=A.submatrix τ τ from rfl,shiftedBandMatrix_submatrix_perm]
    have hrow : ((shiftedBandMatrix A z).submatrix τ τ *ᵥ (v ∘ τ)) l =
        (shiftedBandMatrix A z *ᵥ v) (τ l) :=
      Equiv.sum_comp τ (fun k ↦ shiftedBandMatrix A z (τ l) k * v k)
    rw [hrow]
    unfold v
    rw [shiftedBandMatrix_mulVec_pinnedRowCandidate _ _ _ ha]
    simp [hne]
  have hm : blockMass (v ∘ τ) i.1=blockMass v (ρ i.1) :=
    Equiv.sum_comp σ (fun j ↦ ‖v (ρ i.1,j)‖^2)
  have hs : probeMatrixShare i z (T A)=probeMatrixShare (ρ i.1,σ i.2) z A := by
    unfold probeMatrixShare growingDensityPinShare
    rw [← he,hm]
    rfl
  simp only [mem_preimage,mem_ofPred_eq,hs]

/-- Uniform exponential tail for Wu, without an exception for rows in
the outermost blocks. -/
theorem direction_open_share_tail {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ b>0, ∃ C>0, ∃ a>0, ∀ᶠ W : ℕ in atTop,
      ∀ n : ℕ, W≤n → (n:ℝ)≤Real.exp (b*W) → ∀ z∈bulk δ, ∀ i : Site W n, ∀ t : ℝ,
      openMatrixLaw W n {A | t < W*probeMatrixShare i z A} ≤
        ENNReal.ofReal (C*Real.exp (-a*t)) := by
  obtain ⟨d,c,α,W₀,hc,hα,_,h⟩ := exists_probeShare_branch_tail hδ hδ'
  obtain ⟨b,hb,hbW⟩ := direction_open_two_rates hα hc hα zero_lt_one
  refine ⟨b,hb,4*(1+16/c)^2,by positivity,c/8,by positivity,?_⟩
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [eventually_ge_atTop (4*d+8),ht.eventually (eventually_ge_atTop W₀),
    ht.eventually (eventually_ge_atTop (12/δ)),ht.eventually hbW]
    with W hW hw hw' hr n hn hn' z hz i t
  obtain ⟨k,rfl⟩ : ∃ k,W=k+2 := ⟨W-2,by omega⟩
  obtain ⟨m,rfl⟩ : ∃ m,n=m+1 := ⟨n-1,by omega⟩
  have hq : ‖z‖^2 ∈ Icc 0 (1-δ) := ⟨sq_nonneg _,hz⟩
  have hm := (hr m ((Nat.cast_le.mpr (Nat.le_succ m)).trans hn')).1
  have he : ((k+2:ℕ):ℝ)=(k:ℝ)+2 := by push_cast; rfl
  rw [he] at hm hw hw'
  have hwid : 12≤δ*((k:ℝ)+2) := by rw [mul_comm]; exact (div_le_iff₀ hδ).mp hw'
  have hs (r : Fin (m+1)) (hr : r.val+2*d+3≤m) :
      openMatrixLaw (k+2) (m+1) {A | t < (k+2:ℕ)*probeMatrixShare (r,0) z A} ≤
        ENNReal.ofReal (4*(1+16/c)^2*Real.exp (-(c/8)*t)) := by
    let w := (k:ℝ)+2
    have hp : 0<w := by unfold w; positivity
    have hu := probeMatrixShare_tail_of_branches k z r hδ hq hwid (h r hr z hq k hw hm (t/w))
    have hevent : {A | t/w < probeMatrixShare ((r,0) : Site (k+2) (m+1)) z A} =
        {A | t < (k+2:ℕ)*probeMatrixShare (r,0) z A} := by
      ext A
      rw [mem_ofPred_eq,mem_ofPred_eq,div_lt_iff₀ hp,mul_comm,he]
    rw [← hevent]
    refine hu.trans_eq ?_
    rw [show (k:ℝ)+2=w from rfl,mul_div_cancel₀ t hp.ne',show -c*t/8=-(c/8)*t by ring]
  have hwk : 0<k+2 := by omega
  rw [direction_open_share_relabel hwk z i (Equiv.refl _) (Equiv.swap i.2 0)
    (openMatrixLaw_map_blockCoordinatePermutation _) t,Equiv.swap_apply_left]
  by_cases hi : i.1.val+2*d+3≤m
  · exact hs _ hi
  rw [direction_open_share_relabel hwk z _ Fin.revPerm (Equiv.refl _)
    (directionReverse_law _ _).map_eq t]
  exact hs i.1.rev (by simp only [Fin.val_rev]; omega)

theorem direction_open_shift_exterior {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ b>0, ∃ C>0, ∀ᶠ W : ℕ in atTop,
      ∀ n : ℕ, W≤n → (n:ℝ)≤Real.exp (b*W) → ∀ z∈bulk δ, ∀ i : Site W n,
      (∫⁻ p, ENNReal.ofReal (probeOpenShift i z p) ∂probeExteriorLaw i)≤ENNReal.ofReal C := by
  obtain ⟨b,hb,C,hC,a,ha,h⟩ := direction_open_share_tail hδ hδ'
  have ha' := neg_lt_zero.mpr ha
  have hi : IntegrableOn (fun t : ℝ ↦ C*Real.exp (-a*t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi ha' 0).const_mul _
  refine ⟨b,hb,3*(C*(-1 / -a)),
    mul_pos (by norm_num) (mul_pos hC (div_pos_of_neg_of_neg (by norm_num) ha')),?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with W h hw n hn hn' z hz i
  refine (probeOpenShift_row_le hw i hδ hz).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3)]
  apply mul_le_mul_right
  have hY : Measurable (fun A ↦ W*probeMatrixShare i z A) :=
    (measurable_probeMatrixShare i z).const_mul _
  have hY₀ (A) : 0≤W*probeMatrixShare i z A :=
    mul_nonneg (Nat.cast_nonneg _) (growingDensityPinShare_pinned_mem_Ioc _ _ _).1.le
  rw [lintegral_eq_lintegral_meas_lt _ (ae_of_all _ hY₀) hY.aemeasurable]
  calc
    _ ≤ ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (C*Real.exp (-a*t)) := lintegral_mono (h n hn hn' z hz i)
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun _ ↦ by positivity)),
        integral_const_mul,integral_exp_mul_Ioi ha',mul_zero,Real.exp_zero]

/-- Both bounds in (C.2) for the same range of lengths. Here
`probeOpenShift` is q divided by the variance of the deleted row action. -/
theorem direction_open_C2 {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ c∈Ioc (0:ℝ) 1, ∃ b>0, ∃ C>0, ∀ᶠ W : ℕ in atTop,
      ∀ n : ℕ, W≤n → Real.log (2*n)≤b*W → ∀ z∈bulk δ, ∀ i : Site W n,
      openMatrixLaw W n {X | ∃ a : Fin n, 1-c < directionEnergy z (revisedCoreOpenWindow i a z X)} ≤
        ENNReal.ofReal (Real.exp (-b*W)) ∧
      (∫⁻ p, ENNReal.ofReal (probeOpenShift i z p) ∂probeExteriorLaw i)≤ENNReal.ofReal C := by
  obtain ⟨c,hc,u,hu,hm⟩ := direction_open_max_exponential hδ hδ'
  obtain ⟨v,hv,C,hC,he⟩ := direction_open_shift_exterior hδ hδ'
  refine ⟨c,hc,min u v,lt_min hu hv,C,hC,?_⟩
  filter_upwards [hm,he,eventually_gt_atTop 0] with W hm he hw n hn hn' z hz i
  have hn₀ : 0<(n:ℝ) := by exact_mod_cast hw.trans_le hn
  have hsize : (n:ℝ)≤Real.exp (min u v * W) :=
    (show (n:ℝ)≤2*n by linarith).trans ((Real.log_le_iff_le_exp (by positivity)).mp hn')
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left u v) (Nat.cast_nonneg (α:=ℝ) W)
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right u v) (Nat.cast_nonneg (α:=ℝ) W)
  refine ⟨(hm n hn (hsize.trans (Real.exp_le_exp.mpr h₁)) z hz i).trans ?_,
    he n hn (hsize.trans (Real.exp_le_exp.mpr h₂)) z hz i⟩
  apply ENNReal.ofReal_le_ofReal
  rw [neg_mul,neg_mul,Real.exp_le_exp]
  exact neg_le_neg h₁

end NHBandPoisson
