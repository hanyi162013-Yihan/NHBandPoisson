module

public import NHBandPoisson.CrossoverBulkCompactTraceKernel
public import NHBandPoisson.CrossoverBulkLagLinearReadout

/-! Fixed-lag mean convergence of the angular field determines the
complete compact quadratic contribution to the physical trace-log. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix
open scoped Topology Fin.CommRing Fin.IntCast

namespace NHBandPoisson

variable {k : ℕ} {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "Block" => GinibreSpecialLinearBlocks M

private theorem continuous_crossoverBulkTermScalar (c : Fin 9) :
    Continuous (fun a ↦ crossoverBulkTermScalar a c) := by
  fin_cases c <;> simp [crossoverBulkTermScalar] <;> fun_prop

private theorem continuous_crossoverBulkCompactTraceLinearWeight (c : Fin 9) (s : Fin 3) :
    Continuous (fun a ↦ crossoverBulkCompactTraceLinearWeight a c s) := by
  fin_cases c <;> fin_cases s <;>
    simp [crossoverBulkCompactTraceLinearWeight,crossoverBulkCompactTraceStencil] <;> fun_prop

private theorem continuous_crossoverBulkCompactLocalCoefficient (c : Fin 9) :
    Continuous (fun a : ℂ ↦ crossoverBulkCompactLocalCoefficient (‖a‖^2) c) := by
  fin_cases c <;> simp [crossoverBulkCompactLocalCoefficient] <;> fun_prop

set_option maxHeartbeats 7500000 in
theorem exists_tendsto_integral_norm_crossoverBulkPhysicalCompactTrace
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ᶠ n in atTop,δ≤1-‖a n‖^2)
    (μ : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (μ n)]
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (Y R V : ∀ n,Ω n→Fin (l n+1)→M) (A B : ∀ n,Ω n→Fin (l n+1)→Block)
    (hY : ∀ n x i,(Y n x i).IsHermitian)
    {M₁ : ℝ} (hM₁ : 0≤M₁)
    (hMom : ∀ᶠ n in atTop,∀ j,Integrable (fun x ↦ crossoverBulkCompactTraceLag (Y n x) j) (μ n) ∧
      (∫ x,‖crossoverBulkCompactTraceLag (Y n x) j‖ ∂μ n)≤M₁)
    (H₀ : ℤ→ℂ) {M₂ : ℝ} (hM₂ : 0≤M₂) (hH₀ : ∀ j,‖H₀ j‖≤M₂)
    (hLag : ∀ j : ℤ,Tendsto
      (fun n ↦ ∫ x,‖crossoverBulkCompactTraceLag (Y n x) (Int.cast j)-H₀ j‖ ∂μ n) atTop (𝓝 0)) :
    ∃ C : ℂ,Tendsto (fun n ↦ ∫ x,‖crossoverBulkPhysicalCompactTrace (a n) (R n x) (V n x)
      (Y n x) (A n x) (B n x)-C‖ ∂μ n) atTop (𝓝 0) := by
  let H (n : ℕ) (j : Fin (l n+1)) (x : Ω n) := crossoverBulkCompactTraceLag (Y n x) j
  let m (a : ℂ) (c : Fin 9) := ((k:ℂ)+1)*(crossoverBulkTermScalar a c*crossoverBulkFlatLeftScalar c)
  let w (c : Fin 9) (a : ℂ) (d : Bool) :=
    m a c*(if d then crossoverBulkCompactLocalCoefficient (‖a‖^2) c
      else -(if c=0 then 2*((‖a‖^2:ℝ):ℂ)/9 else 0))
  let s (d : Bool) : ℤ := if d then 0 else 1
  let v (c d : Fin 9) (a : ℂ) (p : Fin 3×Fin 3) :=
    (m a c*(crossoverBulkTermScalar a d*crossoverBulkFlatLeftScalar d))*
      (crossoverBulkCompactTraceLinearWeight a c p.1*crossoverBulkCompactTraceLinearWeight a d p.2)
  let r (p : Fin 3×Fin 3) : ℤ := crossoverBulkTraceStencilOffset p.2-crossoverBulkTraceStencilOffset p.1
  have hm (c : Fin 9) : Continuous (fun a ↦ m a c) :=
    ((continuous_crossoverBulkTermScalar c).mul continuous_const).const_mul _
  have hw (c : Fin 9) (d : Bool) : Continuous (fun a ↦ w c a d) := by
    unfold w
    apply (hm c).mul
    cases d
    · simp only [Bool.false_eq_true,ite_false]
      split_ifs <;> fun_prop
    · exact continuous_crossoverBulkCompactLocalCoefficient c
  have hv (c d : Fin 9) (p : Fin 3×Fin 3) : Continuous (fun a ↦ v c d a p) :=
    ((hm c).mul ((continuous_crossoverBulkTermScalar d).mul continuous_const)).mul
      ((continuous_crossoverBulkCompactTraceLinearWeight c p.1).mul
        (continuous_crossoverBulkCompactTraceLinearWeight d p.2))
  let Q (c : Fin 9) (n : ℕ) (x : Ω n) := crossoverBulkCompactTraceSingleReadout (a n) (Y n x) c
  let P (c d : Fin 9) (n : ℕ) (j : Fin (l n+1)) (x : Ω n) :=
    crossoverBulkCompactTracePairReadout (a n) (Y n x) c d j
  let Q₀ (c : Fin 9) := ∑ b : Bool,w c a₀ b*H₀ (s b)
  let P₀ (c d : Fin 9) (j : ℤ) := ∑ p : Fin 3×Fin 3,v c d a₀ p*H₀ (j+r p)
  have hQ (c : Fin 9) (n : ℕ) (x : Ω n) : Q c n x=∑ b : Bool,w c (a n) b*H n (Int.cast (s b)) x := by
    simp only [Q,crossoverBulkCompactTraceSingleReadout,w,s,H,m,Fintype.sum_bool,Bool.false_eq_true,ite_true,ite_false,
      Int.cast_zero,Int.cast_one]
    ring
  have hP (c d : Fin 9) (n : ℕ) (j : Fin (l n+1)) (x : Ω n) :
      P c d n j x=∑ p : Fin 3×Fin 3,v c d (a n) p*H n (j+Int.cast (r p)) x := by
    simp only [P,crossoverBulkCompactTracePairReadout,v,r,H,m,Int.cast_sub,crossoverBulkCompactTraceOffset,
      Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]
  have hQR (c : Fin 9) : (∀ᶠ n in atTop,Integrable (Q c n) (μ n)) ∧
      Tendsto (fun n ↦ ∫ x,‖Q c n x-Q₀ c‖ ∂μ n) atTop (𝓝 0) := by
    obtain ⟨C,hC,hM,_,hT⟩ := exists_tendsto_integral_norm_crossoverBulkLagLinearReadout μ l H H₀ hM₁ hMom hLag
      hM₂ hH₀ (fun n ↦ w c (a n)) (w c a₀) (fun b ↦ (hw c b).continuousAt.tendsto.comp ha) s
    refine ⟨hM.mono ?_,?_⟩
    · intro n hn
      change Integrable (fun x ↦ Q c n x) (μ n)
      simpa only [hQ,zero_add] using (hn 0).1
    · simpa only [hQ,Q₀,Int.cast_zero,zero_add] using hT 0
  have hPR (c d : Fin 9) : ∃ D : ℝ,0≤D ∧
      (∀ᶠ n in atTop,∀ j,Integrable (P c d n j) (μ n) ∧ (∫ x,‖P c d n j x‖ ∂μ n)≤D) ∧
      (∀ j,‖P₀ c d j‖≤D) ∧
      ∀ j : ℤ,Tendsto (fun n ↦ ∫ x,‖P c d n (Int.cast j) x-P₀ c d j‖ ∂μ n) atTop (𝓝 0) := by
    have hPEq (n : ℕ) (j : Fin (l n+1)) :
        P c d n j=fun x ↦ ∑ p,v c d (a n) p*H n (j+Int.cast (r p)) x := funext (hP c d n j)
    simpa only [hPEq,hP,P₀] using exists_tendsto_integral_norm_crossoverBulkLagLinearReadout μ l H H₀ hM₁ hMom hLag
      hM₂ hH₀ (fun n ↦ v c d (a n)) (v c d a₀) (fun p ↦ (hv c d p).continuousAt.tendsto.comp ha) r
  choose D hD hM hD₀ hLim using hPR
  let C := ∑ p : Fin 9×Fin 9,D p.1 p.2
  have hC : 0≤C := Finset.sum_nonneg fun p _ ↦ hD _ _
  have hCD (c d : Fin 9) : D c d≤C :=
    Finset.single_le_sum (f:=fun p : Fin 9×Fin 9 ↦ D p.1 p.2) (fun p _ ↦ hD _ _) (Finset.mem_univ (c,d))
  have hQA : ∀ᶠ n in atTop,∀ c,Integrable (Q c n) (μ n) := by
    simpa only [Finset.mem_univ,true_implies] using
      (eventually_all_finset (Finset.univ : Finset (Fin 9))).mpr (fun c _ ↦ (hQR c).1)
  have hPA : ∀ᶠ n in atTop,∀ c d j,Integrable (P c d n j) (μ n) ∧ (∫ x,‖P c d n j x‖ ∂μ n)≤C := by
    have h := (eventually_all_finset (Finset.univ : Finset (Fin 9×Fin 9))).mpr
      (fun p _ ↦ hM p.1 p.2)
    filter_upwards [h] with n hn c d j
    have h' := hn (c,d) (Finset.mem_univ _) j
    exact ⟨h'.1,h'.2.trans (hCD c d)⟩
  have Hlim := tendsto_integral_norm_crossoverBulkQuadraticTrace_sub_of_eventually_integrable μ hδ hδ₁ a a₀ ha
    hA hBulk l hl Q P Q₀ P₀ hQA (hPA.mono fun _ hn c d j ↦ (hn c d j).1) (fun c ↦ (hQR c).2) hLim
    hC (hPA.mono fun _ hn c d j ↦ (hn c d j).2) (fun c d j ↦ (hD₀ c d j).trans (hCD c d))
  let M₀ := (∑ c,crossoverRankOneInfiniteSingleTraceCoefficient a₀ c*Q₀ c)-
    (∑ c,∑ d,∑' j,crossoverRankOneInfiniteRegularTraceLagCoefficient a₀ c d j*P₀ c d j)/2
  refine ⟨M₀,?_⟩
  refine Hlim.congr' ?_
  filter_upwards [hBulk] with n hn
  have hInv := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le (l n) (a n) hδ hn).1
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ congrArg (fun z : ℂ ↦ ‖z-M₀‖)
    (crossoverBulkPhysicalCompactTrace_eq_traceLag (a n) hInv (R n x) (V n x) (Y n x)
      (A n x) (B n x) (hY n x)).symm

end NHBandPoisson
