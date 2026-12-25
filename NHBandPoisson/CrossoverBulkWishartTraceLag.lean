module

public import NHBandPoisson.CrossoverBulkWishartPureLag
public import NHBandPoisson.CrossoverReferenceIntegralConvergence
public import NHBandPoisson.GinibreHermitianFrobeniusPairing

/-! The pure radial quadratic trace has a deterministic zero-lag
limit under the product Wishart law. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Topology Fin.IntCast Fin.CommRing ComplexConjugate

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "J" => Fin (l+1)

def crossoverWishartCenteredTraceLag (d : J) (S : J→M) : ℝ :=
  ∑ i,((S i-1)*(S (i+d)-1)).trace.re

def crossoverWishartRadialVariance (k : ℕ) : ℝ :=
  ∑ e : Bool×(Fin k×Fin k),crossoverWishartEntryVariance e.1 e.2.1 e.2.2

theorem crossoverWishartCenteredTraceLag_eq_entrySum (d : J) (S : J→M)
    (hS : ∀ i,(S i).IsHermitian) :
    crossoverWishartCenteredTraceLag d S=
      ∑ e : Bool×(F×F),crossoverWishartEntryLag e.1 e.2.1 e.2.2 d S := by
  let T (i : J) := S i-1
  have hHerm (i : J) : (T i).IsHermitian := (hS i).sub Matrix.isHermitian_one
  let R (e : Bool×(F×F)) (i : J) := crossoverWishartCenteredEntry e.1 e.2.1 e.2.2 (S i)*
    crossoverWishartCenteredEntry e.1 e.2.1 e.2.2 (S (i+d))
  have h (i : J) : (T i*T (i+d)).trace.re=∑ e,R e i := by
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Complex.re_sum,Fintype.sum_prod_type,Fintype.sum_bool]
    have hConj (s t : F) : T (i+d) t s=conj (T (i+d) s t) := (hHerm (i+d)).apply t s |>.symm
    simp only [R,crossoverWishartCenteredEntry,Bool.false_eq_true,ite_false,ite_true,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hConj s t]
    simp only [T,Complex.mul_re,Complex.conj_re,Complex.conj_im,mul_neg,sub_neg_eq_add]
    exact add_comm _ _
  change (∑ i,(T i*T (i+d)).trace.re)=∑ e,∑ i,R e i
  simp_rw [h]
  exact Finset.sum_comm

set_option maxHeartbeats 5600000 in
theorem integrable_and_integral_abs_crossoverWishartCenteredTraceLag_le (r : ℕ) (d : J) :
    let W := ((r+1:ℕ):ℝ)
    let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W (r+1) k)
    let A := crossoverWishartCenteredTraceLag (k:=k) d
    Integrable A μ ∧ (∫ S,|A S| ∂μ)≤20*(k:ℝ)^2*(((l+1:ℕ):ℝ)/W) := by
  intro W μ A
  let η := ginibreScaledWishartLaw W (r+1) k
  let : IsProbabilityMeasure η := isProbabilityMeasure_ginibreScaledWishartLaw_self k (r+1)
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : J ↦ η)))
  let I := Bool×(F×F)
  let Y (e : I) := crossoverWishartEntryLag e.1 e.2.1 e.2.2 d
  have hHerm : ∀ᵐ S ∂μ,∀ i,(S i).IsHermitian := ae_all_iff.2 fun i ↦
    (measurePreserving_eval (fun _ : J ↦ η) i).quasiMeasurePreserving.ae
      (ae_ginibreScaledWishartLaw_isHermitian W (r+1) k)
  have hEq : A =ᵐ[μ] fun S ↦ ∑ e,Y e S := by
    filter_upwards [hHerm] with S hS
    exact crossoverWishartCenteredTraceLag_eq_entrySum d S hS
  have hY (e : I) : Integrable (Y e) μ ∧ (∫ S,|Y e S| ∂μ)≤((l+1:ℕ):ℝ)*(10/W) := by
    let f := crossoverWishartCenteredEntry e.1 e.2.1 e.2.2
    let E (S : J→M) := ∑ i,(f (S i))^2
    let b := if d=0 then ((l+1:ℕ):ℝ)/W*crossoverWishartEntryVariance e.1 e.2.1 e.2.2 else 0
    have hL := (memLp_and_integral_sq_crossoverWishartEntryLag_sub_mean (l:=l) r e.1 e.2.1 e.2.2 d).1
    change MemLp (fun S ↦ Y e S-b) 2 μ at hL
    have hInt : Integrable (Y e) μ := ((hL.integrable (by norm_num)).add (integrable_const b)).congr
      (ae_of_all _ fun S ↦ by change Y e S-b+b=Y e S; exact sub_add_cancel _ _)
    have hf : Measurable f := measurable_crossoverWishartCenteredEntry e.1 e.2.1 e.2.2
    obtain ⟨_,_,hI,hB,_,_⟩ := integrable_and_integral_crossoverWishartCenteredEntry_moments r e.1 e.2.1 e.2.2
    change Integrable (fun R ↦ f R^2) η at hI
    have hEval (i : J) : MeasurePreserving (fun S : J→M ↦ S i) μ η := measurePreserving_eval _ i
    have hEI (i : J) : Integrable (fun S ↦ f (S i)^2) μ := (hEval i).integrable_comp_of_integrable hI
    have hMoment (i : J) : (∫ S,f (S i)^2 ∂μ)≤10/W := by
      have h := integral_map (μ:=μ) (hEval i).measurable.aemeasurable (hf.pow_const 2).aestronglyMeasurable
      rw [(hEval i).map_eq] at h
      exact h.symm.trans_le hB
    have hPoint (S : J→M) : |Y e S|≤E S := by
      calc
        _ ≤ ∑ i : J,|f (S i)*f (S (i+d))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : J,(f (S i)^2+f (S (i+d))^2)/2 := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul]
          nlinarith only [sq_nonneg (|f (S i)|-|f (S (i+d))|),sq_abs (f (S i)),sq_abs (f (S (i+d)))]
        _ = _ := by
          rw [← Finset.sum_div,Finset.sum_add_distrib,
            show (∑ i : J,f (S (i+d))^2)=E S from Equiv.sum_comp (Equiv.addRight d) (fun i ↦ f (S i)^2)]
          change (E S+E S)/2=E S
          ring
    refine ⟨hInt,(integral_mono (by simpa only [Real.norm_eq_abs] using hInt.norm)
      (integrable_finsetSum _ fun i _ ↦ hEI i) hPoint).trans ?_⟩
    rw [show (∫ S,E S ∂μ)=∑ i,∫ S,f (S i)^2 ∂μ from integral_finsetSum _ fun i _ ↦ hEI i]
    exact (Finset.sum_le_sum fun i _ ↦ hMoment i).trans_eq
      (by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul])
  have hI : Integrable A μ := (integrable_finsetSum _ fun e _ ↦ (hY e).1).congr hEq.symm
  refine ⟨hI,?_⟩
  have hYabs (e : I) : Integrable (fun S ↦ |Y e S|) μ := by
    simpa only [Real.norm_eq_abs] using (hY e).1.norm
  have hPoint : ∀ᵐ S ∂μ,|A S|≤∑ e,|Y e S| := hEq.mono fun S hS ↦ by
    rw [hS]
    exact Finset.abs_sum_le_sum_abs _ _
  refine (integral_mono_ae (by simpa only [Real.norm_eq_abs] using hI.norm)
    (integrable_finsetSum _ fun e _ ↦ hYabs e) hPoint).trans ?_
  rw [integral_finsetSum _ fun e _ ↦ hYabs e]
  refine (Finset.sum_le_sum fun e _ ↦ (hY e).2).trans_eq ?_
  simp only [I,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  ring

set_option maxHeartbeats 5200000 in
theorem tendsto_integral_abs_crossoverWishartCenteredTraceLag_sub
    (r l : ℕ→ℕ) (hr : Tendsto r atTop atTop) (hl : Tendsto l atTop atTop)
    {τ : ℝ} (hτ : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((r n+1:ℕ):ℝ)) atTop (𝓝 τ))
    (h : ℤ) :
    let W (n : ℕ) := ((r n+1:ℕ):ℝ)
    let μ (n : ℕ) := Measure.pi (fun _ : Fin (l n+1) ↦ ginibreScaledWishartLaw (W n) (r n+1) k)
    let a := if h=0 then τ*crossoverWishartRadialVariance k else 0
    Tendsto (fun n ↦ ∫ S,|crossoverWishartCenteredTraceLag (Int.cast h) S-a| ∂μ n)
      atTop (𝓝 0) := by
  intro W μ a
  let I := Bool×(F×F)
  let P n := Fin (l n+1)→M
  let f (e : I) (n : ℕ) (S : P n) := crossoverWishartEntryLag e.1 e.2.1 e.2.2 (Int.cast h) S
  let g (e : I) := if h=0 then τ*crossoverWishartEntryVariance e.1 e.2.1 e.2.2 else 0
  let η (n : ℕ) := ginibreScaledWishartLaw (W n) (r n+1) k
  let : ∀ n,IsProbabilityMeasure (η n) := fun n ↦ isProbabilityMeasure_ginibreScaledWishartLaw_self k (r n+1)
  let : ∀ n,IsProbabilityMeasure (μ n) := fun n ↦ inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : Fin (l n+1) ↦ η n))
  have hI (e : I) (n : ℕ) : Integrable (f e n) (μ n) := by
    let u := if (Int.cast h : Fin (l n+1))=0 then
      ((l n+1:ℕ):ℝ)/W n*crossoverWishartEntryVariance e.1 e.2.1 e.2.2 else 0
    have hL := (memLp_and_integral_sq_crossoverWishartEntryLag_sub_mean (r n) e.1 e.2.1 e.2.2
      (Int.cast h : Fin (l n+1))).1
    change MemLp (fun S ↦ f e n S-u) 2 (μ n) at hL
    have hD := (hL.integrable (by norm_num)).add (integrable_const u)
    refine hD.congr (ae_of_all _ fun S ↦ ?_)
    change f e n S-u+u=f e n S
    exact sub_add_cancel _ _
  have hF (e : I) : Tendsto (fun n ↦ ∫ S,‖f e n S-g e‖ ∂μ n) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs,f,g] using tendsto_integral_abs_crossoverWishartEntryLag_sub r l hr hl hτ
      e.1 e.2.1 e.2.2 h
  have hLimit := tendsto_integral_norm_finsetSum_sub_const Finset.univ μ f g (fun e _ ↦ hI e) (fun e _ ↦ hF e)
  refine hLimit.congr fun n ↦ ?_
  have hG : (∑ e,g e)=a := by
    by_cases hh : h=0
    · simp only [g,a,hh,ite_true,crossoverWishartRadialVariance,I,Finset.mul_sum]
    · simp only [g,a,hh,ite_false,Finset.sum_const_zero]
  rw [hG]
  apply integral_congr_ae
  have hHerm : ∀ᵐ S ∂μ n,∀ i,(S i).IsHermitian := ae_all_iff.2 fun i ↦
    (measurePreserving_eval (fun _ : Fin (l n+1) ↦ η n) i).quasiMeasurePreserving.ae
      (ae_ginibreScaledWishartLaw_isHermitian (W n) (r n+1) k)
  filter_upwards [hHerm] with S hS
  rw [crossoverWishartCenteredTraceLag_eq_entrySum _ _ hS]
  rfl

end NHBandPoisson
