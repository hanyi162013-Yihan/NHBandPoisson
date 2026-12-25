module

public import NHBandPoisson.CrossoverBulkWishartEntryVariance
public import NHBandPoisson.CrossoverCyclicPairVariance
public import NHBandPoisson.CrossoverRankOneFlatInverseLimit

/-! The centered radial energy is deterministic in the critical-width
limit. Products of radial entries at nonzero fixed lag vanish. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Topology Fin.IntCast Fin.CommRing ProbabilityTheory

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "J" => Fin (l+1)

def crossoverWishartEntryLag (imaginary : Bool) (s t : F) (d : J) (S : J→M) : ℝ :=
  ∑ i,crossoverWishartCenteredEntry imaginary s t (S i)*
    crossoverWishartCenteredEntry imaginary s t (S (i+d))

set_option maxHeartbeats 6800000 in
theorem memLp_and_integral_sq_crossoverWishartEntryLag_sub_mean (r : ℕ)
    (imaginary : Bool) (s t : F) (d : J) :
    let W := ((r+1:ℕ):ℝ)
    let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W (r+1) k)
    let a := if d=0 then ((l+1:ℕ):ℝ)/W*crossoverWishartEntryVariance imaginary s t else 0
    let X (S : J→M) := crossoverWishartEntryLag imaginary s t d S-a
    MemLp X 2 μ ∧ (∫ S,X S^2 ∂μ)≤3672*(l+1:ℝ)/W^2 := by
  intro W μ a X
  let η := ginibreScaledWishartLaw W (r+1) k
  let : IsProbabilityMeasure η := isProbabilityMeasure_ginibreScaledWishartLaw_self k (r+1)
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : J ↦ η)))
  let f := crossoverWishartCenteredEntry imaginary s t
  let A (i : J) (S : J→M) := f (S i)*f (S (i+d))
  let U (S : J→M) := ∑ i,A i S
  let B := 1224/W^2
  have hEval (i : J) : MeasurePreserving (fun S : J→M ↦ S i) μ η := measurePreserving_eval _ i
  have hf : Measurable f := measurable_crossoverWishartCenteredEntry imaginary s t
  obtain ⟨_,h₁,_,_,hI₄,h₄⟩ := integrable_and_integral_crossoverWishartCenteredEntry_moments r imaginary s t
  change (∫ R,f R ∂η)=0 at h₁
  change Integrable (fun R ↦ f R^4) η at hI₄
  change (∫ R,f R^4 ∂η)≤B at h₄
  have hTransfer (p : ℕ) (i : J) : (∫ S,f (S i)^p ∂μ)=∫ R,f R^p ∂η := by
    have h := integral_map (μ:=μ) (hEval i).measurable.aemeasurable (hf.pow_const p).aestronglyMeasurable
    rw [(hEval i).map_eq] at h
    exact h.symm
  have hIndividual (i : J) : MemLp (A i) 2 μ ∧ (∫ S,A i S^2 ∂μ)≤B := by
    have hM : Measurable (A i) := (hf.comp (measurable_pi_apply i)).mul (hf.comp (measurable_pi_apply (i+d)))
    have hA : Integrable (fun S : J→M ↦ f (S i)^4) μ := (hEval i).integrable_comp_of_integrable hI₄
    have hB : Integrable (fun S : J→M ↦ f (S (i+d))^4) μ := (hEval (i+d)).integrable_comp_of_integrable hI₄
    have hD : Integrable (fun S : J→M ↦ (f (S i)^4+f (S (i+d))^4)/2) μ :=
      (hA.add hB).div_const 2
    have hPt (S : J→M) : A i S^2≤(f (S i)^4+f (S (i+d))^4)/2 := by
      unfold A
      nlinarith only [sq_nonneg (f (S i)^2-f (S (i+d))^2)]
    have hSq : Integrable (fun S ↦ A i S^2) μ :=
      hD.mono' (hM.pow_const 2).aestronglyMeasurable (ae_of_all _ fun S ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hPt S)
    refine ⟨(memLp_two_iff_integrable_sq hM.aestronglyMeasurable).mpr hSq,?_⟩
    refine (integral_mono hSq hD hPt).trans ?_
    rw [integral_div,integral_add hA hB,hTransfer,hTransfer]
    linarith only [h₄]
  have hLp (i : J) : MemLp (A i) 2 μ := (hIndividual i).1
  have hVar (i : J) : variance (A i) μ≤B := by
    rw [variance_eq_sub (hLp i)]
    exact (sub_le_self _ (sq_nonneg _)).trans (hIndividual i).2
  have hULp : MemLp U 2 μ := by
    simpa only [U,Finset.sum_apply] using memLp_finsetSum (s:=Finset.univ) (fun i _ ↦ hLp i)
  have hMean : (∫ S,U S ∂μ)=a := by
    unfold U
    rw [integral_finsetSum _ fun i _ ↦ (hLp i).integrable (by norm_num)]
    by_cases hd : d=0
    · have hAt (i : J) : (∫ S,A i S ∂μ)=W⁻¹*crossoverWishartEntryVariance imaginary s t := by
        change (∫ S,f (S i)*f (S (i+d)) ∂μ)=_
        rw [hd,add_zero]
        simp_rw [show ∀ S : J→M,f (S i)*f (S i)=f (S i)^2 from fun S ↦ (pow_two _).symm]
        rw [hTransfer]
        exact integral_sq_crossoverWishartCenteredEntry (Nat.succ_pos r) imaginary s t
      simp only [hAt,a,ite_eq_left hd,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        div_eq_mul_inv,mul_assoc]
    · have hAt (i : J) : (∫ S,A i S ∂μ)=0 := by
        let g (j : J) (S : J→M) := f (S j)
        have hInd : iIndepFun g μ := iIndepFun_pi (fun _ ↦ hf.aemeasurable)
        have hNe : i≠i+d := by
          intro hn
          exact hd (add_left_cancel (show i+d=i+0 by simpa only [add_zero] using hn.symm))
        have hm (j : J) : AEStronglyMeasurable (g j) μ := (hf.comp (measurable_pi_apply j)).aestronglyMeasurable
        have hE (j : J) : (∫ S,g j S ∂μ)=0 := by
          simpa only [g,pow_one,h₁] using hTransfer 1 j
        change (∫ S,g i S*g (i+d) S ∂μ)=0
        rw [(hInd.indepFun hNe).integral_fun_mul_eq_mul_integral (hm i) (hm (i+d)),hE,zero_mul]
      simp only [a,ite_eq_right hd,hAt,Finset.sum_const_zero]
  have hX : X=fun S ↦ U S-a := rfl
  rw [hX]
  refine ⟨hULp.sub (memLp_const _),?_⟩
  rw [← hMean,← variance_eq_integral hULp.aemeasurable]
  exact (variance_sum_crossoverCyclicPair_le η d (fun x y ↦ f x*f y)
    ((hf.comp measurable_fst).mul (hf.comp measurable_snd)) hLp
    (by unfold B; positivity) hVar).trans_eq (by unfold B; ring)

set_option maxHeartbeats 4700000 in
theorem tendsto_integral_abs_crossoverWishartEntryLag_sub
    (r l : ℕ→ℕ) (hr : Tendsto r atTop atTop) (hl : Tendsto l atTop atTop)
    {τ : ℝ} (hτ : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((r n+1:ℕ):ℝ)) atTop (𝓝 τ))
    (imaginary : Bool) (s t : F) (h : ℤ) :
    let W (n : ℕ) := ((r n+1:ℕ):ℝ)
    let μ (n : ℕ) := Measure.pi (fun _ : Fin (l n+1) ↦ ginibreScaledWishartLaw (W n) (r n+1) k)
    let a := if h=0 then τ*crossoverWishartEntryVariance imaginary s t else 0
    Tendsto (fun n ↦ ∫ S,|crossoverWishartEntryLag imaginary s t (Int.cast h) S-a| ∂μ n)
      atTop (𝓝 0) := by
  intro W μ a
  let v := crossoverWishartEntryVariance imaginary s t
  let d (n : ℕ) : Fin (l n+1) := Int.cast h
  let b (n : ℕ) := if d n=0 then ((l n+1:ℕ):ℝ)/W n*v else 0
  let U (n : ℕ) := crossoverWishartEntryLag imaginary s t (d n)
  let η (n : ℕ) := ginibreScaledWishartLaw (W n) (r n+1) k
  let : ∀ n,IsProbabilityMeasure (η n) := fun n ↦ isProbabilityMeasure_ginibreScaledWishartLaw_self k (r n+1)
  let : ∀ n,IsProbabilityMeasure (μ n) := fun n ↦ inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : Fin (l n+1) ↦ η n))
  have hW : Tendsto W atTop atTop := by
    simpa only [W,Nat.cast_add,Nat.cast_one,Function.comp_apply] using
      tendsto_atTop_add_const_right atTop (1:ℝ) (tendsto_natCast_atTop_atTop.comp hr)
  have hB : Tendsto b atTop (𝓝 a) := by
    by_cases hh : h=0
    · subst h
      simpa only [b,d,Int.cast_zero,ite_true,a] using hτ.mul_const v
    · rw [show a=0 by simp [a,hh]]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_fin_intCast_eq_zero_iff l hl h] with n hn
      change 0=(if d n=0 then ((l n+1:ℕ):ℝ)/W n*v else 0)
      rw [ite_eq_right (show d n≠0 from fun H ↦ hh (hn.mp H))]
  have hScale : Tendsto (fun n ↦ 3672*(l n+1:ℝ)/(W n)^2) atTop (𝓝 0) := by
    have hs := (hτ.mul (tendsto_inv_atTop_zero.comp hW)).const_mul (3672:ℝ)
    simp only [mul_zero] at hs
    refine hs.congr fun n ↦ ?_
    change 3672*(((l n+1:ℕ):ℝ)/W n*(W n)⁻¹)=3672*((l n:ℝ)+1)/(W n)^2
    simp only [Nat.cast_add,Nat.cast_one,div_eq_mul_inv]
    rw [← inv_pow,pow_two]
    ring
  have hBound := (Real.continuous_sqrt.continuousAt.tendsto.comp hScale).add ((hB.sub_const a).abs)
  simp only [Real.sqrt_zero,sub_self,abs_zero,add_zero] at hBound
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hBound
  obtain ⟨hL,hVar⟩ := memLp_and_integral_sq_crossoverWishartEntryLag_sub_mean (r n) imaginary s t (d n)
  change MemLp (fun S ↦ U n S-b n) 2 (μ n) at hL
  have hJ : Integrable (fun S ↦ |U n S-b n|) (μ n) := (hL.integrable (by norm_num)).norm
  have hJ' : Integrable (fun S ↦ |U n S-b n|+|b n-a|) (μ n) := hJ.add (integrable_const _)
  have hA : Integrable (fun S ↦ U n S-a) (μ n) := by
    have h := (hL.integrable (by norm_num)).add (integrable_const (b n-a))
    convert h using 1
    funext S
    change U n S-a=U n S-b n+(b n-a)
    ring
  calc
    _ ≤ ∫ S,|U n S-b n|+|b n-a| ∂μ n := by
      apply integral_mono (by simpa only [Real.norm_eq_abs] using hA.norm)
        hJ'
      intro S
      change |U n S-a|≤|U n S-b n|+|b n-a|
      rw [show U n S-a=(U n S-b n)+(b n-a) by ring]
      exact abs_add_le _ _
    _ = (∫ S,|U n S-b n| ∂μ n)+|b n-a| := by
      rw [integral_add hJ (integrable_const _),
        integral_const,probReal_univ,one_smul]
    _ ≤ _ := add_le_add ((integral_abs_le_sqrt_integral_sq hL).trans (Real.sqrt_le_sqrt hVar)) le_rfl

end NHBandPoisson
