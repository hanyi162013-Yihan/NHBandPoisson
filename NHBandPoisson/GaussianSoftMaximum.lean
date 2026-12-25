module

public import NHBandPoisson.GaussianSmoothLimitConcentration

/-! Log-sum-exp approximates a finite maximum of linear functionals
while preserving the common gradient bound. -/

@[expose] public noncomputable section

namespace NHBandPoisson

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def gaussianSoftMaximumSum (s : Finset T) (L : T → E →L[ℝ] ℝ) (t : ℝ) (x : E) : ℝ :=
  ∑ i∈s, Real.exp (t*L i x)

private theorem gaussianSoftMaximumSum_pos (s : Finset T) (hs : s.Nonempty)
    (L : T → E →L[ℝ] ℝ) (t : ℝ) (x : E) : 0<gaussianSoftMaximumSum s L t x :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hs

def gaussianSoftMaximum (s : Finset T) (L : T → E →L[ℝ] ℝ) (t : ℝ) (x : E) : ℝ :=
  t⁻¹*Real.log (gaussianSoftMaximumSum s L t x)

theorem contDiff_gaussianSoftMaximum (s : Finset T) (hs : s.Nonempty)
    (L : T → E →L[ℝ] ℝ) (t : ℝ) :
    ContDiff ℝ 1 (gaussianSoftMaximum s L t) := by
  have h : ContDiff ℝ 1 (gaussianSoftMaximumSum s L t) := by
    unfold gaussianSoftMaximumSum
    apply ContDiff.sum
    intro i _
    have hL : ContDiff ℝ 1 (L i) := (L i).contDiff
    exact (hL.const_smul t).exp
  have hLog : ContDiff ℝ 1 (fun x ↦ Real.log (gaussianSoftMaximumSum s L t x)) :=
    h.log fun x ↦ (gaussianSoftMaximumSum_pos s hs L t x).ne'
  exact hLog.const_smul t⁻¹

theorem norm_fderiv_gaussianSoftMaximum_le (s : Finset T) (hs : s.Nonempty)
    (L : T → E →L[ℝ] ℝ) {t : ℝ} (ht : 0<t) {R : ℝ}
    (hR : ∀ i∈s, ‖L i‖≤R) (x : E) :
    ‖fderiv ℝ (gaussianSoftMaximum s L t) x‖≤R := by
  let A := gaussianSoftMaximumSum s L t
  let D (i : T) := (Real.exp (t*L i x)*t) • L i
  have hA := gaussianSoftMaximumSum_pos s hs L t x
  have hDeriv (i : T) : HasFDerivAt (fun y ↦ Real.exp (t*L i y)) (D i) x := by
    have h : HasFDerivAt (L i) (L i) x := (L i).hasFDerivAt
    simpa only [D,smul_smul] using (h.const_mul t).exp
  have hSum : HasFDerivAt A (∑ i∈s, D i) x := HasFDerivAt.fun_sum fun i _ ↦ hDeriv i
  have hF := (hSum.log hA.ne').const_mul t⁻¹
  change HasFDerivAt (gaussianSoftMaximum s L t) (t⁻¹ • ((A x)⁻¹ • ∑ i∈s, D i)) x at hF
  rw [hF.fderiv,norm_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
    Real.norm_of_nonneg (inv_nonneg.mpr hA.le)]
  have hD : ‖∑ i∈s, D i‖≤A x*t*R := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i∈s, (Real.exp (t*L i x)*t)*R := by
        apply Finset.sum_le_sum
        intro i hi
        unfold D
        rw [norm_smul,Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hR i hi) (by positivity)
      _ = _ := by
        simp only [← Finset.sum_mul]
        rfl
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD (inv_nonneg.mpr hA.le))
    (inv_nonneg.mpr ht.le)).trans_eq ?_
  calc
    _ = (t⁻¹*t)*((A x)⁻¹*(A x))*R := by ring
    _ = _ := by rw [inv_mul_cancel₀ ht.ne',inv_mul_cancel₀ hA.ne',one_mul,one_mul]

theorem sup'_le_gaussianSoftMaximum (s : Finset T) (hs : s.Nonempty)
    (L : T → E →L[ℝ] ℝ) {t : ℝ} (ht : 0<t) (x : E) :
    s.sup' hs (fun i ↦ L i x)≤gaussianSoftMaximum s L t x := by
  apply Finset.sup'_le
  intro i hi
  have hSum : Real.exp (t*L i x)≤gaussianSoftMaximumSum s L t x :=
    Finset.single_le_sum (fun j _ ↦ Real.exp_nonneg (t*L j x)) hi
  have h := Real.strictMonoOn_log.monotoneOn (Set.mem_Ioi.mpr (Real.exp_pos _))
    (Set.mem_Ioi.mpr (gaussianSoftMaximumSum_pos s hs L t x)) hSum
  rw [Real.log_exp] at h
  unfold gaussianSoftMaximum
  rw [← div_eq_inv_mul,le_div_iff₀ ht]
  exact (mul_comm t (L i x)) ▸ h

theorem gaussianSoftMaximum_le_sup'_add (s : Finset T) (hs : s.Nonempty)
    (L : T → E →L[ℝ] ℝ) {t : ℝ} (ht : 0<t) (x : E) :
    gaussianSoftMaximum s L t x≤s.sup' hs (fun i ↦ L i x)+Real.log (s.card:ℝ)/t := by
  let M := s.sup' hs (fun i ↦ L i x)
  have hCard : 0<(s.card:ℝ) := by exact_mod_cast hs.card_pos
  have hSum : gaussianSoftMaximumSum s L t x≤(s.card:ℝ)*Real.exp (t*M) := by
    calc
      _ ≤ ∑ i∈s, Real.exp (t*M) :=
        Finset.sum_le_sum fun i hi ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (Finset.le_sup' (f:=fun j ↦ L j x) hi) ht.le)
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  have h := Real.strictMonoOn_log.monotoneOn
    (Set.mem_Ioi.mpr (gaussianSoftMaximumSum_pos s hs L t x))
    (Set.mem_Ioi.mpr (mul_pos hCard (Real.exp_pos _))) hSum
  rw [Real.log_mul hCard.ne' (Real.exp_pos _).ne',Real.log_exp] at h
  change t⁻¹*Real.log (gaussianSoftMaximumSum s L t x)≤M+Real.log (s.card:ℝ)/t
  rw [← div_eq_inv_mul,div_le_iff₀ ht,add_mul,div_mul_cancel₀ _ ht.ne']
  linarith only [h, mul_comm M t]

end NHBandPoisson
