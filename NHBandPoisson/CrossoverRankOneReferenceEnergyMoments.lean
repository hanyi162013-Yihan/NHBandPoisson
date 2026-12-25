module

public import NHBandPoisson.CrossoverRankOneReferenceEnergy
public import NHBandPoisson.StandardGaussianQuadraticLaplace
public import Mathlib.MeasureTheory.Integral.Pi

/-! The pinned reference energy has uniform exponential moments
at bounded aspect ratio, with an explicit quadratic winding price. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace NHBandPoisson

theorem integrable_and_integral_gaussianReal_standard_exp_mul_sq {s : ℝ} (hs : s<1/2) :
    Integrable (fun x ↦ Real.exp (s*x^2)) (gaussianReal 0 1) ∧
      (∫ x, Real.exp (s*x^2) ∂gaussianReal 0 1)=(Real.sqrt (1-2*s))⁻¹ := by
  have hFin : ∀ᵐ x ∂(volume : Measure ℝ), gaussianPDF 0 1 x≠∞ :=
    ae_of_all _ fun _ ↦ gaussianPDF_lt_top.ne
  have hFun (x : ℝ) :
      (gaussianPDF 0 1 x).toReal*Real.exp (s*x^2) =
        (Real.sqrt (2*Real.pi))⁻¹*Real.exp (-((1/2)-s)*x^2) := by
    rw [gaussianPDF_def,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
    simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero,mul_assoc,← Real.exp_add]
    congr 2
    ring
  have hS : 0<1/2-s := sub_pos.mpr hs
  constructor
  · rw [gaussianReal_of_var_ne_zero _ (by norm_num : (1:ℝ≥0)≠0),
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (hFin.mono fun _ h ↦ lt_top_iff_ne_top.mpr h)]
    simp_rw [smul_eq_mul,hFun]
    exact (integrable_exp_neg_mul_sq hS).const_mul _
  · rw [gaussianReal_of_var_ne_zero _ (by norm_num : (1:ℝ≥0)≠0),
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF _ _) (hFin.mono fun _ h ↦ lt_top_iff_ne_top.mpr h)]
    simp_rw [smul_eq_mul,hFun,integral_const_mul,integral_gaussian]
    have hT : 0<1-2*s := by linarith only [hs]
    have hR : Real.pi/(1/2-s)=(2*Real.pi)/(1-2*s) := by
      field_simp [hS.ne',hT.ne']
    rw [hR,Real.sqrt_div (by positivity),div_eq_mul_inv,← mul_assoc,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity)),one_mul]

private theorem inv_sqrt_one_sub_two_mul_le_exp {s : ℝ} (hs : 0≤s) (hs' : s≤1/4) :
    (Real.sqrt (1-2*s))⁻¹≤Real.exp (4*s) := by
  have ha : 0<1-2*s := by linarith
  have hb : 1-2*s≤1 := by linarith
  have hc : 1-2*s≤Real.sqrt (1-2*s) := by
    nth_rewrite 1 [← Real.sq_sqrt ha.le]
    have h := Real.sqrt_le_sqrt hb
    rw [Real.sqrt_one] at h
    nlinarith only [h,mul_nonneg (Real.sqrt_nonneg (1-2*s)) (sub_nonneg.mpr h)]
  calc
    _ ≤ (1-2*s)⁻¹ := inv_anti₀ ha hc
    _ ≤ 1+4*s := by
      rw [← one_div]
      apply (div_le_iff₀ ha).mpr
      nlinarith only [mul_nonneg hs (sub_nonneg.mpr hs')]
    _ ≤ _ := by simpa only [add_comm (4*s) 1] using Real.add_one_le_exp (4*s)

theorem integrable_and_integral_exp_mul_sum_sq_gaussianReal_pi_le {L : ℕ} {s : ℝ}
    (hs : 0≤s) (hs' : s≤1/4) :
    let ν := Measure.pi (fun _ : Fin L ↦ gaussianReal 0 1)
    let F (x : Fin L → ℝ) := Real.exp (s*(∑ i, (x i)^2))
    Integrable F ν ∧ (∫ x, F x ∂ν)≤Real.exp (4*s*(L:ℝ)) := by
  intro ν F
  obtain ⟨hI,hM⟩ := integrable_and_integral_gaussianReal_standard_exp_mul_sq (s:=s)
    (lt_of_le_of_lt hs' (by norm_num))
  have hEq : F = fun x ↦ ∏ i, Real.exp (s*(x i)^2) := by
    funext x
    simp only [F,Finset.mul_sum,Real.exp_sum]
  rw [hEq]
  refine ⟨Integrable.fintype_prod (fun _ ↦ hI),?_⟩
  rw [integral_fintype_prod_eq_prod (fun (_ : Fin L) (x : ℝ) ↦ Real.exp (s*x^2))]
  simp only [hM,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have h := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) (inv_sqrt_one_sub_two_mul_le_exp hs hs') L
  rwa [← Real.exp_nat_mul,mul_comm (L:ℝ)] at h

theorem sum_sq_crossoverFilteredInnovation_le {L : ℕ}
    (e : Equiv.Perm (Fin L)) (w : ℕ → ℝ) (x : Fin L → ℝ) :
    (∑ i, (crossoverFilteredInnovation e (Finset.range L) w x i)^2)≤
      (∑ j ∈ Finset.range L, |w j|)^2*(∑ i, (x i)^2) := by
  let A := ∑ j ∈ Finset.range L, |w j|
  have h (i : Fin L) : (crossoverFilteredInnovation e (Finset.range L) w x i)^2≤
      A*(∑ j ∈ Finset.range L, |w j| *(x ((e^j) i))^2) := by
    let u (j : ℕ) := Real.sqrt |w j|
    let v (j : ℕ) := Real.sqrt |w j| * |x ((e^j) i)|
    have hU (j : ℕ) : (u j)^2=|w j| := Real.sq_sqrt (abs_nonneg _)
    have hV (j : ℕ) : (v j)^2=|w j| *(x ((e^j) i))^2 := by
      simp only [v,mul_pow,Real.sq_sqrt (abs_nonneg _),sq_abs]
    have huv (j : ℕ) : u j*v j=|w j| * |x ((e^j) i)| := by
      simp only [u,v,← mul_assoc,Real.mul_self_sqrt (abs_nonneg _)]
    have hC := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range L) u v
    simp only [hU,hV,huv] at hC
    have hA : |crossoverFilteredInnovation e (Finset.range L) w x i|≤
        ∑ j ∈ Finset.range L, |w j| * |x ((e^j) i)| := by
      unfold crossoverFilteredInnovation
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun j ↦ w j*x ((e^j) i)) (Finset.range L)
    rw [← sq_abs (crossoverFilteredInnovation e (Finset.range L) w x i)]
    exact (pow_le_pow_left₀ (abs_nonneg _) hA 2).trans hC
  refine (Finset.sum_le_sum fun i _ ↦ h i).trans_eq ?_
  rw [← Finset.mul_sum,Finset.sum_comm]
  have hInner (j : ℕ) : (∑ i, |w j| *(x ((e^j) i))^2)=|w j| *(∑ i, (x i)^2) := by
    rw [← Finset.mul_sum,Equiv.sum_comp (e^j) (fun i ↦ (x i)^2)]
  simp_rw [hInner,← Finset.sum_mul]
  unfold A
  ring

theorem crossoverRankOneReferenceEnergy_le_filtered_input
    {L : ℕ} [NeZero L] (w : ℕ → ℝ) {W : ℝ} (hW : 0<W) (t : ℝ)
    (x : (Fin L → ℝ)×(Fin L → ℝ)) :
    let w' := crossoverPinnedScalarFilter L w
    crossoverRankOneReferenceEnergy w' W t x ≤
      (∑ j ∈ Finset.range L, |w' j|)^2/W*((∑ i, (x.1 i)^2)+(∑ i, (x.2 i)^2))+(L:ℝ)*t^2 := by
  intro w'
  let F (v : Fin L → ℝ) := crossoverFilteredInnovation (finRotate L).symm (Finset.range L) w' v
  let Z (v : Fin L → ℝ) (i : Fin L) := F v i/Real.sqrt W
  let S := ∑ j ∈ Finset.range L, |w' j|
  have hZ (v : Fin L → ℝ) : (∑ i, (Z v i)^2)≤S^2/W*(∑ i, (v i)^2) := by
    simp only [Z,div_pow,Real.sq_sqrt hW.le,← Finset.sum_div]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (sum_sq_crossoverFilteredInnovation_le _ _ _) hW.le
  have h0 : (∑ i, Z x.2 i)=0 := by
    unfold Z F
    rw [← Finset.sum_div,sum_crossoverPinnedScalarFiltered_zero,zero_div]
  have hShift : (∑ i, (Z x.2 i+t)^2)=(∑ i, (Z x.2 i)^2)+(L:ℝ)*t^2 := by
    have he (i : Fin L) : (Z x.2 i+t)^2=(Z x.2 i)^2+(2*t)*Z x.2 i+t^2 := by ring
    simp_rw [he,Finset.sum_add_distrib,← Finset.mul_sum,h0,mul_zero,add_zero,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change (∑ i, ((Z x.1 i)^2+(Z x.2 i+t)^2))≤_
  rw [Finset.sum_add_distrib,hShift]
  calc
    _ ≤ S^2/W*(∑ i, (x.1 i)^2)+(S^2/W*(∑ i, (x.2 i)^2)+(L:ℝ)*t^2) :=
      add_le_add (hZ _) (add_le_add (hZ _) le_rfl)
    _ = _ := by rw [mul_add,add_assoc]

theorem integrable_and_integral_exp_crossoverRankOneReferenceEnergy_le
    {L : ℕ} [NeZero L] (w : ℕ → ℝ) {W s : ℝ} (hW : 0<W) (hs : 0≤s) (t : ℝ)
    (hSmall : s*(∑ j ∈ Finset.range L, |crossoverPinnedScalarFilter L w j|)^2/W≤1/4) :
    let ν := Measure.pi (fun _ : Fin L ↦ gaussianReal 0 1)
    let S := ∑ j ∈ Finset.range L, |crossoverPinnedScalarFilter L w j|
    let E := crossoverRankOneReferenceEnergy (L:=L) (crossoverPinnedScalarFilter L w) W t
    Integrable (fun x ↦ Real.exp (s*E x)) (ν.prod ν) ∧
      (∫ x, Real.exp (s*E x) ∂ν.prod ν)≤
        Real.exp (s*(L:ℝ)*t^2+8*(s*S^2/W)*(L:ℝ)) := by
  intro ν S E
  let d := s*S^2/W
  let g (x : Fin L → ℝ) := Real.exp (d*(∑ i, (x i)^2))
  let a := Real.exp (s*(L:ℝ)*t^2)
  let f (x : (Fin L → ℝ)×(Fin L → ℝ)) := a*(g x.1*g x.2)
  obtain ⟨hI,hG⟩ := integrable_and_integral_exp_mul_sum_sq_gaussianReal_pi_le (L:=L)
    (show 0≤d by unfold d; positivity) hSmall
  have hF : Integrable f (ν.prod ν) := (hI.mul_prod hI).const_mul a
  have hDom (x : (Fin L → ℝ)×(Fin L → ℝ)) : Real.exp (s*E x)≤f x := by
    unfold f a g
    rw [← Real.exp_add,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    refine (mul_le_mul_of_nonneg_left (crossoverRankOneReferenceEnergy_le_filtered_input w hW t x) hs).trans_eq ?_
    unfold d
    ring
  have hMeas : Measurable (fun x ↦ Real.exp (s*E x)) := by
    simp only [E,crossoverRankOneReferenceEnergy,crossoverRankOneReferenceIncrement,
      ite_eq_right (show false≠true by decide),crossoverFilteredInnovation]
    fun_prop
  have hE : Integrable (fun x ↦ Real.exp (s*E x)) (ν.prod ν) := hF.mono'
    hMeas.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact hDom x)
  refine ⟨hE,(integral_mono hE hF hDom).trans ?_⟩
  have hg₀ : 0≤∫ x, g x ∂ν := integral_nonneg fun _ ↦ Real.exp_nonneg _
  change (∫ x, a*(g x.1*g x.2) ∂ν.prod ν)≤_
  rw [integral_const_mul,integral_prod_mul]
  calc
    _ ≤ a*(Real.exp (4*d*(L:ℝ))*Real.exp (4*d*(L:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hG hG hg₀ (Real.exp_nonneg _)) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; unfold a; rw [← Real.exp_add]; congr 1; ring

end NHBandPoisson
