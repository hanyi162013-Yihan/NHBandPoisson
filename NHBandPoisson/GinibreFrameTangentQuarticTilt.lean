module

public import NHBandPoisson.GinibreFrameTangentTilt
public import NHBandPoisson.GinibreGaussianClippedQuartic
public import NHBandPoisson.SquareMomentComparison

/-! A clipped quartic penalty can be included in the tangent cubic tilt
with the same extensive error in the exponent. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal

namespace NHBandPoisson

variable {k n : ℕ}

def ginibreFrameTangentClippedQuartic (ε : ℝ)
    (x : GinibreHermitianComponent k → RingIncrements (n+1)) : ℝ :=
  ∑ p : Fin (n+1) × GinibreHermitianComponent k,
    min ((ginibreFrameTangentCoordinates x p)^4) (ε^2*(ginibreFrameTangentCoordinates x p)^2)

theorem measurable_ginibreFrameTangentClippedQuartic (ε : ℝ) :
    Measurable (ginibreFrameTangentClippedQuartic (k:=k) (n:=n) ε) := by
  unfold ginibreFrameTangentClippedQuartic
  apply Finset.measurable_fun_sum
  intro p _
  have h := (EuclideanSpace.proj (𝕜:=ℝ) p).continuous.measurable.comp
    (measurable_ginibreFrameTangentCoordinates (k:=k) (n:=n))
  exact (h.pow_const 4).min ((h.pow_const 2).const_mul _)

set_option maxHeartbeats 2600000 in
theorem exists_integral_exp_ginibreFrameTangentClippedQuartic_le
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) {B : ℝ} (hB : 0≤B) :
    ∃ ε₀ C : ℝ, 0<ε₀ ∧ 0<C ∧
      ∀ {n : ℕ} {q W ε t : ℝ}, 0≤q → q≤1-δ → 0<W → 0<ε → ε≤ε₀ → 0≤t → t≤B →
      let μ := ginibrePositiveFrameTangentGaussian k n q W
      let F := ginibreFrameTangentClippedQuartic (k:=k) (n:=n) ε
      Integrable (fun x ↦ Real.exp (t*W*F x)) μ ∧
        (∫ x, Real.exp (t*W*F x) ∂μ) ≤ Real.exp (C*t*(n+1)/W) := by
  obtain ⟨D,hD,hCov⟩ := exists_ginibreFrameTangentCoordinates_covariance_bound hδ hδ'
  obtain ⟨C,hC,hQuartic⟩ := exists_integral_exp_ginibreClippedQuartic_le_uniform
  let d := (8*D*(1+B))⁻¹
  have hd : 0<d := by unfold d; positivity
  let m := (Fintype.card (GinibreHermitianComponent k):ℝ)
  refine ⟨Real.sqrt d,C*D^2*(1+m),Real.sqrt_pos.2 hd,by unfold m; positivity,?_⟩
  intro n q W ε t hq hq' hW hε hCut ht ht' μ F
  let P := Fin (n+1) × GinibreHermitianComponent k
  let v := (D/W).toNNReal
  have hv : (v:ℝ) = D/W := Real.coe_toNNReal _ (by positivity)
  have hv' : 0<v := by exact_mod_cast (show 0<(v:ℝ) by rw [hv]; positivity)
  obtain ⟨S,hS,hSD,hLaw⟩ := hCov k n hq hq' hW
  have hCut₂ : ε^2≤d :=
    (pow_le_pow_left₀ hε.le hCut 2).trans_eq (Real.sq_sqrt hd.le)
  have hSmall : 2*(t*W)*ε^2≤(4*(v:ℝ))⁻¹ := by
    rw [hv,show (4*(D/W))⁻¹=W/(4*D) by field_simp]
    calc
      _ ≤ 2*(B*W)*d := by gcongr
      _ ≤ _ := by
        unfold d
        rw [← div_eq_mul_inv]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith only [show 0≤W*D by positivity]
  have h := hQuartic hv' hS hSD ε (mul_nonneg ht hW.le) hSmall
  let G (y : EuclideanSpace ℝ P) := Real.exp (t*W*∑ p, min ((y p)^4) (ε^2*(y p)^2))
  have hm : Measurable (ginibreFrameTangentCoordinates (k:=k) (n:=n)) :=
    measurable_ginibreFrameTangentCoordinates
  have hI : Integrable G (μ.map ginibreFrameTangentCoordinates) := by rw [hLaw]; exact h.1
  refine ⟨hI.comp_measurable hm,?_⟩
  change (∫ x, G (ginibreFrameTangentCoordinates x) ∂μ)≤_
  rw [← integral_map hm.aemeasurable hI.aestronglyMeasurable,hLaw]
  refine h.2.trans (Real.exp_le_exp.mpr ?_)
  rw [hv,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  change C*(D/W)^2*(t*W)*((n+1:ℝ)*m) ≤ C*D^2*(1+m)*t*(n+1)/W
  have hM : m≤1+m := le_add_of_nonneg_left zero_le_one
  rw [show C*(D/W)^2*(t*W)*((n+1:ℝ)*m) = C*D^2*m*t*(n+1)/W by field_simp]
  gcongr

set_option maxHeartbeats 3500000 in
theorem exists_integral_exp_ginibreFrameTangentCubicQuartic_bounds
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) {B : ℝ} (hB : 0≤B) :
    ∃ ε₀ C : ℝ, 0<ε₀ ∧ 0<C ∧
      ∀ {n : ℕ}, 3≤n+1 → ∀ {q W ε s t : ℝ}, 0≤q → q≤1-δ → 0<W → 0<ε → ε≤ε₀ →
        |s|≤B → 0≤t → t≤B →
      let μ := ginibrePositiveFrameTangentGaussian (k+1) n q W
      let F := ginibreFrameTangentClippedRemainder (k:=k) (n:=n) ε q
      let G := ginibreFrameTangentClippedQuartic (k:=k+1) (n:=n) ε
      Integrable (fun x ↦ Real.exp (s*W*F x+t*W*G x)) μ ∧
        (∫ x, Real.exp (s*W*F x+t*W*G x) ∂μ)≤Real.exp (C*(|s|+t)*(n+1)/W) := by
  obtain ⟨a,A,ha,hA,hCubic⟩ := exists_integral_exp_ginibreFrameTangentClippedRemainder_bounds
    hδ hδ' k (2*B)
  obtain ⟨b,D,hb,hD,hQuartic⟩ :=
    exists_integral_exp_ginibreFrameTangentClippedQuartic_le hδ hδ' (k+1) (show 0≤2*B by positivity)
  refine ⟨min a b,A+D,lt_min ha hb,by positivity,?_⟩
  intro n hn q W ε s t hq hq' hW hε hCut hs ht ht' μ F G
  let f (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)) := Real.exp (s*W*F x)
  let g (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)) := Real.exp (t*W*G x)
  have hsa : |s|≤2*B := hs.trans (by linarith)
  have hs₂ : |2*s|≤2*B := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; gcongr
  have ht₂ : 2*t≤2*B := by linarith
  have hA₁ := hCubic hn hq hq' hW hε (hCut.trans (min_le_left _ _)) hsa
  have hA₂ := hCubic hn hq hq' hW hε (hCut.trans (min_le_left _ _)) hs₂
  have hD₂ := hQuartic (n:=n) (t:=2*t) hq hq' hW hε (hCut.trans (min_le_right _ _)) (by positivity) ht₂
  have hf₂ (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)) :
      (f x)^2 = Real.exp ((2*s)*W*F x) := by unfold f; rw [pow_two,← Real.exp_add]; congr 1; ring
  have hg₂ (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)) :
      (g x)^2 = Real.exp ((2*t)*W*G x) := by unfold g; rw [pow_two,← Real.exp_add]; congr 1; ring
  have hfM : AEStronglyMeasurable f μ := hA₁.1.aestronglyMeasurable
  have hFS : Integrable (fun x ↦ (f x)^2) μ := by simp_rw [hf₂]; exact hA₂.1
  have hf : MemLp f 2 μ := (memLp_two_iff_integrable_sq hfM).mpr hFS
  have hgM : Measurable g := Real.continuous_exp.measurable.comp
    ((measurable_ginibreFrameTangentClippedQuartic ε).const_mul _)
  have hg : MemLp g 2 μ := (memLp_two_iff_integrable_sq hgM.aestronglyMeasurable).mpr
    (by simpa only [hg₂] using hD₂.1)
  have hi := hf.integrable_mul hg
  have h := integral_mul_norm_le_sqrt_integral_sq hf hg
  have hfN (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)) : ‖f x‖ = f x :=
    Real.norm_of_nonneg (Real.exp_nonneg _)
  have hgN (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)) : ‖g x‖ = g x :=
    Real.norm_of_nonneg (Real.exp_nonneg _)
  simp_rw [hfN,hgN,hf₂,hg₂] at h
  simp only [Real.exp_add]
  refine ⟨hi,h.trans ?_⟩
  have hUp := mul_le_mul (Real.sqrt_le_sqrt hA₂.2.2) (Real.sqrt_le_sqrt hD₂.2)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine hUp.trans ?_
  simp only [Real.sqrt_eq_rpow,← Real.exp_mul,← Real.exp_add,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply Real.exp_le_exp.mpr
  have eA : A*(2*|s|)*(n+1)/W*(1/2) = A*|s| *(n+1)/W := by ring
  have eD : D*(2*t)*(n+1)/W*(1/2) = D*t*(n+1)/W := by ring
  rw [eA,eD,← add_div,← add_mul]
  gcongr
  nlinarith only [mul_nonneg hA.le ht,mul_nonneg hD.le (abs_nonneg s)]

end NHBandPoisson
