module

public import NHBandPoisson.GinibreFrameTangentRowSplit
public import NHBandPoisson.QuadraticRingWeightedComponentPrefix

/-! With the leading rows frozen, a complex weighted shear prefix has
the same length-uniform bound as each of its real Gaussian components. -/

@[expose] public noncomputable section

open MeasureTheory Matrix

namespace NHBandPoisson

variable {k n : ℕ}
local notation "I" => Fin (n+1)
local notation "D" => Fin k
local notation "R" => GinibreTangentShearComponent k
local notation "T" => RingIncrements (n+1)
local notation "M" => Matrix D D ℂ

def ginibreTangentConjugateShearRow (x : R → T) (i : I) (j : D) : ℂ :=
  ⟨(x (.inl j)).val i / Real.sqrt 2, -(x (.inr j)).val i / Real.sqrt 2⟩

theorem sum_ginibreTangentConjugateShearRow (x : R → T) :
    (∑ i, ginibreTangentConjugateShearRow x i) = 0 := by
  funext j
  simp only [Finset.sum_apply,Pi.zero_apply]
  apply Complex.ext
  · rw [Complex.re_sum,Complex.zero_re]
    change (∑ i, (x (.inl j)).val i/Real.sqrt 2)=0
    have h : (∑ i, (x (.inl j)).val i)=0 := (x (.inl j)).property
    rw [← Finset.sum_div,h,zero_div]
  · rw [Complex.im_sum,Complex.zero_im]
    change (∑ i, -(x (.inr j)).val i/Real.sqrt 2)=0
    have h : (∑ i, (x (.inr j)).val i)=0 := (x (.inr j)).property
    rw [← Finset.sum_div,Finset.sum_neg_distrib,h,neg_zero,zero_div]

def ginibreWeightedShearReal (E : I → M) (j : D) (r : R) (i : I) : ℝ :=
  (Sum.elim (fun b ↦ (E i b j).re) (fun b ↦ (E i b j).im) r) / Real.sqrt 2

def ginibreWeightedShearImag (E : I → M) (j : D) (r : R) (i : I) : ℝ :=
  (Sum.elim (fun b ↦ (E i b j).im) (fun b ↦ -(E i b j).re) r) / Real.sqrt 2

theorem ginibreTangentConjugateShearRow_vecMul_re_im
    (E : I → M) (x : R → T) (i : I) (j : D) :
    let z := (ginibreTangentConjugateShearRow x i ᵥ* E i) j
    z.re = (∑ r, ginibreWeightedShearReal E j r i * (x r).val i) ∧
    z.im = (∑ r, ginibreWeightedShearImag E j r i * (x r).val i) := by
  intro z
  change ((∑ b, ginibreTangentConjugateShearRow x i b * E i b j) : ℂ).re = _ ∧
    ((∑ b, ginibreTangentConjugateShearRow x i b * E i b j) : ℂ).im = _
  simp only [Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
    ginibreTangentConjugateShearRow,ginibreWeightedShearReal,ginibreWeightedShearImag,
    Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,← Finset.sum_add_distrib]
  constructor <;> apply Finset.sum_congr rfl <;> intro b _ <;> ring

def ginibreWeightedShearPrefixEnvelope (E : I → M) (j : D) (x : R → T) : ℝ :=
  quadraticRingWeightedComponentPrefixSize (ginibreWeightedShearReal E j) x +
    quadraticRingWeightedComponentPrefixSize (ginibreWeightedShearImag E j) x

theorem ginibreWeightedShearPrefixEnvelope_nonneg (E : I → M) (j : D) (x : R → T) :
    0≤ginibreWeightedShearPrefixEnvelope E j x :=
  add_nonneg (quadraticRingWeightedComponentPrefixSize_nonneg _ _)
    (quadraticRingWeightedComponentPrefixSize_nonneg _ _)

theorem norm_ginibreWeightedShear_prefix_le (E : I → M) (j : D) (x : R → T) (m : I) :
    ‖∑ i ∈ prefixBonds m, (ginibreTangentConjugateShearRow x i ᵥ* E i) j‖ ≤
      ginibreWeightedShearPrefixEnvelope E j x := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.re_sum,Complex.im_sum,ginibreTangentConjugateShearRow_vecMul_re_im]
  exact add_le_add (abs_sum_weightedComponent_prefix_le _ _ _) (abs_sum_weightedComponent_prefix_le _ _ _)

theorem norm_ginibreWeightedShear_sum_le (E : I → M) (j : D) (x : R → T) :
    ‖∑ i, (ginibreTangentConjugateShearRow x i ᵥ* E i) j‖ ≤ ginibreWeightedShearPrefixEnvelope E j x := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.re_sum,Complex.im_sum,ginibreTangentConjugateShearRow_vecMul_re_im]
  exact add_le_add (abs_sum_weightedComponent_le _ _) (abs_sum_weightedComponent_le _ _)

set_option maxHeartbeats 2500000 in
theorem exists_ginibreWeightedShearPrefixEnvelope_evenMoments
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k p : ℕ) :
    ∃ K > (0:ℝ), ∀ {q W : ℝ}, 0≤q → q≤1-δ → 0<W →
      ∀ (n : ℕ) (E : Fin (n+1) → Matrix (Fin k) (Fin k) ℂ) (j : Fin k) {A : ℝ},
      0<A → (∀ i a, ‖E i a j‖≤A) →
      let μ := Measure.pi (fun _ : GinibreTangentShearComponent k ↦
        (quadraticRingGaussianIncrementLaw q W n : Measure (RingIncrements (n+1))))
      let G := ginibreWeightedShearPrefixEnvelope E j
      Integrable (fun x ↦ (G x)^((p+1)*2)) μ ∧
        (∫ x, (G x)^((p+1)*2) ∂μ) ≤ K*(A*Real.sqrt ((n+1:ℝ)/W))^((p+1)*2) := by
  obtain ⟨K,hK,hMom⟩ := exists_quadraticRingWeightedComponentPrefixSize_evenMoments hδ hδ' p
  let m := (p+1)*2
  let C := K*(Fintype.card (GinibreTangentShearComponent k):ℝ)^m
  refine ⟨1+2^m*C,by unfold C; positivity,?_⟩
  intro q W hq hq' hW n E j A hA hE μ G
  let U := GinibreTangentShearComponent k → RingIncrements (n+1)
  let F := quadraticRingWeightedComponentPrefixSize (ginibreWeightedShearReal E j)
  let H := quadraticRingWeightedComponentPrefixSize (ginibreWeightedShearImag E j)
  let a := A*Real.sqrt ((n+1:ℝ)/W)
  have hs : (1:ℝ)≤Real.sqrt 2 := (Real.sqrt_le_sqrt (by norm_num : (1:ℝ)≤2)).trans_eq'
    Real.sqrt_one
  have hb (z b : ℝ) (h : |z|≤b) (h' : b≤A) : |z/Real.sqrt 2|≤A := by
    rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_self (abs_nonneg _) hs).trans (h.trans h')
  have hF := hMom hq hq' hW n (ginibreWeightedShearReal E j) hA (fun r i ↦ by
    cases r with
    | inl b => exact hb _ _ (Complex.abs_re_le_norm _) (hE i b)
    | inr b => exact hb _ _ (Complex.abs_im_le_norm _) (hE i b))
  have hH := hMom hq hq' hW n (ginibreWeightedShearImag E j) hA (fun r i ↦ by
    cases r with
    | inl b => exact hb _ _ (Complex.abs_im_le_norm _) (hE i b)
    | inr b =>
      have hNeg : |-(E i b j).re|≤‖E i b j‖ := by rw [abs_neg]; exact Complex.abs_re_le_norm _
      exact hb _ _ hNeg (hE i b))
  let V (x : U) := (2:ℝ)^(m-1)*((F x)^m+(H x)^m)
  have hDom (x : U) : (G x)^m≤V x := by
    let v : Fin 2 → ℝ := ![F x,H x]
    have hm : m-1+1=m := by unfold m; omega
    have hv (i : Fin 2) : 0≤v i := by
      fin_cases i
      · change 0≤F x
        exact quadraticRingWeightedComponentPrefixSize_nonneg _ _
      · change 0≤H x
        exact quadraticRingWeightedComponentPrefixSize_nonneg _ _
    have h := pow_sum_le_card_mul_sum_pow (s:=Finset.univ) (f:=v) (fun i _ ↦ hv i) (m-1)
    rw [hm,Finset.card_univ,Fintype.card_fin,Fin.sum_univ_two,Fin.sum_univ_two] at h
    exact h
  have hV : Integrable V μ := (hF.1.add hH.1).const_mul _
  have hFMeas : Measurable F := measurable_quadraticRingWeightedComponentPrefixSize_fixed _
  have hHMeas : Measurable H := measurable_quadraticRingWeightedComponentPrefixSize_fixed _
  have hG : Measurable G := hFMeas.add hHMeas
  have hGI : Integrable (fun x ↦ (G x)^m) μ := hV.mono' (hG.pow_const m).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (ginibreWeightedShearPrefixEnvelope_nonneg E j x) _)]
      exact hDom x)
  refine ⟨hGI,(integral_mono hGI hV hDom).trans ?_⟩
  unfold V
  rw [integral_const_mul,integral_add hF.1 hH.1]
  have hPow : (2:ℝ)^m = 2^(m-1)*2 := by
    have hm : m-1+1=m := by unfold m; omega
    exact hm ▸ pow_succ (2:ℝ) (m-1)
  calc
    _ ≤ (2:ℝ)^(m-1)*(C*a^m+C*a^m) := mul_le_mul_of_nonneg_left (add_le_add hF.2 hH.2) (by positivity)
    _ = (2:ℝ)^m*C*a^m := by rw [hPow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

end NHBandPoisson
