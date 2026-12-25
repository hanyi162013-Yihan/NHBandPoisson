module

public import NHBandPoisson.CrossoverArcCompanionAngularMarginal

/-! The positive part after angular integration obeys the same exceptional
chart estimate as the signed integral. Its divided difference is a bounded
test of the positive increments alone. -/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "X" => Fin l → ℝ
local notation "V" => Fin l → ℝ × ℝ

def crossoverArcCompanionMarginalMass (k : ℕ) (a g : J → ℂ) (w gauge : ℂ) (S : ℤ → Set V) : ℝ :=
  (∫ x : X,max (crossoverArcCompanionAngularMarginal k a g w gauge S x).re 0)/
    crossoverRankOnePhysicalNormalization l k 0

private theorem angularMarginal_test_pair (hl : 3≤l+1) (k : ℕ) (a g : J → ℂ)
    (w gauge : ℂ) {ε ρ : ℝ} (hρ : 2*ε≤ρ) (hπ : ρ≤Real.pi)
    (hTop : ∀ (D : Finset J) (m : ℤ), (∫⁻ v,crossoverArcCompanionDefectSector ε D k a g w gauge m v) ≠ ⊤)
    (f : X → ℂ) (hf : Measurable f) (hf₁ : ∀ x, ‖f x‖≤1) :
    let P := crossoverPinnedRankOnePrincipalChart (l:=l)
    let R := fun m ↦ crossoverPinnedRankOneRegularChart (l:=l) m ρ
    let C := (crossoverRankOnePhysicalNormalization l k 0:ℂ)
    let t (_ : ℤ) (v : V) := f (fun i ↦ (v i).1)
    ∀ S ∈ ({P,R} : Set (ℤ → Set V)),
      Integrable (fun x ↦ crossoverArcCompanionAngularMarginal k a g w gauge S x*f x) volume ∧
      (∫ x,crossoverArcCompanionAngularMarginal k a g w gauge S x*f x)=
        C*crossoverArcCompanionChartIntegral k a g w gauge t S := by
  intro P R C t S hS
  apply integrable_crossoverArcCompanionAngularMarginal_mul_test
  intro m _
  have hEval : Measurable (fun v : V ↦ fun i ↦ (v i).1) := measurable_pi_iff.mpr fun i ↦
    measurable_fst.comp (measurable_pi_apply i)
  let F (v : V) := crossoverArcCompanionPinnedSignedFactor m k a g w gauge v*t m v
  have hP : Integrable ((P m).indicator F) volume :=
    (integrable_and_norm_integral_crossoverArcCompanionPrincipal_sub_regular_le hl m k a g w gauge
      hρ hπ (t m) (hf.comp hEval) (fun v ↦ hf₁ _) (fun D ↦ hTop D m)).1
  rcases hS with rfl | hS
  · exact hP
  · have hSR : S=R := hS
    subst S
    have hR := hP.indicator (measurableSet_crossoverPinnedRankOneRegularChart m ρ)
    rwa [indicator_indicator,inter_eq_left.mpr (crossoverPinnedRankOneRegularChart_subset_principal hπ m)] at hR

theorem integrable_crossoverArcCompanionMarginal_positivePart (hl : 3≤l+1) (k : ℕ)
    (a g : J → ℂ) (w gauge : ℂ) {ε ρ : ℝ} (hρ : 2*ε≤ρ) (hπ : ρ≤Real.pi)
    (hTop : ∀ (D : Finset J) (m : ℤ), (∫⁻ v,crossoverArcCompanionDefectSector ε D k a g w gauge m v) ≠ ⊤)
    {S : ℤ → Set V} (hS : S=crossoverPinnedRankOnePrincipalChart ∨ S=fun m ↦ crossoverPinnedRankOneRegularChart m ρ) :
    Integrable (fun x ↦ max (crossoverArcCompanionAngularMarginal k a g w gauge S x).re 0) volume := by
  have hMem : S∈({crossoverPinnedRankOnePrincipalChart, fun m ↦ crossoverPinnedRankOneRegularChart m ρ} : Set (ℤ→Set V)) := by
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hS
  have h := (angularMarginal_test_pair hl k a g w gauge hρ hπ hTop (fun _ ↦ 1)
    measurable_const (by simp) S hMem).1
  simp only [mul_one] at h
  exact (Complex.reCLM.integrable_comp h).pos_part

theorem abs_crossoverArcCompanionMarginalMass_sub_regular_le (hl : 3≤l+1) (k : ℕ)
    (a g : J → ℂ) (w gauge : ℂ) {ε ρ : ℝ} (hρ : 2*ε≤ρ) (hπ : ρ≤Real.pi)
    (hTop : ∀ (D : Finset J) (m : ℤ), (∫⁻ v,crossoverArcCompanionDefectSector ε D k a g w gauge m v) ≠ ⊤) :
    |crossoverArcCompanionMarginalMass k a g w gauge crossoverPinnedRankOnePrincipalChart-
      crossoverArcCompanionMarginalMass k a g w gauge (fun m ↦ crossoverPinnedRankOneRegularChart m ρ)| ≤
        (2/3)*crossoverArcCompanionDefectSum l k a g w gauge ε := by
  let P := crossoverPinnedRankOnePrincipalChart (l:=l)
  let R := fun m ↦ crossoverPinnedRankOneRegularChart (l:=l) m ρ
  let A := crossoverArcCompanionAngularMarginal k a g w gauge P
  let Z := crossoverArcCompanionAngularMarginal k a g w gauge R
  let t (x : X) := (max (A x).re 0-max (Z x).re 0)/((A x).re-(Z x).re)
  let f (x : X) := (t x:ℂ)
  have hA : Measurable A := measurable_crossoverArcCompanionAngularMarginal hl k a g w gauge
    measurableSet_crossoverPinnedRankOnePrincipalChart
  have hZ : Measurable Z := measurable_crossoverArcCompanionAngularMarginal hl k a g w gauge
    (fun m ↦ measurableSet_crossoverPinnedRankOneRegularChart m ρ)
  have hAr := Complex.continuous_re.measurable.comp hA
  have hZr := Complex.continuous_re.measurable.comp hZ
  have hf : Measurable f := Complex.continuous_ofReal.measurable.comp
    (((hAr.max measurable_const).sub (hZr.max measurable_const)).div (hAr.sub hZr))
  have hf₁ (x : X) : ‖f x‖≤1 := by
    rw [show ‖f x‖=|t x| from Complex.norm_real _,abs_div]
    exact div_le_one_of_le₀ (abs_max_sub_max_le_abs _ _ 0) (abs_nonneg _)
  have hPt (x : X) : max (A x).re 0-max (Z x).re 0 = (A x*f x-Z x*f x).re := by
    simp only [f,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,← sub_mul]
    by_cases h : (A x).re=(Z x).re
    · simp [h]
    · exact (mul_div_cancel₀ _ (sub_ne_zero.mpr h)).symm
  let C := crossoverRankOnePhysicalNormalization l k 0
  let T (m : ℤ) (v : V) := f (fun i ↦ (v i).1)
  let I := crossoverArcCompanionChartIntegral k a g w gauge T
  have hTest := angularMarginal_test_pair hl k a g w gauge hρ hπ hTop f hf hf₁
  obtain ⟨hp,hp'⟩ := hTest P (Set.mem_insert _ _)
  obtain ⟨hz,hz'⟩ := hTest R (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hIntP := integrable_crossoverArcCompanionMarginal_positivePart hl k a g w gauge hρ hπ hTop (Or.inl (rfl : P=_))
  have hIntR := integrable_crossoverArcCompanionMarginal_positivePart hl k a g w gauge hρ hπ hTop (Or.inr (rfl : R=_))
  have hInt : (∫ x,max (A x).re 0)-(∫ x,max (Z x).re 0)=C*(I P-I R).re := by
    rw [← integral_sub hIntP hIntR]
    change (∫ x, max (A x).re 0 - max (Z x).re 0)=_
    rw [integral_congr_ae (ae_of_all _ hPt)]
    have hd : Integrable (fun x ↦ A x*f x-Z x*f x) volume := hp.sub hz
    have hRe : (∫ x,(A x*f x-Z x*f x).re)=(∫ x,A x*f x-Z x*f x).re := integral_re hd
    rw [hRe,integral_sub (f:=fun x ↦ A x*f x) (g:=fun x ↦ Z x*f x) hp hz]
    change ((∫ x,crossoverArcCompanionAngularMarginal k a g w gauge P x*f x)-
      (∫ x,crossoverArcCompanionAngularMarginal k a g w gauge R x*f x)).re=_
    rw [hp',hz',← mul_sub,Complex.re_ofReal_mul]
  have hC : 0<C := crossoverRankOnePhysicalNormalization_pos (δ:=1) zero_lt_one le_rfl l k 0 (by norm_num)
  change |(∫ x,max (A x).re 0)/C-(∫ x,max (Z x).re 0)/C|≤_
  rw [← sub_div,hInt,mul_div_cancel_left₀ _ hC.ne']
  refine (Complex.abs_re_le_norm _).trans ?_
  apply norm_crossoverArcCompanionChartIntegral_sub_regular_le hl k a g w gauge hρ hπ T _ _ hTop
  · intro m
    exact hf.comp (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i))
  · exact fun _ _ ↦ hf₁ _

def crossoverArcCompanionMarginalNegativeMass (k : ℕ) (a g : J → ℂ) (w gauge : ℂ)
    (S : ℤ → Set V) : ℝ :=
  (∫ x : X, max (-(crossoverArcCompanionAngularMarginal k a g w gauge S x).re) 0) /
    crossoverRankOnePhysicalNormalization l k 0

theorem crossoverArcCompanionMarginalNegativeMass_nonneg (k : ℕ) (a g : J → ℂ)
    (w gauge : ℂ) (S : ℤ → Set V) :
    0 ≤ crossoverArcCompanionMarginalNegativeMass k a g w gauge S :=
  div_nonneg (integral_nonneg (fun _ ↦ le_max_right _ _))
    (crossoverRankOnePhysicalNormalization_pos (δ := 1) zero_lt_one le_rfl l k 0 (by norm_num)).le

theorem crossoverArcCompanionPrincipalMarginalMass_eq_signed_add_negative
    (hl : 3 ≤ l + 1) (k : ℕ) (a g : J → ℂ) (w gauge : ℂ) {ε ρ : ℝ}
    (hρ : 2 * ε ≤ ρ) (hπ : ρ ≤ Real.pi)
    (hTop : ∀ (D : Finset J) (m : ℤ),
      (∫⁻ v, crossoverArcCompanionDefectSector ε D k a g w gauge m v) ≠ ⊤) :
    let P := crossoverPinnedRankOnePrincipalChart (l := l)
    crossoverArcCompanionMarginalMass k a g w gauge P =
      (crossoverArcCompanionChartIntegral k a g w gauge (fun _ _ ↦ 1) P).re +
        crossoverArcCompanionMarginalNegativeMass k a g w gauge P := by
  intro P
  let A := crossoverArcCompanionAngularMarginal k a g w gauge P
  let C := crossoverRankOnePhysicalNormalization l k 0
  let I := crossoverArcCompanionChartIntegral k a g w gauge (fun _ _ ↦ 1) P
  obtain ⟨hA,hI⟩ := angularMarginal_test_pair hl k a g w gauge hρ hπ hTop
    (fun _ ↦ 1) measurable_const (by simp) P (Set.mem_insert _ _)
  simp only [mul_one] at hA hI
  change Integrable A volume at hA
  change (∫ x, A x) = (C : ℂ) * I at hI
  have hReal : (∫ x, (A x).re) = C * I.re := by
    have h : (∫ x, (A x).re) = (∫ x, A x).re := integral_re hA
    rw [h,hI,Complex.re_ofReal_mul]
  have hInt : Integrable (fun x ↦ (A x).re) volume := Complex.reCLM.integrable_comp hA
  have hSplit : (∫ x, max (A x).re 0) = (∫ x, (A x).re) + ∫ x, max (-(A x).re) 0 := by
    have hn : Integrable (fun x ↦ max (-(A x).re) 0) volume := hInt.neg.pos_part
    rw [← integral_add hInt hn]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      change max (A x).re 0 = (A x).re + max (-(A x).re) 0
      rcases le_total 0 (A x).re with hx | hx
      · rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),add_zero]
      · rw [max_eq_right hx,max_eq_left (neg_nonneg.mpr hx),add_neg_cancel])
  have hC : C ≠ 0 :=
    (crossoverRankOnePhysicalNormalization_pos (δ := 1) zero_lt_one le_rfl l k 0 (by norm_num)).ne'
  change (∫ x, max (A x).re 0) / C = I.re + (∫ x, max (-(A x).re) 0) / C
  rw [hSplit,hReal,add_div,mul_div_cancel_left₀ _ hC]

/-- If the principal angular marginal is nonnegative, a bounded
positive test of the free log increments passes through the signed chart. -/
theorem lintegral_crossoverArcCompanionAngularMarginal_principal_mul_test
    (hl : 3≤l+1) (k : ℕ) (a g : J→ℂ) (w gauge : ℂ)
    {ε ρ : ℝ} (hρ : 2*ε≤ρ) (hπ : ρ≤Real.pi)
    (hTop : ∀ (D : Finset J) (m : ℤ), (∫⁻ v,crossoverArcCompanionDefectSector ε D k a g w gauge m v) ≠ ⊤)
    (hPos : ∀ᵐ x : X,0≤(crossoverArcCompanionAngularMarginal k a g w gauge
      crossoverPinnedRankOnePrincipalChart x).re)
    (φ : X→ℝ) (hφ : Measurable φ) (hφ₀ : ∀ x,0≤φ x) (hφ₁ : ∀ x,φ x≤1) :
    let A := crossoverArcCompanionAngularMarginal k a g w gauge crossoverPinnedRankOnePrincipalChart
    let f (_ : ℤ) (x : V) := Complex.ofReal (φ (fun i ↦ (x i).1))
    (∫⁻ x,ENNReal.ofReal (φ x)*ENNReal.ofReal (A x).re)=
      ENNReal.ofReal (crossoverRankOnePhysicalNormalization l k 0*
        (crossoverArcCompanionChartIntegral k a g w gauge f crossoverPinnedRankOnePrincipalChart).re) := by
  intro A f
  let gφ (x : X) := Complex.ofReal (φ x)
  have hgφ : Measurable gφ := Complex.continuous_ofReal.measurable.comp hφ
  have hB (x : X) : ‖gφ x‖≤1 := by
    change ‖(φ x:ℂ)‖≤1
    rw [Complex.norm_real,Real.norm_of_nonneg (hφ₀ x)]
    exact hφ₁ x
  obtain ⟨hA,hI⟩ := angularMarginal_test_pair hl k a g w gauge hρ hπ hTop gφ hgφ hB
    crossoverPinnedRankOnePrincipalChart (Set.mem_insert _ _)
  have hEq (x : X) : (A x*gφ x).re=φ x*(A x).re := by
    simp only [gφ,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_comm]
  have hNN : ∀ᵐ x ∂(volume : Measure X),0≤(A x*gφ x).re := by
    filter_upwards [hPos] with x hx
    rw [hEq]
    exact mul_nonneg (hφ₀ x) hx
  have hRe : Integrable (fun x ↦ (A x*gφ x).re) volume := Complex.reCLM.integrable_comp hA
  simp_rw [← ENNReal.ofReal_mul (hφ₀ _),← hEq]
  rw [← ofReal_integral_eq_lintegral_ofReal hRe hNN]
  congr 1
  calc
    (∫ x, (A x*gφ x).re) = (∫ x, A x*gφ x).re :=
      integral_re (f := fun x ↦ A x*gφ x) hA
    _ = _ := by
      change (∫ x, A x*gφ x) =
        (crossoverRankOnePhysicalNormalization l k 0:ℂ) *
          crossoverArcCompanionChartIntegral k a g w gauge f crossoverPinnedRankOnePrincipalChart at hI
      rw [hI,Complex.re_ofReal_mul]

end NHBandPoisson
