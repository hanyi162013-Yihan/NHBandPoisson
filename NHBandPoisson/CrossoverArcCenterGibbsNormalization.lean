module

public import NHBandPoisson.CrossoverArcCenterGibbsTiltMoments
public import NHBandPoisson.CrossoverScalarFrameLimit

/-! Uniform nondegeneracy of the full Gibbs normalizer at bounded aspect
ratio. A fixed amplitude cube with Gaussian mass at least one half
and a negative moment on that cube suffice. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

private theorem lower_integral_exp_of_cube {X : Type*} [MeasurableSpace X]
    (Q : Measure X) [IsProbabilityMeasure Q] {U : X→ℝ}
    (hI : Integrable (fun x ↦ Real.exp (U x)) Q) {S : Set X} (hS : MeasurableSet S)
    (hMass : 1/2≤Q.real S) {M : ℝ} (hM : 0<M)
    (hNegI : Integrable (S.indicator (fun x ↦ Real.exp (-U x))) Q)
    (hNeg : (∫ x,S.indicator (fun x ↦ Real.exp (-U x)) x ∂Q)≤M) :
    1/(4*M)≤∫ x,Real.exp (U x) ∂Q := by
  let a := 1/(2*M)
  let H := S.indicator (fun x ↦ Real.exp (-U x))
  let J := S.indicator (fun _ : X ↦ 2*a)
  have hJ : Integrable J Q := (integrable_const _).indicator hS
  have hPt (x) : J x≤Real.exp (U x)+a^2*H x := by
    by_cases hx : x∈S
    · simp only [J,H,Set.indicator_of_mem hx,Real.exp_neg]
      have hh := sq_nonneg (Real.exp (U x)-a)
      apply le_of_mul_le_mul_right (a:=Real.exp (U x)) _ (Real.exp_pos _)
      rw [add_mul,mul_assoc (a^2),inv_mul_cancel₀ (Real.exp_pos _).ne',mul_one]
      nlinarith only [hh]
    · simp [J,H,hx,(Real.exp_pos _).le]
  have h := integral_mono hJ (hI.add (hNegI.const_mul _)) hPt
  have hJval : (∫ x,J x ∂Q)=Q.real S*(2*a) := by simp [J,integral_indicator hS,smul_eq_mul]
  simp only [Pi.add_apply] at h
  rw [hJval,integral_add hI (hNegI.const_mul _),integral_const_mul] at h
  have ha : 0≤a := by unfold a; positivity
  have hl : a≤Q.real S*(2*a) := by nlinarith only [mul_le_mul_of_nonneg_right hMass ha]
  have hd := mul_le_mul_of_nonneg_left hNeg (sq_nonneg a)
  have hval : a-a^2*M=1/(4*M) := by unfold a; field_simp; ring
  linarith only [hval,h,hl,hd]

theorem exists_crossoverArcCenterGibbsNormalization_lower (T : ℝ) :
    ∃ c W₀ : ℝ, 0<c ∧ ∀ l : ℕ, 3≤l+1 → ∀ {W : ℝ}, 0<W → W₀≤W → (l+1:ℝ)/W≤T →
      let Q := (quadraticRingGaussianIncrementLaw 0 W l : Measure (RingIncrements (l+1)))
      let U := ringGibbsLogRatio (ℓ:=l+1) 0 W (fun _ ↦ 0)
      Integrable (fun x ↦ Real.exp (U x)) Q ∧ c≤∫ x,Real.exp (U x) ∂Q := by
  obtain ⟨r,C,hr,hC,H⟩ := exists_integral_cube_exp_crossoverArcCenterGibbsTilt_le (P:=1) zero_lt_one
  let b := r^2/9
  have hb : 0<b := by unfold b; positivity
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 b hb).const_mul (2*T)
  obtain ⟨W₀,h₀⟩ := eventually_atTop.mp (ht.eventually_le_const (by norm_num : (2*T)*0<(1/2:ℝ)))
  let M := Real.exp (C*T)
  refine ⟨1/(4*M),W₀,by unfold M; positivity,?_⟩
  intro l hl W hW hWidth htime Q U
  let S := incrementCube (l+1) r
  have hs : MeasurableSet S := measurableSet_incrementCube _ _
  have hL : ((l+1:ℕ):ℝ)≤T*W := by simpa using (div_le_iff₀ hW).mp htime
  have htail := measureReal_quadraticRingGaussianIncrementLaw_cube_compl_le
    (q:=0) (δ:=1) le_rfl zero_lt_one le_rfl (by norm_num) hW hr.le l
  have he : Q.real Sᶜ≤1/2 := by
    refine htail.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by norm_num : 0≤(2:ℝ)))
      (Real.exp_nonneg _)).trans ?_)
    convert h₀ W hWidth using 1
    simp [b]
    ring_nf
  have hMass := measureReal_add_measureReal_compl (μ:=Q) hs
  have hmass : (1/2:ℝ)≤Q.real S := by rw [probReal_univ] at hMass; linarith
  have hI : Integrable (fun x ↦ Real.exp (U x)) Q :=
    (ringGibbsLogRatio_tilt_eq_density (q:=0) (δ:=1) (L:=0) le_rfl zero_lt_one le_rfl (by norm_num)
      hW (half_pos hW) l (H:=fun _ ↦ 0) measurable_const (by simp)).1
  obtain ⟨hi,hb'⟩ := H l hl hW hr le_rfl (-1) (by norm_num)
  simp only [neg_one_mul] at hi hb'
  refine ⟨hI,lower_integral_exp_of_cube Q hI hs hmass (Real.exp_pos _) hi (hb'.trans ?_)⟩
  exact Real.exp_le_exp.mpr (by simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left htime hC.le)

end NHBandPoisson
