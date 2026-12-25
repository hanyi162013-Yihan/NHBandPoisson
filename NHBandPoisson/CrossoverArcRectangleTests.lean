module

public import NHBandPoisson.PlanarRectangleLayer
public import NHBandPoisson.CrossoverArcScaledCutoff
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.MeanValue

/-! Smooth exterior approximations of rectangle indicators with
uniform area and Wirtinger derivative bounds. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal NNReal

namespace NHBandPoisson

def crossoverIntervalExteriorTest (a b r x : ℝ) : ℝ :=
  Real.smoothTransition ((x-a+r)/r)*Real.smoothTransition ((b+r-x)/r)

def crossoverRectangleExteriorTest (a b c d r : ℝ) (z : ℂ) : ℂ :=
  (crossoverIntervalExteriorTest a b r z.re*crossoverIntervalExteriorTest c d r z.im:ℝ)

theorem contDiff_crossoverRectangleExteriorTest (a b c d r : ℝ) :
    ContDiff ℝ 1 (crossoverRectangleExteriorTest a b c d r) := by
  have hI (a b : ℝ) : ContDiff ℝ 1 (crossoverIntervalExteriorTest a b r) :=
    (Real.smoothTransition.contDiff.comp (((contDiff_id.sub contDiff_const).add contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  unfold crossoverRectangleExteriorTest
  exact Complex.ofRealCLM.contDiff.comp
    (((hI a b).comp Complex.reCLM.contDiff).mul ((hI c d).comp Complex.imCLM.contDiff))

private theorem crossoverIntervalExteriorTest_nonneg_le_one (a b r x : ℝ) :
    0≤crossoverIntervalExteriorTest a b r x ∧ crossoverIntervalExteriorTest a b r x≤1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul _)⟩

theorem crossoverRectangleExteriorTest_norm_le_one (a b c d r : ℝ) (z : ℂ) :
    ‖crossoverRectangleExteriorTest a b c d r z‖≤1 := by
  obtain ⟨h₀,h₁⟩ := crossoverIntervalExteriorTest_nonneg_le_one a b r z.re
  obtain ⟨h₂,h₃⟩ := crossoverIntervalExteriorTest_nonneg_le_one c d r z.im
  rw [crossoverRectangleExteriorTest,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg h₀ h₂)]
  exact (mul_le_mul h₁ h₃ h₂ zero_le_one).trans_eq (one_mul _)

private theorem crossoverIntervalExteriorTest_eq_one (a b r : ℝ) (hr : 0 < r)
    {x : ℝ} (hx : x∈Icc a b) :
    crossoverIntervalExteriorTest a b r x=1 := by
  unfold crossoverIntervalExteriorTest
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hr).mpr (by linarith only [hx.1])),
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hr).mpr (by linarith only [hx.2])),one_mul]

private theorem crossoverIntervalExteriorTest_eq_zero (a b r : ℝ) (hr : 0 < r)
    {x : ℝ} (hx : x∉Ioo (a-r) (b+r)) :
    crossoverIntervalExteriorTest a b r x=0 := by
  unfold crossoverIntervalExteriorTest
  simp only [mem_Ioo,not_and,not_lt] at hx
  rcases le_or_gt x (a-r) with h|h
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le),zero_mul]
  · have hx' := hx h
    rw [Real.smoothTransition.zero_of_nonpos (show (b+r-x)/r≤0 from
      div_nonpos_of_nonpos_of_nonneg (by linarith only [hx']) hr.le),mul_zero]

theorem crossoverRectangleExteriorTest_eq_one (a b c d r : ℝ) (hr : 0 < r) {z : ℂ}
    (hz : z∈planarClosedRectangle a b c d) : crossoverRectangleExteriorTest a b c d r z=1 := by
  unfold crossoverRectangleExteriorTest
  obtain ⟨h₁,h₂⟩ := mem_planarClosedRectangle.mp hz
  rw [crossoverIntervalExteriorTest_eq_one _ _ _ hr h₁,crossoverIntervalExteriorTest_eq_one _ _ _ hr h₂]
  norm_num

theorem crossoverRectangleExteriorTest_eq_zero (a b c d r : ℝ) (hr : 0 < r) {z : ℂ}
    (hz : z∉planarRectangle (a-r) (b+r) (c-r) (d+r)) : crossoverRectangleExteriorTest a b c d r z=0 := by
  unfold crossoverRectangleExteriorTest
  by_cases hre : z.re∈Ioo (a-r) (b+r)
  · have him : z.im∉Ioo (c-r) (d+r) := fun hm ↦ hz (mem_planarRectangle.mpr ⟨hre,hm⟩)
    rw [crossoverIntervalExteriorTest_eq_zero _ _ _ hr him,mul_zero,Complex.ofReal_zero]
  · rw [crossoverIntervalExteriorTest_eq_zero _ _ _ hr hre,zero_mul,Complex.ofReal_zero]

private theorem isOpen_planarRectangle_forCutoff (a b c d : ℝ) : IsOpen (planarRectangle a b c d) :=
  (isOpen_Ioo.prod isOpen_Ioo).preimage Complex.equivRealProdCLM.continuous

private theorem crossoverWirtingerBar_rectangle_eq_zero_of_notMem_layer
    (a b c d r : ℝ) (hr : 0 < r) {z : ℂ}
    (hz : z∉planarRectangleLayer a b c d (2*r)) :
    crossoverWirtingerBar (crossoverRectangleExteriorTest a b c d r) z=0 := by
  by_cases hIn : z∈planarRectangle (a+2*r) (b-2*r) (c+2*r) (d-2*r)
  · have h : (crossoverRectangleExteriorTest a b c d r)=ᶠ[𝓝 z] fun _ ↦ (1:ℂ) := by
      filter_upwards [(isOpen_planarRectangle_forCutoff _ _ _ _).mem_nhds hIn] with y hy
      obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := mem_planarRectangle.mp hy
      exact crossoverRectangleExteriorTest_eq_one _ _ _ _ _ hr (mem_planarClosedRectangle.mpr
        ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩)
    exact crossoverWirtingerBar_eq_zero_of_eventuallyEq_const h
  · have hOut : z∉planarClosedRectangle (a-r) (b+r) (c-r) (d+r) := by
      intro hZ
      obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := mem_planarClosedRectangle.mp hZ
      exact hz ⟨mem_planarRectangle.mpr ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩,hIn⟩
    have hc : IsClosed (planarClosedRectangle (a-r) (b+r) (c-r) (d+r)) :=
      (isClosed_Icc.prod isClosed_Icc).preimage Complex.equivRealProdCLM.continuous
    have h : (crossoverRectangleExteriorTest a b c d r)=ᶠ[𝓝 z] fun _ ↦ (0:ℂ) := by
      filter_upwards [hc.isOpen_compl.mem_nhds hOut] with y hy
      apply crossoverRectangleExteriorTest_eq_zero _ _ _ _ _ hr
      intro hY
      obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := mem_planarRectangle.mp hY
      exact hy (mem_planarClosedRectangle.mpr ⟨⟨h₁.le,h₂.le⟩,h₃.le,h₄.le⟩)
    exact crossoverWirtingerBar_eq_zero_of_eventuallyEq_const h

private theorem exists_lipschitzWith_crossoverSmoothTransition :
    ∃ C : ℝ≥0,LipschitzWith C Real.smoothTransition := by
  have hD : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n:=1)).continuous_deriv (le_refl _)
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).image hD.norm).bddAbove
  refine ⟨⟨max C 0,le_max_right _ _⟩,
    lipschitzWith_of_nnnorm_deriv_le ((Real.smoothTransition.contDiff (n:=1)).differentiable (by norm_num)) ?_⟩
  intro x
  change ‖deriv Real.smoothTransition x‖≤max C 0
  by_cases hx : x∈Icc (0:ℝ) 1
  · exact (hC ⟨x,hx,rfl⟩).trans (le_max_left _ _)
  · have h : deriv Real.smoothTransition x=0 := by
      rcases lt_or_ge x 0 with h₀|h₀
      · have hI : ∀ᶠ y in 𝓝 x, y<0 := Iio_mem_nhds h₀
        have he : Real.smoothTransition=ᶠ[𝓝 x] fun _ ↦ 0 :=
          hI.mono (fun _ ht ↦ Real.smoothTransition.zero_of_nonpos ht.le)
        rw [he.deriv_eq]
        simp
      · have h₁ : 1<x := lt_of_not_ge (fun h₁ ↦ hx ⟨h₀,h₁⟩)
        have hI : ∀ᶠ y in 𝓝 x, 1<y := Ioi_mem_nhds h₁
        have he : Real.smoothTransition=ᶠ[𝓝 x] fun _ ↦ 1 :=
          hI.mono (fun _ ht ↦ Real.smoothTransition.one_of_one_le ht.le)
        rw [he.deriv_eq]
        simp
    rw [h,norm_zero]
    exact le_max_right _ _

private theorem norm_real_product_sub_le {a b c d : ℝ} (ha : ‖a‖≤1) (hd : ‖d‖≤1) :
    ‖a*b-c*d‖≤‖a-c‖+‖b-d‖ := by
  rw [show a*b-c*d=a*(b-d)+(a-c)*d by ring]
  calc
    _ ≤ ‖a*(b-d)‖+‖(a-c)*d‖ := norm_add_le _ _
    _ ≤ ‖b-d‖+‖a-c‖ := by
      simp only [norm_mul]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) ha)
        (mul_le_of_le_one_right (norm_nonneg _) hd)
    _ = _ := add_comm _ _

private theorem norm_crossoverIntervalExteriorTest_sub_le {C : ℝ≥0}
    (hC : LipschitzWith C Real.smoothTransition) (a b r : ℝ) (hr : 0 < r) (x y : ℝ) :
    ‖crossoverIntervalExteriorTest a b r x-crossoverIntervalExteriorTest a b r y‖≤
      (2*(C:ℝ)/r)*‖x-y‖ := by
  let p (x : ℝ) := (x-a+r)/r
  let q (x : ℝ) := (b+r-x)/r
  let θ := Real.smoothTransition
  have hθ (u : ℝ) : ‖θ u‖≤1 := by
    change ‖Real.smoothTransition u‖≤1
    rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have h₁ := hC.dist_le_mul (p x) (p y)
  have h₂ := hC.dist_le_mul (q x) (q y)
  simp only [dist_eq_norm] at h₁ h₂
  have hp : p x-p y=(x-y)/r := by unfold p; ring
  have hq : q x-q y=-(x-y)/r := by unfold q; ring
  rw [hp,norm_div,Real.norm_of_nonneg hr.le] at h₁
  rw [hq,norm_div,norm_neg,Real.norm_of_nonneg hr.le] at h₂
  change ‖θ (p x)*θ (q x)-θ (p y)*θ (q y)‖≤_
  exact ((norm_real_product_sub_le (hθ _) (hθ _)).trans (add_le_add h₁ h₂)).trans_eq (by ring)

private theorem norm_crossoverRectangleExteriorTest_wirtinger_le {C : ℝ≥0}
    (hC : LipschitzWith C Real.smoothTransition) (a b c d r : ℝ) (hr : 0 < r) (z : ℂ) :
    ‖crossoverWirtingerBar (crossoverRectangleExteriorTest a b c d r) z‖≤4*(C:ℝ)/r := by
  let F := crossoverRectangleExteriorTest a b c d r
  let K : ℝ≥0 := ⟨4*(C:ℝ)/r,by positivity⟩
  have hLip : LipschitzWith K F := LipschitzWith.of_dist_le_mul fun x y ↦ by
    let p := crossoverIntervalExteriorTest a b r
    let q := crossoverIntervalExteriorTest c d r
    have h₁ : ‖p x.re‖≤1 := by
      rw [Real.norm_of_nonneg (crossoverIntervalExteriorTest_nonneg_le_one _ _ _ _).1]
      exact (crossoverIntervalExteriorTest_nonneg_le_one _ _ _ _).2
    have h₂ : ‖q y.im‖≤1 := by
      rw [Real.norm_of_nonneg (crossoverIntervalExteriorTest_nonneg_le_one _ _ _ _).1]
      exact (crossoverIntervalExteriorTest_nonneg_le_one _ _ _ _).2
    have hre : ‖x.re-y.re‖≤‖x-y‖ := by
      simpa only [Complex.sub_re,Real.norm_eq_abs] using Complex.abs_re_le_norm (x-y)
    have him : ‖x.im-y.im‖≤‖x-y‖ := by
      simpa only [Complex.sub_im,Real.norm_eq_abs] using Complex.abs_im_le_norm (x-y)
    change dist ((p x.re*q x.im:ℝ):ℂ) ((p y.re*q y.im:ℝ):ℂ)≤_
    simp only [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real]
    refine (norm_real_product_sub_le h₁ h₂).trans ((add_le_add
      (norm_crossoverIntervalExteriorTest_sub_le hC a b r hr _ _)
      (norm_crossoverIntervalExteriorTest_sub_le hC c d r hr _ _)).trans ?_)
    change _≤(4*(C:ℝ)/r)*‖x-y‖
    exact (add_le_add (mul_le_mul_of_nonneg_left hre (by positivity))
      (mul_le_mul_of_nonneg_left him (by positivity))).trans_eq (by ring)
  have hD := norm_fderiv_le_of_lipschitz ℝ (x₀:=z) hLip
  unfold crossoverWirtingerBar
  rw [norm_div,show ‖(2:ℂ)‖=2 by norm_num]
  have h₁ := (fderiv ℝ F z).le_opNorm (1:ℂ)
  have h₂ := (fderiv ℝ F z).le_opNorm Complex.I
  rw [norm_one,mul_one] at h₁
  rw [Complex.norm_I,mul_one] at h₂
  have hSum := (norm_add_le (fderiv ℝ F z 1) (Complex.I*fderiv ℝ F z Complex.I)).trans
    (add_le_add h₁ (by simpa only [norm_mul,Complex.norm_I,one_mul] using h₂))
  change ‖fderiv ℝ F z 1+Complex.I*fderiv ℝ F z Complex.I‖/2≤_
  change ‖fderiv ℝ F z‖≤4*(C:ℝ)/r at hD
  linarith only [hSum,hD]

theorem exists_crossoverRectangleExteriorTests
    (a b c d : ℝ) (hab : a≤b) (hcd : c≤d) :
    ∃ D A B : ℝ, 0≤D ∧ 0≤A ∧ 0≤B ∧ ∃ f : ℕ→ℂ→ℂ,
      (∀ n,ContDiff ℝ 1 (f n)) ∧ (∀ n z,D<‖z‖ → f n z=0) ∧
      (∀ n,(∫ z : ℂ,‖f n z‖)≤A) ∧ (∀ n,(∫ z : ℂ,‖crossoverWirtingerBar (f n) z‖)≤B) ∧
      ∀ z,Tendsto (fun n ↦ f n z) atTop (𝓝 ((planarClosedRectangle a b c d).indicator (fun _ ↦ (1:ℂ)) z)) := by
  obtain ⟨C,hC⟩ := exists_lipschitzWith_crossoverSmoothTransition
  let D := |a|+|b|+|c|+|d|+2
  let A := (b-a+2)*(d-c+2)
  let B := 32*(C:ℝ)*(b-a+(d-c)+8)
  let R (n : ℕ) := (n+1:ℝ)⁻¹
  let f (n : ℕ) := crossoverRectangleExteriorTest a b c d (R n)
  have hR (n : ℕ) : 0 < R n := by unfold R; positivity
  have hR₁ (n : ℕ) : R n≤1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hab₀ := sub_nonneg.mpr hab
  have hcd₀ := sub_nonneg.mpr hcd
  refine ⟨D,A,B,by unfold D; positivity,by unfold A; positivity,by unfold B; positivity,
    f,fun n ↦ contDiff_crossoverRectangleExteriorTest _ _ _ _ _,?_,?_,?_,?_⟩
  · intro n z hz
    apply crossoverRectangleExteriorTest_eq_zero _ _ _ _ _ (hR n)
    intro h
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := mem_planarRectangle.mp h
    have ha : -|a|≤a := neg_abs_le _
    have hb : b≤|b| := le_abs_self _
    have hc : -|c|≤c := neg_abs_le _
    have hd : d≤|d| := le_abs_self _
    have hRe : |z.re|≤|a|+|b|+1 := by
      rw [abs_le]
      constructor <;> linarith [hR₁ n,abs_nonneg a,abs_nonneg b]
    have hIm : |z.im|≤|c|+|d|+1 := by
      rw [abs_le]
      constructor <;> linarith [hR₁ n,abs_nonneg c,abs_nonneg d]
    have hNorm := Complex.norm_le_abs_re_add_abs_im z
    unfold D at hz
    linarith only [hNorm,hRe,hIm,hz]
  · intro n
    let S := planarRectangle (a-R n) (b+R n) (c-R n) (d+R n)
    have hM : MeasurableSet S := measurableSet_planarRectangle _ _ _ _
    have hV : volume S=ENNReal.ofReal ((b-a+2*R n)*(d-c+2*R n)) := by
      unfold S
      rw [volume_planarRectangle (by linarith [hR n]) (by linarith [hR n])]
      congr 1
      ring
    have hF : Integrable (S.indicator (fun _ : ℂ ↦ (1:ℝ))) volume :=
      (integrableOn_const (C:=(1:ℝ)) (by rw [hV]; exact ENNReal.ofReal_ne_top)).integrable_indicator hM
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hF
      (ae_of_all _ fun z ↦ ?_)).trans ?_
    · by_cases hz : z∈S
      · rw [Set.indicator_of_mem hz]
        exact crossoverRectangleExteriorTest_norm_le_one _ _ _ _ _ _
      · have he : f n z=0 := crossoverRectangleExteriorTest_eq_zero _ _ _ _ _ (hR n) hz
        change ‖f n z‖≤S.indicator (fun _ ↦ (1:ℝ)) z
        rw [he,norm_zero,Set.indicator_of_notMem hz]
    rw [integral_indicator hM,setIntegral_const,smul_eq_mul,mul_one,Measure.real,hV,ENNReal.toReal_ofReal (by positivity)]
    unfold A
    gcongr <;> linarith [hR₁ n]
  · intro n
    let S := planarRectangleLayer a b c d (2*R n)
    let K := 4*(C:ℝ)/(R n)
    have hM : MeasurableSet S := measurableSet_planarRectangleLayer _ _ _ _ _
    have hV := volume_planarRectangleLayer_le hab hcd (by positivity : 0≤2*R n)
    have hF : Integrable (S.indicator (fun _ : ℂ ↦ K)) volume :=
      (integrableOn_const (C:=K) (hV.trans_lt ENNReal.ofReal_lt_top).ne).integrable_indicator hM
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hF
      (ae_of_all _ fun z ↦ ?_)).trans ?_
    · by_cases hz : z∈S
      · rw [Set.indicator_of_mem hz]
        exact norm_crossoverRectangleExteriorTest_wirtinger_le hC a b c d _ (hR n) z
      · have he : crossoverWirtingerBar (f n) z=0 :=
          crossoverWirtingerBar_rectangle_eq_zero_of_notMem_layer _ _ _ _ _ (hR n) hz
        change ‖crossoverWirtingerBar (f n) z‖≤S.indicator (fun _ ↦ K) z
        rw [he,norm_zero,Set.indicator_of_notMem hz]
    rw [integral_indicator hM,setIntegral_const,smul_eq_mul]
    have hVr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hV
    rw [ENNReal.toReal_ofReal (by positivity)] at hVr
    refine (mul_le_mul_of_nonneg_right hVr (by unfold K; positivity)).trans ?_
    unfold B K
    calc
      _ = 32*(C:ℝ)*(b-a+(d-c)+8*R n) := by field_simp [(hR n).ne']; ring
      _ ≤ _ := by gcongr; linarith [hR₁ n]
  · intro z
    by_cases hz : z∈planarClosedRectangle a b c d
    · rw [Set.indicator_of_mem hz]
      exact tendsto_const_nhds.congr (fun n ↦ (crossoverRectangleExteriorTest_eq_one _ _ _ _ _ (hR n) hz).symm)
    · rw [Set.indicator_of_notMem hz]
      have hOpen : ∃ s : ℝ, 0<s ∧ ∀ r : ℝ, r≤s → z∉planarRectangle (a-r) (b+r) (c-r) (d+r) := by
        simp only [mem_planarClosedRectangle,not_and_or,not_le] at hz
        rcases hz with (h|h)|(h|h)
        · exact ⟨a-z.re,by linarith,fun _ hR' hZ ↦ by
            have hh := (mem_planarRectangle.mp hZ).1.1
            linarith⟩
        · exact ⟨z.re-b,by linarith,fun _ hR' hZ ↦ by
            have hh := (mem_planarRectangle.mp hZ).1.2
            linarith⟩
        · exact ⟨c-z.im,by linarith,fun _ hR' hZ ↦ by
            have hh := (mem_planarRectangle.mp hZ).2.1
            linarith⟩
        · exact ⟨z.im-d,by linarith,fun _ hR' hZ ↦ by
            have hh := (mem_planarRectangle.mp hZ).2.2
            linarith⟩
      obtain ⟨s,hs,hOpen⟩ := hOpen
      have hR₀ : Tendsto R atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
          (fun n ↦ le_add_of_nonneg_right (by norm_num : 0≤(1:ℝ))) tendsto_natCast_atTop_atTop)
      apply tendsto_const_nhds.congr'
      filter_upwards [hR₀.eventually_le_const hs] with n hn
      exact (crossoverRectangleExteriorTest_eq_zero _ _ _ _ _ (hR n) (hOpen _ hn)).symm

end NHBandPoisson
