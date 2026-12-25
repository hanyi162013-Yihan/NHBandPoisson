module

public import NHBandPoisson.BulkDensityReferenceScale
public import NHBandPoisson.RingDensityLocalVariation
public import NHBandPoisson.UnfoldedDiskGeometry

/-! A uniform upper bound on reference-ring densities yields the
width-dependent modulus needed for unfolding. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 1300000 in
/-- Assuming the reference-ring upper density bound, microscopic translations
on the scale `1 / (W * sqrt(log(2W)))` preserve the limiting density
uniformly in the bulk and in the width. -/
theorem bulkMeanDensityLimit_unfolding_modulus
    {δ C B : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hC : 0≤C) (hB : 0≤B)
    (hUpper : ∀ W L : ℕ, 0<W → 6≤L →
      B*(W:ℝ)*Real.log (2*(W:ℝ))≤(L:ℝ) →
      ∀ z∈bulk (δ/2), (finiteRingDensity W L z).toReal≤C) :
    ∀ ε>0, ∃ θ>0, ∀ W : ℕ, 0<W → ∀ z∈bulk δ, ∀ ζ : ℂ,
      ‖ζ‖*(W:ℝ)*Real.sqrt (Real.log (2*(W:ℝ)))≤θ →
      |bulkMeanDensityLimit W (z+ζ)-bulkMeanDensityLimit W z|≤ε := by
  intro ε hε
  obtain ⟨a,ha,A,hA,hRef⟩ :=
    exists_bulkReferenceBlocks_uniform_density_rate (δ := δ/2) (ε := ε/4) (B := B)
      (by positivity) (by linarith) (by positivity) hB
  let K : ℝ := max 1 (992*Real.exp 24/3*C)
  let t : ℝ := min (1/2) (ε/(2*K))
  let θ : ℝ := δ*t/(8*Real.sqrt A)
  have hK : 0<K := zero_lt_one.trans_le (le_max_left _ _)
  have ht : 0<t := lt_min (by norm_num) (by positivity)
  have hθ : 0<θ := by unfold θ; positivity
  refine ⟨θ,hθ,?_⟩
  intro W hW z hz ζ hζ
  let L := bulkReferenceBlocks a W
  let m : ℝ := ((W*L:ℕ):ℝ)
  let T := Real.sqrt m
  let R := δ/(8*T)
  let d (w : ℂ) := (finiteRingDensity W L w).toReal
  obtain ⟨hL,hBRef,hLRef,hError⟩ := hRef W hW
  have hL₀ : 0<L := (by decide : 0<6).trans_le hL
  have hW₁ : (1:ℝ)≤W := by exact_mod_cast (Nat.succ_le_iff.mpr hW)
  have hW₀ : 0<(W:ℝ) := by positivity
  have hM : 1≤m := by
    unfold m
    exact_mod_cast (Nat.succ_le_iff.mpr (Nat.mul_pos hW hL₀))
  have hMp : 0<m := zero_lt_one.trans_le hM
  have hTp : 0<T := Real.sqrt_pos.mpr hMp
  have hT₁ : 1≤T := by
    unfold T
    exact Real.one_le_sqrt.mpr hM
  have hR : 0<R := by unfold R; positivity
  have hRmax : R≤δ/8 := by
    unfold R
    rw [div_mul_eq_div_div]
    exact div_le_self (by positivity) hT₁
  have hBall : closedBall z R ⊆ bulk (δ/2) := by
    simpa only [norm_zero,zero_add,div_one,Complex.ofReal_one,zero_div,add_zero] using
      unfolded_closedBall_subset_bulk (s := 1) (u := 0) hδ hδ'.le zero_lt_one hz
        (by simpa only [norm_zero,zero_add,div_one] using hRmax)
  let l := Real.log (2*(W:ℝ))
  have hl : 0≤l := Real.log_nonneg (by linarith)
  have hTmax : T≤Real.sqrt A*(W:ℝ)*Real.sqrt l := by
    have hMmax : m ≤ A*(W:ℝ)^2*l := by
      have h := mul_le_mul_of_nonneg_left hLRef hW₀.le
      unfold m
      push_cast
      unfold l
      linarith only [h, show (W:ℝ)*(A*(W:ℝ)*Real.log (2*(W:ℝ))) =
        A*(W:ℝ)^2*Real.log (2*(W:ℝ)) by ring]
    exact (Real.sqrt_le_sqrt hMmax).trans_eq (by
      rw [Real.sqrt_mul (by positivity : 0≤A*(W:ℝ)^2),Real.sqrt_mul hA.le,
        Real.sqrt_sq hW₀.le])
  have hProd : ‖ζ‖*T ≤ δ*t/8 := by
    calc
      _ ≤ ‖ζ‖*(Real.sqrt A*(W:ℝ)*Real.sqrt l) :=
        mul_le_mul_of_nonneg_left hTmax (norm_nonneg _)
      _ = Real.sqrt A*(‖ζ‖*(W:ℝ)*Real.sqrt l) := by ring
      _ ≤ Real.sqrt A*θ := mul_le_mul_of_nonneg_left hζ (Real.sqrt_nonneg _)
      _ = _ := by unfold θ; field_simp
  have hRatio : ‖ζ‖/R≤t := by
    apply (div_le_iff₀ hR).mpr
    unfold R
    rw [← mul_div_assoc]
    exact (le_div_iff₀ (show 0<8*T by positivity)).mpr (by nlinarith)
  have hζR : ‖ζ‖≤R/2 := by
    have h := (div_le_iff₀ hR).mp (hRatio.trans (min_le_left _ _))
    linarith
  have hScale : m*R^2≤4 := by
    have hSq : T^2=m := Real.sq_sqrt hMp.le
    have he : m*R^2=δ^2/64 := by
      unfold R
      rw [div_pow,mul_pow,hSq]
      field_simp
      norm_num
    rw [he]
    nlinarith [sq_le_sq₀ hδ.le zero_le_one |>.mpr hδ'.le]
  have hCint : (∫ w in ball z R, d w)/(Real.pi*R^2)≤C := by
    have hd : Continuous d := continuous_finiteRingDensity_toReal hW hL₀
    have hInt : IntegrableOn d (ball z R) :=
      (hd.continuousOn.integrableOn_compact (isCompact_closedBall z R)).mono_set ball_subset_closedBall
    have hConst : IntegrableOn (fun _ : ℂ ↦ C) (ball z R) :=
      integrableOn_const measure_ball_lt_top.ne
    have hVol : (volume : Measure ℂ).real (ball z R)=Real.pi*R^2 := by
      rw [Measure.real,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hR.le, ENNReal.coe_toReal,NNReal.coe_real_pi,mul_comm]
    apply (div_le_iff₀ (by positivity : 0<Real.pi*R^2)).mpr
    calc
      _ ≤ ∫ _w in ball z R, C := by
        apply integral_mono_ae hInt hConst
        filter_upwards [ae_restrict_mem (μ := volume) (s := ball z R) measurableSet_ball]
          with w hw
        exact hUpper W L hW hL hBRef w (hBall (ball_subset_closedBall hw))
      _ = _ := by rw [setIntegral_const,smul_eq_mul,hVol,mul_comm]
  have hZ : z∈bulk (δ/2) := hBall (mem_closedBall_self hR.le)
  have hZζ : z+ζ∈bulk (δ/2) := by
    apply hBall
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
    linarith
  have hVariation := (finiteRingDensity_local_variation hW (by omega : 4≤L) z hR hScale hζR).2
  change |d (z+ζ)-d z|≤(992*Real.exp 24/3)*(‖ζ‖/R)*
    ((∫ w in ball z R, d w)/(Real.pi*R^2)) at hVariation
  have hVar : |d (z+ζ)-d z|≤ε/2 := by
    have hCoeff : (992*Real.exp 24/3)*C≤K := le_max_right _ _
    calc
      _ ≤ _ := hVariation
      _ ≤ (992*Real.exp 24/3)*t*C := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hRatio (by positivity)) hCint
        · apply div_nonneg
          · exact integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
          · positivity
        · positivity
      _ = (992*Real.exp 24/3)*C*t := by ring
      _ ≤ K*t := mul_le_mul_of_nonneg_right hCoeff ht.le
      _ ≤ K*(ε/(2*K)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le
      _ = _ := by field_simp
  have hE₀ := hError z hZ
  have hE₁ := hError (z+ζ) hZζ
  calc
    _ ≤ |bulkMeanDensityLimit W (z+ζ)-d (z+ζ)|+
      (|d (z+ζ)-d z|+|d z-bulkMeanDensityLimit W z|) :=
      (abs_sub_le _ _ _).trans (add_le_add_right (abs_sub_le _ _ _) _)
    _ ≤ ε/4+(ε/2+ε/4) := by
      rw [abs_sub_comm (bulkMeanDensityLimit W (z+ζ)) (d (z+ζ))]
      exact add_le_add hE₁ (add_le_add hVar hE₀)
    _ = _ := by ring

end NHBandPoisson
