module

public import NHBandPoisson.UnfoldedDiskCutComparison
public import NHBandPoisson.UnfoldedLeafDiskMass
public import NHBandPoisson.PoissonCollarScale
public import NHBandPoisson.PoissonUnfoldingScale

/-! Along the bandwidth sequence the cut configurations have controlled
expected disk counts. The only density hypothesis here is the uniform
upper bound on ordinary paths. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 1400000 in
theorem exists_poissonPartition_diskControl
    {δ c C : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c) (hC : 0≤C) (M : ℕ)
    (hOpen : ∀ W ℓ : ℕ, 0<W → M≤ℓ → ∀ z∈bulk (δ/2),
      finiteOpenDensity W ℓ z≤ENNReal.ofReal C)
    (W L : ℕ → ℕ) (z : ℕ → ℂ) (ν : ℕ → ℝ)
    (hZ : ∀ n, z n∈bulk δ) (hν : ∀ n, c≤ν n)
    (hW : ∀ n, 1≤W n) (hL : ∀ n, 4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (h : Tendsto (fun n ↦ (W n:ℝ)*Real.log ((W n*L n:ℕ):ℝ)^(3/2:ℝ) /
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0)) :
    let s (n : ℕ) := Real.sqrt (((W n*L n:ℕ):ℝ)*ν n)
    let k (n : ℕ) := poissonPathBlocks (W n*L n)
    let μ (n : ℕ) := matrixLaw (W n) (L n)
    let X (n : ℕ) (A : BandMatrix (W n) (L n)) := fun j ↦ (s n:ℂ)*(orderedEigenvalues A j-z n)
    ∃ P : ∀ n, OpenPathPartition (L n),
      (∀ᶠ n in atTop, M≤k n ∧ 0<k n ∧ (P n).minimumLength (k n) ∧
        ∀ l : (P n).Leaf, (P n).leafLength l<2*k n) ∧
      (∀ R>0, ∃ D≥0, ∀ᶠ n in atTop,
        (∫ A, configurationDiskCount (X n A) 0 R +
          configurationDiskCount ((P n).unfoldedRingLeafEigenvalues (s n) (z n) A) 0 R ∂μ n)≤D) ∧
      (∀ R>0, ∀ r>0, ∀ ε>0, ∀ᶠ n in atTop, ∀ u : ℂ, ‖u‖≤R →
        (∫ A, |configurationDiskCount (X n A) u r -
          configurationDiskCount ((P n).unfoldedRingLeafEigenvalues (s n) (z n) A) u r| ∂μ n)≤ε) := by
  classical
  intro s k μ X
  obtain ⟨a,ha,b,hb,hCut⟩ := exists_unfoldedDisk_cut_comparison_length (δ := δ)
    (D := 1) (R₀ := 1) hδ hδ'.le zero_le_one zero_lt_one hc hC
  let N (n : ℕ) := W n*L n
  let τ (n : ℕ) := poissonCollarBlocks a (W n) (N n)
  have hW₀ (n : ℕ) : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hL₀ (n : ℕ) : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hNr₀ (n : ℕ) : 0<(N n:ℝ) := by unfold N; exact_mod_cast Nat.mul_pos (hW₀ n) (hL₀ n)
  obtain ⟨hS,hS_top,_⟩ := poisson_unfoldingScale hc W L ν hW hL hν hN h
  obtain ⟨hτ_top,hτk,_,hWindow⟩ := poissonCollarBlocks_scale ha W L hW hL hN h
  let P (n : ℕ) : OpenPathPartition (L n) :=
    if hn : 0<k n ∧ k n≤L n then (OpenPathPartition.exists_lengthControlledPartition hn.1 hn.2).choose
    else .single (L n)
  have hSizes : ∀ᶠ n in atTop, M≤τ n ∧ 0<k n ∧ 2*τ n≤k n ∧
      2*τ n+2*τ n<L n ∧ (P n).minimumLength (k n) ∧
        ∀ l : (P n).Leaf, (P n).leafLength l<2*k n := by
    filter_upwards [hτ_top.eventually_ge_atTop M,hWindow] with n hnM hn
    obtain ⟨hk,hτ,hl,hτL⟩ := hn
    have hP' := (OpenPathPartition.exists_lengthControlledPartition hk hl).choose_spec
    refine ⟨hnM,hk,hτ,hτL,?_⟩
    unfold P
    rw [dif_pos (show 0<k n ∧ k n≤L n from ⟨hk,hl⟩)]
    exact ⟨hP'.1,hP'.2.1⟩
  let Y (n : ℕ) (A : BandMatrix (W n) (L n)) :=
    (P n).unfoldedRingLeafEigenvalues (s n) (z n) A
  have hSN (n : ℕ) : c*(N n:ℝ)≤s n^2 := by
    have hv : 0≤ν n := hc.le.trans (hν n)
    change c*(N n:ℝ)≤Real.sqrt ((N n:ℝ)*ν n)^2
    rw [Real.sq_sqrt (mul_nonneg (hNr₀ n).le hv),mul_comm c]
    exact mul_le_mul_of_nonneg_left (hν n) (hNr₀ n).le
  have hDiff : ∀ R>0, ∀ r>0, ∀ ε>0, ∀ᶠ n in atTop, ∀ u : ℂ, ‖u‖≤R →
      (∫ A, |configurationDiskCount (X n A) u r-configurationDiskCount (Y n A) u r| ∂μ n)≤ε := by
    intro R hR r hr ε hε
    have hInv : Tendsto (fun n ↦ (N n:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
    have hRate := (hτk.const_mul (8*C*Real.pi*r^2/c)).add (hInv.const_mul b)
    simp only [mul_zero,add_zero] at hRate
    have hBig := hS_top.eventually_ge_atTop (max r (8*(R+r)/δ))
    filter_upwards [hSizes,(tendsto_order.1 hRate).2 ε hε,hBig] with n hn he hsBig u hu
    obtain ⟨hτM,hk,hτ,hτL,hP, _⟩ := hn
    have hsR : r/s n≤1 := (div_le_one_of_le₀ ((le_max_left _ _).trans hsBig) (hS n).le)
    have hD : (‖u‖+r)/s n≤δ/8 := by
      apply (div_le_iff₀ (hS n)).mpr
      have hl := (div_le_iff₀ hδ).mp ((le_max_right r _).trans hsBig)
      linarith
    have hlog : a*(W n:ℝ)*Real.log ((L n*W n:ℕ):ℝ)≤((τ n-1:ℕ):ℝ) := by
      rw [Nat.mul_comm]
      exact poissonCollarBlocks_log_le a (W n) (N n)
    have hcut := hCut (P n) ((by decide : 3≤4).trans (hL n)) (hW₀ n) hk
      (poissonCollarBlocks_pos a (W n) (N n)) hτL hP hτ hlog (hS n)
      (by rw [Nat.mul_comm]; exact hSN n) (hZ n) u r hr.le hsR hD
      (hOpen (W n) (2*τ n+2*τ n) (hW₀ n) (by omega))
      (hOpen (W n) (2*τ n) (hW₀ n) (by omega))
    rw [Nat.mul_comm,Real.rpow_neg_one] at hcut
    exact hcut.trans he.le
  refine ⟨P,?_,?_,hDiff⟩
  · filter_upwards [hSizes] with n hn
    exact ⟨by omega,hn.2.1,hn.2.2.2.2.1,hn.2.2.2.2.2⟩
  · intro R hR
    let D := C*Real.pi*R^2/c
    have hD : 0≤D := by unfold D; positivity
    refine ⟨1+2*D,by positivity,?_⟩
    filter_upwards [hSizes,hDiff R hR R hR 1 zero_lt_one,
      hS_top.eventually_ge_atTop (8*R/δ)] with n hn hError hsBig
    obtain ⟨hτM,hk,hτ,hτL,hP, _⟩ := hn
    have hRD : (‖(0:ℂ)‖+R)/s n≤δ/8 := by
      simp only [norm_zero,zero_add]
      apply (div_le_iff₀ (hS n)).mpr
      have hBig := (div_le_iff₀ hδ).mp hsBig
      linarith
    have hBulk := unfolded_closedBall_subset_bulk hδ hδ'.le (hS n) (hZ n) hRD
    have hYden (l : (P n).Leaf) : ∀ w∈ball (z n+(0:ℂ)/(s n:ℂ)) (R/s n),
        finiteOpenDensity (W n) ((P n).leafLength l) w≤ENNReal.ofReal C := by
      have hl := (P n).leafLength_ge_of_minimumLength hP l
      intro w hw
      exact hOpen _ _ (hW₀ n) (by omega) w (hBulk (ball_subset_closedBall hw))
    have hY := (P n).integral_unfoldedRingLeafDiskCount_le_density
      ((P n).minimumLength_mono (by omega) hP) (hW₀ n) (hS n) hC (z n) 0 hR.le hYden
    have hY' : (∫ A, configurationDiskCount (Y n A) 0 R ∂μ n)≤D := by
      refine hY.trans ?_
      have hrS : (R/s n)^2≤R^2/(c*(N n:ℝ)) := by
        rw [div_pow]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity [hNr₀ n]) (hSN n)
      change (N n:ℝ)*C*(Real.pi*(R/s n)^2)≤D
      calc
        _ ≤ (N n:ℝ)*C*(Real.pi*(R^2/(c*(N n:ℝ)))) := by gcongr
        _ = _ := by unfold D; field_simp [hc.ne',(hNr₀ n).ne']
    let Xc (A : BandMatrix (W n) (L n)) := configurationDiskCount (X n A) 0 R
    let Yc (A : BandMatrix (W n) (L n)) := configurationDiskCount (Y n A) 0 R
    have hXi : Integrable Xc (μ n) :=
      integrable_configurationDiskCount _ (measurable_unfoldedRingEigenvalues (s n) (z n)) 0 R
    have hYi : Integrable Yc (μ n) :=
      integrable_configurationDiskCount _ ((P n).measurable_unfoldedRingLeafEigenvalues (s n) (z n)) 0 R
    have hErr : (∫ A, |Xc A-Yc A| ∂μ n)≤1 := hError 0 (by simpa using hR.le)
    have hAbs : Integrable (fun A ↦ |Xc A-Yc A|) (μ n) := (hXi.sub hYi).abs
    have hY₂ : Integrable (fun A ↦ 2*Yc A) (μ n) := hYi.const_mul _
    change (∫ A, Xc A+Yc A ∂μ n)≤_
    calc
      _ ≤ ∫ A, |Xc A-Yc A|+2*Yc A ∂μ n :=
        integral_mono (hXi.add hYi) (hAbs.add hY₂) (fun A ↦ by
          change Xc A+Yc A ≤ |Xc A-Yc A|+2*Yc A
          linarith [le_abs_self (Xc A-Yc A)])
      _ = (∫ A, |Xc A-Yc A| ∂μ n)+2*(∫ A, Yc A ∂μ n) := by
        rw [integral_add hAbs hY₂,integral_const_mul]
      _ ≤ _ := add_le_add hErr (mul_le_mul_of_nonneg_left hY' (by norm_num))

end NHBandPoisson
