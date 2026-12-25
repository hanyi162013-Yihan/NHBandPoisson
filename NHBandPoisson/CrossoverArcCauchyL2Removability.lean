module

public import NHBandPoisson.CrossoverArcCutoffL2
public import NHBandPoisson.CrossoverArcTraceCutoff
public import NHBandPoisson.CrossoverCauchyPompeiuOffFinite

/-! Square-integrability removes the finite branch set from the
Cauchy–Pompeiu formula using only the weighted Wirtinger derivative. -/

@[expose] public noncomputable section

open Complex Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

private theorem crossoverWirtingerBar_translate (g : ℂ→ℂ) (c z : ℂ) :
    crossoverWirtingerBar (fun w ↦ g (w-c)) z=crossoverWirtingerBar g (z-c) := by
  simp only [sub_eq_add_neg,crossoverWirtingerBar,fderiv_comp_add_right]

private theorem crossoverWirtingerBar_one_sub {g : ℂ→ℂ} {z : ℂ}
    (hg : DifferentiableAt ℝ g z) :
    crossoverWirtingerBar (fun w ↦ 1-g w) z=-crossoverWirtingerBar g z := by
  unfold crossoverWirtingerBar
  change ((fderiv ℝ ((fun _ ↦ (1:ℂ))-g) z) 1+I*(fderiv ℝ ((fun _ ↦ (1:ℂ))-g) z) I)/2=_
  rw [((hasFDerivAt_const (𝕜:=ℝ) (1:ℂ) z).sub hg.hasFDerivAt).fderiv]
  simp only [zero_sub,neg_apply]
  ring

set_option maxHeartbeats 1700000 in
private theorem exists_crossoverArcCauchy_remove_point {g : ℂ→ℂ} {S : Set ℂ} (hS : S.Finite)
    (hg : ContDiffOn ℝ 1 g Sᶜ) (hgc : HasCompactSupport g) (hL₂ : MemLp g 2 (volume : Measure ℂ))
    {c w : ℂ} (hc : c∈S) (hw : w∉S)
    (hI : Integrable (fun z : ℂ ↦ (z-w)⁻¹*crossoverWirtingerBar g z)) :
    ∃ gₙ : ℕ→ℂ→ℂ,
      (∀ n,ContDiffOn ℝ 1 (gₙ n) (S\{c})ᶜ ∧ HasCompactSupport (gₙ n) ∧
        MemLp (gₙ n) 2 (volume : Measure ℂ) ∧ (gₙ n) w=g w ∧
        Integrable (fun z : ℂ ↦ (z-w)⁻¹*crossoverWirtingerBar (gₙ n) z)) ∧
      Tendsto (fun n ↦ ∫ z : ℂ,(z-w)⁻¹*crossoverWirtingerBar (gₙ n) z) atTop
        (𝓝 (∫ z : ℂ,(z-w)⁻¹*crossoverWirtingerBar g z)) := by
  let d := ‖c-w‖
  have hd : 0<d := norm_pos_iff.mpr (sub_ne_zero.mpr (fun he ↦ hw (he ▸ hc)))
  let r (n : ℕ) : ℝ := (d/4)*(1/(n+1:ℝ))
  have hr (n : ℕ) : 0<r n := by unfold r; positivity
  have hrSmall (n : ℕ) : 2*r n≤d/2 := by
    have h1 : 1/(n+1:ℝ)≤1 := (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))
    have hh := mul_le_mul_of_nonneg_left h1 (show 0≤d/4 by positivity)
    unfold r
    linarith
  have hr₀ : Tendsto r atTop (𝓝 0) := by
    simpa only [mul_zero,r] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (d/4)
  obtain ⟨C,hC,hCut⟩ := exists_crossoverArcScaledCutoff
  choose χ hχ hχc hχB hOne hZero hCap using fun n ↦ hCut (r n) (hr n)
  let θ (n : ℕ) (z : ℂ) := χ n (z-c)
  let ψ (n : ℕ) (z : ℂ) := 1-θ n z
  let gₙ (n : ℕ) (z : ℂ) := ψ n z*g z
  let K (z : ℂ) := (z-w)⁻¹
  let F (z : ℂ) := K z*crossoverWirtingerBar g z
  let G (n : ℕ) (z : ℂ) := K z*g z*crossoverWirtingerBar (θ n) z
  have hθ (n : ℕ) : ContDiff ℝ 1 (θ n) := (hχ n).comp (contDiff_id.sub contDiff_const)
  have hψ (n : ℕ) : ContDiff ℝ 1 (ψ n) := contDiff_const.sub (hθ n)
  have hB (n : ℕ) (z : ℂ) : ‖ψ n z‖≤2 := by
    exact (norm_sub_le (1:ℂ) (θ n z)).trans (by
      rw [norm_one]
      exact (add_le_add_right (hχB n (z-c)) 1).trans_eq (by norm_num))
  have hCap' (n : ℕ) (z : ℂ) : ‖crossoverWirtingerBar (θ n) z‖≤C/r n := by
    change ‖crossoverWirtingerBar (fun w ↦ χ n (w-c)) z‖≤C/r n
    rw [crossoverWirtingerBar_translate]
    exact hCap n (z-c)
  have hZero' (n : ℕ) (z : ℂ) (hz : z∉ball c (2*r n)) :
      θ n z=0 ∧ crossoverWirtingerBar (θ n) z=0 := by
    have hR : 2*r n≤‖z-c‖ := le_of_not_gt (fun h ↦ hz (mem_ball.mpr (by simpa only [dist_eq_norm] using h)))
    exact ⟨(hZero n _ hR).1, (crossoverWirtingerBar_translate (χ n) c z).trans (hZero n _ hR).2⟩
  have hKI (n : ℕ) (z : ℂ) (hz : z∈ball c (2*r n)) : ‖K z‖≤2/d := by
    have hT := norm_sub_le (z-w) (z-c)
    rw [show (z-w)-(z-c)=c-w by ring] at hT
    have h := mem_ball.mp hz
    rw [dist_eq_norm] at h
    have hDist : d/2≤‖z-w‖ := by linarith only [hT,h,hrSmall n]
    unfold K
    rw [norm_inv,← inv_div]
    exact inv_anti₀ (by positivity) hDist
  have hK : Measurable K := (measurable_id.sub measurable_const).inv
  have hG (n : ℕ) : AEStronglyMeasurable (G n) (volume : Measure ℂ) :=
    (hK.aestronglyMeasurable.mul hL₂.aestronglyMeasurable).mul
      (crossoverWirtingerBar_continuous (hθ n)).aestronglyMeasurable
  have hErr := integrable_and_tendsto_crossoverArc_cutoff_error hL₂ c (by positivity : 0≤(2/d)*C)
    hr hr₀ hG
    (fun n z hz ↦ by simp [G,(hZero' n z hz).2]) (by
      intro n z hz
      unfold G
      rw [norm_mul,norm_mul]
      calc
        _ ≤ (2/d)*‖g z‖*(C/r n) := mul_le_mul (mul_le_mul_of_nonneg_right (hKI n z hz) (norm_nonneg _))
          (hCap' n z) (norm_nonneg _) (by positivity)
        _ = _ := by ring)
  have hMain (n : ℕ) : Integrable (fun z ↦ ψ n z*F z) := by
    apply (hI.norm.const_mul 2).mono' ((hψ n).continuous.aestronglyMeasurable.mul hI.aestronglyMeasurable)
    filter_upwards [] with z
    change ‖ψ n z*F z‖≤2*‖F z‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB n z) (norm_nonneg _)
  have hMainT : Tendsto (fun n ↦ ∫ z,ψ n z*F z) atTop (𝓝 (∫ z,F z)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z ↦ 2*‖F z‖)
    · exact Eventually.of_forall (fun n ↦ (hMain n).aestronglyMeasurable)
    · exact Eventually.of_forall fun n ↦ ae_of_all _ fun z ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hB n z) (norm_nonneg _)
    · exact hI.norm.const_mul 2
    · filter_upwards [Measure.ae_ne (volume : Measure ℂ) c] with z hz
      have hR : Tendsto (fun n ↦ 2*r n) atTop (𝓝 (0:ℝ)) := by simpa using hr₀.const_mul 2
      apply tendsto_const_nhds.congr'
      filter_upwards [hR.eventually_lt_const (dist_pos.mpr hz)] with n hRz
      have hOut : z∉ball c (2*r n) := fun h ↦ (mem_ball.mp h).not_ge hRz.le
      simp [ψ,(hZero' n z hOut).1]
  have hOff : ∀ᵐ z ∂(volume : Measure ℂ),z∉S := by
    rw [ae_iff]
    simpa using hS.measure_zero (volume : Measure ℂ)
  have hEq (n : ℕ) : (fun z ↦ K z*crossoverWirtingerBar (gₙ n) z)=ᵐ[volume]
      (fun z ↦ ψ n z*F z-G n z) := by
    filter_upwards [hOff] with z hz
    have hg' : DifferentiableAt ℝ g z :=
      ((hg z hz).contDiffAt (hS.isClosed.isOpen_compl.mem_nhds hz)).differentiableAt one_ne_zero
    have hχ' : DifferentiableAt ℝ (θ n) z := ((hθ n).differentiable one_ne_zero z)
    have hD := crossoverWirtingerBar_mul ((hψ n).differentiable one_ne_zero z) hg'
    have hP : crossoverWirtingerBar (ψ n) z=-crossoverWirtingerBar (θ n) z :=
      crossoverWirtingerBar_one_sub hχ'
    change K z*crossoverWirtingerBar (fun w ↦ ψ n w*g w) z=_
    rw [hD,hP]
    unfold F G
    ring
  have hInt (n : ℕ) : Integrable (fun z ↦ K z*crossoverWirtingerBar (gₙ n) z) :=
    ((hMain n).sub (hErr.1 n)).congr (hEq n).symm
  have hTaylor (n : ℕ) : ContDiffOn ℝ 1 (gₙ n) (S\{c})ᶜ := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    by_cases he : z=c
    · subst z
      have hZ : gₙ n=ᶠ[𝓝 c] (fun _ ↦ (0:ℂ)) := by
        filter_upwards [ball_mem_nhds c (hr n)] with z hz
        have hNorm := (mem_ball.mp hz).le
        rw [dist_eq_norm] at hNorm
        simp [gₙ,ψ,θ,(hOne n (z-c) hNorm).1]
      exact contDiffAt_const.congr_of_eventuallyEq hZ
    · have hz' : z∉S := fun hs ↦ hz ⟨hs,he⟩
      exact ((hψ n).contDiffAt).mul ((hg z hz').contDiffAt (hS.isClosed.isOpen_compl.mem_nhds hz'))
  have hgL₂ (n : ℕ) : MemLp (gₙ n) 2 (volume : Measure ℂ) := by
    refine (hL₂.norm.const_mul (2:ℝ)).mono'
      ((hψ n).continuous.aestronglyMeasurable.mul hL₂.aestronglyMeasurable) ?_
    exact ae_of_all _ fun z ↦ by unfold gₙ; rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB n z) (norm_nonneg _)
  have hEndpoint (n : ℕ) : gₙ n w=g w := by
    have hW : w∉ball c (2*r n) := by
      intro h
      have hNorm := mem_ball.mp h
      rw [dist_eq_norm,norm_sub_rev] at hNorm
      exact (lt_irrefl d) (hNorm.trans_le ((hrSmall n).trans (by linarith)))
    simp [gₙ,ψ,(hZero' n w hW).1]
  refine ⟨gₙ,fun n ↦ ⟨hTaylor n,hgc.mul_left,hgL₂ n,hEndpoint n,hInt n⟩,?_⟩
  have hTA := hMainT.sub hErr.2
  rw [sub_zero] at hTA
  apply hTA.congr'
  exact Eventually.of_forall (fun n ↦ by
    change (∫ z,ψ n z*F z)-(∫ z,G n z)=∫ z,K z*crossoverWirtingerBar (gₙ n) z
    rw [← integral_sub (hMain n) (hErr.1 n)]
    exact (integral_congr_ae (hEq n)).symm)

theorem integral_crossoverWirtingerBar_inv_shift_off_finite_L2 {g : ℂ→ℂ} {S : Set ℂ}
    (hS : S.Finite) (hg : ContDiffOn ℝ 1 g Sᶜ) (hgc : HasCompactSupport g)
    (hL₂ : MemLp g 2 (volume : Measure ℂ)) {w : ℂ} (hw : w∉S)
    (hI : Integrable (fun z : ℂ ↦ (z-w)⁻¹*crossoverWirtingerBar g z)) :
    (∫ z : ℂ,(z-w)⁻¹*crossoverWirtingerBar g z)=-(Real.pi:ℂ)*g w := by
  classical
  have hRec (E : Finset ℂ) : ∀ {g : ℂ→ℂ},ContDiffOn ℝ 1 g (E:Set ℂ)ᶜ →
      HasCompactSupport g → MemLp g 2 (volume : Measure ℂ) → w∉(E:Set ℂ) →
      Integrable (fun z : ℂ ↦ (z-w)⁻¹*crossoverWirtingerBar g z) →
        (∫ z : ℂ,(z-w)⁻¹*crossoverWirtingerBar g z)=-(Real.pi:ℂ)*g w := by
    induction E using Finset.induction_on with
    | empty =>
      intro g hg hgc _ _ _
      have hC : ContDiff ℝ 1 g := contDiffOn_univ.mp (by simpa using hg)
      exact integral_crossoverWirtingerBar_inv_shift hC hgc w
    | @insert c E hc ih =>
      intro g hge hgc hL₂ hwe hIe
      let S' : Set ℂ := ↑(insert c E : Finset ℂ)
      have hSet : S'\{c}=(E:Set ℂ) := by
        ext z
        constructor
        · rintro ⟨hz,hzc⟩
          exact (Finset.mem_insert.mp hz).resolve_left (fun he ↦ hzc (mem_singleton_iff.mpr he))
        · intro hz
          exact ⟨Finset.mem_insert_of_mem hz,fun h ↦ hc (mem_singleton_iff.mp h ▸ hz)⟩
      obtain ⟨G,hG,hLim⟩ := exists_crossoverArcCauchy_remove_point
        (Finset.finite_toSet (insert c E)) hge hgc hL₂ (Finset.mem_insert_self _ _) hwe hIe
      have hW : w∉(E:Set ℂ) := fun h ↦ hwe (Finset.mem_insert_of_mem h)
      have hEach (n : ℕ) : (∫ z : ℂ,(z-w)⁻¹*crossoverWirtingerBar (G n) z)=-(Real.pi:ℂ)*g w := by
        obtain ⟨hDiff,hSupport,hSquare,hEndpoint,hInt⟩ := hG n
        have hDiff' : ContDiffOn ℝ 1 (G n) (E:Set ℂ)ᶜ := by
          change ContDiffOn ℝ 1 (G n) (S'\{c})ᶜ at hDiff
          simpa only [hSet] using hDiff
        exact (ih hDiff' hSupport hSquare hW hInt).trans (congrArg (fun z : ℂ ↦ -(Real.pi:ℂ)*z) hEndpoint)
      exact tendsto_nhds_unique hLim (tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (hEach n).symm))
  exact hRec hS.toFinset (by simpa using hg) hgc hL₂ (by simpa using hw) hI

theorem integral_crossoverWirtingerBar_inv_difference_off_finite_L2 {g : ℂ→ℂ} {S : Set ℂ}
    (hS : S.Finite) (hg : ContDiffOn ℝ 1 g Sᶜ) (hgc : HasCompactSupport g)
    (hL₂ : MemLp g 2 (volume : Measure ℂ)) (h₀ : (0:ℂ)∉S) (h₁ : (1:ℂ)∉S)
    (hI₀ : Integrable (fun z : ℂ ↦ z⁻¹*crossoverWirtingerBar g z))
    (hI₁ : Integrable (fun z : ℂ ↦ (z-1)⁻¹*crossoverWirtingerBar g z)) :
    (∫ z : ℂ,(z⁻¹-(z-1)⁻¹)*crossoverWirtingerBar g z)=(Real.pi:ℂ)*(g 1-g 0) := by
  have h₀' : (∫ z : ℂ,z⁻¹*crossoverWirtingerBar g z)=-(Real.pi:ℂ)*g 0 := by
    simpa only [sub_zero] using integral_crossoverWirtingerBar_inv_shift_off_finite_L2 hS hg hgc hL₂ h₀
      (by simpa only [sub_zero] using hI₀)
  have h₁' := integral_crossoverWirtingerBar_inv_shift_off_finite_L2 hS hg hgc hL₂ h₁ hI₁
  simp_rw [sub_mul]
  rw [integral_sub hI₀ hI₁,h₀',h₁']
  ring

end NHBandPoisson
