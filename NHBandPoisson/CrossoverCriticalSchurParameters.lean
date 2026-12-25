module

public import NHBandPoisson.CrossoverMicroscopicGeometry

/-! Physical heat time and the marked diagonal obey the critical
bounds required by the retained Schur integral. -/

@[expose] public noncomputable section

open Filter Matrix
open scoped Topology BigOperators

namespace NHBandPoisson

theorem crossoverCriticalSchur_heat_schedule (l W : ℕ→ℕ) (q : ℕ→ℝ)
    {δ q₀ τ : ℝ} (hδ : 0<δ) (hBulk : ∀ n,q n≤1-δ) (hq : Tendsto q atTop (𝓝 q₀))
    (hW : ∀ n,0<W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    let c n := 2*(1-q n)/3
    let S := (2*(1-q₀)/3)⁻¹
    let t n := ((W n:ℝ)*c n)⁻¹
    0<S ∧ (∀ n,0<t n) ∧ Tendsto t atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (W n:ℝ)*t n) atTop (𝓝 S) ∧
    Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 (τ*S)) ∧
    (∀ n,(W n:ℝ)*(1-q n)/3=(2*t n)⁻¹) := by
  intro c S t
  have hq₀ : q₀≤1-δ := le_of_tendsto hq (.of_forall hBulk)
  have hc₀ : 0<2*(1-q₀)/3 := by linarith only [hδ,hq₀]
  have hc (n : ℕ) : 0<c n := by dsimp only [c]; linarith only [hδ,hBulk n]
  have hW' (n : ℕ) : 0<(W n:ℝ) := by exact_mod_cast hW n
  have ht (n : ℕ) : 0<t n := inv_pos.mpr (mul_pos (hW' n) (hc n))
  have hcLim : Tendsto c atTop (𝓝 (2*(1-q₀)/3)) := ((hq.const_sub 1).const_mul 2).div_const 3
  have hInv : Tendsto (fun n ↦ (c n)⁻¹) atTop (𝓝 S) := hcLim.inv₀ hc₀.ne'
  have hTime₀ : Tendsto t atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hWide).mul hInv
    simpa only [Function.comp_apply,zero_mul,← mul_inv,t] using h
  have hWt : Tendsto (fun n ↦ (W n:ℝ)*t n) atTop (𝓝 S) := by
    apply hInv.congr
    intro n
    change (c n)⁻¹=(W n:ℝ)*((W n:ℝ)*c n)⁻¹
    rw [mul_inv,← mul_assoc,mul_inv_cancel₀ (hW' n).ne',one_mul]
  have hLt : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 (τ*S)) := by
    apply (hRatio.mul hWt).congr
    intro n
    rw [← mul_assoc,div_mul_cancel₀ _ (hW' n).ne']
  refine ⟨inv_pos.mpr hc₀,ht,hTime₀,hWt,hLt,?_⟩
  intro n
  apply mul_right_cancel₀ (mul_pos two_pos (ht n)).ne'
  rw [inv_mul_cancel₀ (mul_pos two_pos (ht n)).ne']
  calc
    _ = ((W n:ℝ)*c n)*t n := by unfold c; ring
    _ = 1 := mul_inv_cancel₀ (mul_pos (hW' n) (hc n)).ne'

theorem crossoverCriticalSchur_marked_diagonal {k : ℕ} (d : Fin k→ℂ)
    (l W : ℕ→ℕ) (a : ℕ→ℂ) {δ τ b : ℝ} (hδ : 0<δ) (hb : 0<b)
    (hBulk : ∀ n,δ≤1-‖a n‖^2) (hW : ∀ n,0<W n)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    let σ n := (Real.sqrt ((l n+1:ℝ)*(W n:ℝ)))⁻¹
    let z n (i : Fin k) := crossoverMicroscopicTestPoint (l n+1:ℝ) (W n:ℝ) (a n) (d i)
    let R := ∑ i, ‖d i‖
    let ρ n := σ n*R
    let M := Matrix.diagonal d
    ∀ᶠ n in atTop, (∀ i,‖z n i‖≤1) ∧ 0≤ρ n ∧ ρ n≤b ∧ (∀ i,‖z n i-a n‖≤ρ n) ∧
      (l n+1:ℝ)*ρ n≤Real.sqrt (τ+1)*R ∧
      (σ n)^2=((l n+1:ℝ)*(W n:ℝ))⁻¹ ∧
      Matrix.diagonal (z n)=a n • (1:Matrix (Fin k) (Fin k) ℂ)+(σ n:ℂ) • M := by
  intro σ z R ρ M
  have hR : 0≤R := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hL (n : ℕ) : 0<(l n+1:ℝ) := by positivity
  have hW' (n : ℕ) : 0<(W n:ℝ) := by exact_mod_cast hW n
  have hDen : Tendsto (fun n ↦ (l n+1:ℝ)*(W n:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_mul_of_one_le_left (hW' n).le
      (by linarith only [Nat.cast_nonneg (α:=ℝ) (l n)])) hWide
  have hlim : Tendsto ρ atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hDen)).mul_const R
    simpa only [ρ,σ,Function.comp_apply,zero_mul] using h
  have hρ₀ (n : ℕ) : 0≤ρ n := mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hR
  have hOff (n : ℕ) (i : Fin k) : ‖z n i-a n‖≤ρ n := by
    change ‖a n+(σ n:ℂ)*d i-a n‖≤_
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ ↦ norm_nonneg (d j)) (Finset.mem_univ i))
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  filter_upwards [hlim.eventually_le_const hb,hlim.eventually_le_const (half_pos hδ),
    hRatio.eventually_le_const (show τ<τ+1 by linarith)] with n hρb hρδ hRatioN
  have ha : ‖a n‖≤1-δ/2 := by nlinarith only [hBulk n,sq_nonneg (‖a n‖-1)]
  refine ⟨fun i ↦ ?_,hρ₀ n,hρb,hOff n,?_,?_,?_⟩
  · have he : z n i=z n i-a n+a n := (sub_add_cancel _ _).symm
    exact (he ▸ norm_add_le _ _).trans (by linarith only [hρδ,hOff n i,ha])
  · change (l n+1:ℝ)*(σ n*R)≤_
    rw [← mul_assoc,show (l n+1:ℝ)*σ n=Real.sqrt ((l n+1:ℝ)/(W n:ℝ)) from
      crossover_microscopic_scale (hL n) (hW' n)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hRatioN) hR
  · unfold σ
    rw [inv_pow,Real.sq_sqrt (mul_nonneg (hL n).le (hW' n).le)]
  · ext i j
    by_cases hij : i=j
    · subst j
      simp [M,z,crossoverMicroscopicTestPoint,σ,Matrix.smul_apply,smul_eq_mul]
    · simp [M,hij,Matrix.smul_apply]

end NHBandPoisson
