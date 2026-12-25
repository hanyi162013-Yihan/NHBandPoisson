module

public import NHBandPoisson.CrossoverBulkRetainedBorderBound
public import NHBandPoisson.CrossoverBulkMicroscopicSchurTail

/-! The trace-free microscopic source meets both the moving spectral
support bounds and the physical Schur energy criterion. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ

theorem eventually_crossoverBulkMicroscopicSource_bounds_movingOffsets
    (l W : ℕ→ℕ) (hW : ∀ n,0<W n)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (a : ℕ→ℂ) (ha : ∀ n,δ≤1-‖a n‖^2) (d : ℕ→F→ℂ)
    {V : ℝ} (hV : 0≤V) (hD : ∀ᶠ n in atTop,‖d n‖≤V) :
    let σ n := (Real.sqrt ((l n+1:ℝ)*W n))⁻¹
    let z (n : ℕ) (i : F) := a n+(σ n:ℂ)*d n i
    let ρ n := σ n*(V+1)
    let R := (V+1)*Real.sqrt (τ+1)
    (∀ n,(σ n)^2=((l n+1:ℝ)*(W n:ℝ))⁻¹ ∧
      diagonal (z n)=a n • (1:M)+(σ n:ℂ) • diagonal (d n)) ∧
    0≤R ∧
    ∀ e>0,∀ᶠ n in atTop,0≤ρ n ∧ ρ n≤e ∧ (l n+1:ℝ)*ρ n≤R ∧
      ∀ i,‖z n i‖≤1 ∧ ‖z n i-a n‖≤ρ n := by
  intro σ z ρ R
  have hLW n : 0<(l n+1:ℝ)*(W n:ℝ) := mul_pos (by positivity) (Nat.cast_pos.mpr (hW n))
  have hs n : (σ n)^2=((l n+1:ℝ)*(W n:ℝ))⁻¹ := by
    unfold σ
    rw [inv_pow,Real.sq_sqrt (hLW n).le]
  have hσ n : 0≤σ n := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hDiag n : diagonal (z n)=a n • (1:M)+(σ n:ℂ) • diagonal (d n) := by
    ext i j
    by_cases hij : i=j
    · subst j
      simp [z,Matrix.smul_apply,smul_eq_mul]
    · simp [z,Matrix.diagonal_apply_ne _ hij,Matrix.one_apply_ne hij]
  have hScale : Tendsto σ atTop (𝓝 0) := by
    have hMass : Tendsto (fun n ↦ (l n+1:ℝ)*(W n:ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ le_mul_of_one_le_left (Nat.cast_nonneg (W n))
        (by linarith only [Nat.cast_nonneg (α:=ℝ) (l n)])) hWide
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hMass)
  have hρ : Tendsto ρ atTop (𝓝 0) := by
    simpa only [zero_mul,ρ] using hScale.mul_const (V+1)
  have hδ₀ : 0<1-Real.sqrt (1-δ) := sub_pos.mpr (by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (sub_nonneg.mpr hδ₁) (sub_lt_self 1 hδ))
  refine ⟨fun n ↦ ⟨hs n,hDiag n⟩,by unfold R; positivity,?_⟩
  intro e he
  filter_upwards [hρ.eventually_le_const (lt_min he hδ₀),
    hRatio.eventually_le_const (lt_add_one τ),hD] with n hn hRatio₀ hDn
  have hP n : 0≤ρ n := mul_nonneg (hσ n) (by positivity)
  have hB : (l n+1:ℝ)*σ n≤Real.sqrt (τ+1) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [mul_pow,hs,Real.sq_sqrt (by positivity)]
    have hL : (l n+1:ℝ)≠0 := (by positivity : 0<(l n+1:ℝ)).ne'
    rw [show (l n+1:ℝ)^2*((l n+1:ℝ)*(W n:ℝ))⁻¹=(l n+1:ℝ)/(W n:ℝ) from by
      have hw₀ : (W n:ℝ)≠0 := (Nat.cast_pos.mpr (hW n)).ne'
      field_simp [hL,hw₀]]
    exact hRatio₀
  have hB' : (l n+1:ℝ)*ρ n≤R := by
    unfold ρ R
    rw [← mul_assoc,mul_comm (V+1)]
    exact mul_le_mul_of_nonneg_right hB (by positivity)
  refine ⟨hP n,hn.trans (min_le_left _ _),hB',fun i ↦ ?_⟩
  have hoff : ‖(σ n:ℂ)*d n i‖≤ρ n := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hσ n)]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ _).trans (hDn.trans (le_add_of_nonneg_right zero_le_one))) (hσ n)
  have han : ‖a n‖≤Real.sqrt (1-δ) := Real.le_sqrt_of_sq_le (by linarith only [ha n])
  refine ⟨(norm_add_le _ _).trans ?_,?_⟩
  · linarith only [han,hoff,hn.trans (min_le_right _ _)]
  · change ‖a n+(σ n:ℂ)*d n i-a n‖≤ρ n
    rw [add_sub_cancel_left]
    exact hoff

theorem eventually_crossoverBulkMicroscopicSource_bounds
    (l W : ℕ→ℕ) (hW : ∀ n,0<W n)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (a : ℕ→ℂ) (ha : ∀ n,δ≤1-‖a n‖^2) (d : F→ℂ) :
    let σ n := (Real.sqrt ((l n+1:ℝ)*W n))⁻¹
    let z (n : ℕ) (i : F) := a n+(σ n:ℂ)*d i
    let ρ n := σ n*(‖d‖+1)
    let R := (‖d‖+1)*Real.sqrt (τ+1)
    (∀ n,(σ n)^2=((l n+1:ℝ)*(W n:ℝ))⁻¹ ∧
      diagonal (z n)=a n • (1:M)+(σ n:ℂ) • diagonal d) ∧
    0≤R ∧
    ∀ e>0,∀ᶠ n in atTop,0≤ρ n ∧ ρ n≤e ∧ (l n+1:ℝ)*ρ n≤R ∧
      ∀ i,‖z n i‖≤1 ∧ ‖z n i-a n‖≤ρ n :=
  eventually_crossoverBulkMicroscopicSource_bounds_movingOffsets l W hW hWide hδ hδ₁ hτ hRatio a ha (fun _ ↦ d)
    (norm_nonneg _) (.of_forall fun _ ↦ le_rfl)

theorem crossoverBulkMicroscopicSchur_energy_lt_imp_mem_ball
    {l : ℕ} (x : GinibreHermitianComponent (k+1)→RingIncrements (l+1))
    {B b : ℝ} (hB : 0<B) (hb : 0≤b) (hFrame : ∀ i,‖ginibreFramePhysicalPrefix x i‖≤B)
    (d : F→ℂ) (s : FlagLowerEntry (k+1)→ℂ) {W : ℝ} (hW : 0<W)
    (h : W*ginibreRingPhysicalSchurCost x
      ((((Real.sqrt ((l+1:ℝ)*W))⁻¹:ℝ):ℂ) • schurFlagUpperOfSpectral d s)<(b/B)^2) :
    s∈Metric.closedBall 0 b := by
  by_contra hs
  exact (not_lt_of_ge (ginibreCanonicalMicroscopicSchur_energy_ge_of_not_mem_ball_physical x hB hb hFrame d s hW hs)) h

end NHBandPoisson
