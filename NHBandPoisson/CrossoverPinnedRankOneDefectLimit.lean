module

public import NHBandPoisson.CrossoverPinnedRankOneNormalizedDefect

/-! The absolute mixed rank-one mass of nonempty defect
sectors vanishes after summing all admissible windings. -/

@[expose] public noncomputable section

open Filter Matrix Set
open scoped Topology BigOperators

namespace NHBandPoisson

private theorem tendsto_crossoverWidth_atTop : Tendsto (fun n : ℕ ↦ (n+1:ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

theorem tendsto_crossoverWidth_mul_geom (ρ : ℝ) (hρ : 0<ρ) (hρ₁ : ρ<1) :
    Tendsto (fun n : ℕ ↦ (n+1:ℝ)*ρ^(n+1)) atTop (𝓝 0) := by
  let d := -Real.log ρ
  have hd : 0<d := neg_pos.mpr (Real.log_neg hρ hρ₁)
  have hN : Tendsto (fun n : ℕ ↦ (n+1:ℝ)*d) atTop atTop :=
    tendsto_crossoverWidth_atTop.atTop_mul_const hd
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hN).const_mul d⁻¹
  simp only [mul_zero] at h
  convert h using 1
  funext n
  rw [Function.comp_apply,pow_one,← Real.exp_log hρ,← Real.exp_nat_mul]
  have hlog : Real.log ρ ≠ 0 := (Real.log_neg hρ hρ₁).ne
  push_cast
  unfold d
  rw [show -( ( (n:ℝ)+1) * -Real.log ρ) = ((n:ℝ)+1)*Real.log ρ by ring]
  field_simp [hlog]

set_option maxHeartbeats 2100000 in
theorem exists_crossoverPinnedRankOneDefectMass_tendsto_zero_along_width
    {δ A B : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hA : 0≤A)
    (l k : ℕ → ℕ) (a : ℕ → ℂ) (m : ℕ → Finset ℤ)
    (hk : Tendsto k atTop atTop)
    (hl : ∀ᶠ n in atTop, 3≤l n+1)
    (hAspect : ∀ᶠ n in atTop, ((l n+1:ℕ):ℝ)≤A*(k n+1:ℝ))
    (hBulk : ∀ᶠ n in atTop, δ≤1-‖a n‖^2)
    (hWinding : ∀ᶠ n in atTop, ((m n).card:ℝ)≤B*(k n+1:ℝ)) :
    ∃ ε₀ : ℝ, 0<ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀,
      let I (n : ℕ) := Fin (l n+1) × (Fin 1 × Fin 1)
      ∀ (P : ∀ n : ℕ, ℤ → (Fin (l n) → ℝ × ℝ) → Matrix (I n ⊕ I n) (Fin 2) ℂ)
        (Q : ∀ n : ℕ, ℤ → (Fin (l n) → ℝ × ℝ) → Matrix (Fin 2) (I n ⊕ I n) ℂ)
        (f : ∀ n : ℕ, ℤ → (Fin (l n) → ℝ × ℝ) → ℝ),
      (∀ n j z, (P n j z)ᴴ*(P n j z)=1) → (∀ n j z, (Q n j z)*(Q n j z)ᴴ=1) →
      (∀ n j z, f n j z ≤ Real.exp (∑ i, |(crossoverPinnedScalarPair (2*Real.pi*(j:ℝ)) z i).1|)) →
      Tendsto (fun n ↦ ∑ j ∈ m n,
        ∑ D ∈ (Finset.univ : Finset (Fin (l n+1))).powerset.erase ∅,
          crossoverPinnedRankOneNormalizedDefectMass (2*Real.pi*(j:ℝ)) ε D (k n) (a n)
            (P n j) (Q n j) (f n j)) atTop (𝓝 0) := by
  obtain ⟨ε₀,C,K,ρ,c,α,C₁,hε₀,hC,hK,hρ,hρ₁,hc,hc₁,hα,hC₁,N,H⟩ :=
    exists_crossoverPinnedRankOneNormalizedDefectMass_le hδ hδ₁
  refine ⟨ε₀,hε₀,?_⟩
  intro ε hε I P Q f hP hQ hf
  let W (n : ℕ) : ℝ := (k n+1:ℝ)
  let L (n : ℕ) := l n+1
  let q (n : ℕ) := ‖a n‖^2
  let M (n : ℕ) (D : Finset (Fin (L n))) :=
    K^(D.card+1)*crossoverScalarDefectMajorant (L n) (q n) (W n) ε δ c α C C₁ D.card
  have hW : Tendsto W atTop atTop := tendsto_crossoverWidth_atTop.comp hk
  have hSqrt : Tendsto (fun n ↦ Real.sqrt (W n)) atTop atTop := Real.tendsto_sqrt_atTop.comp hW
  have hq : ∀ᶠ n in atTop, q n ≤ 1-δ := hBulk.mono fun n hn ↦ by unfold q; linarith only [hn]
  have hBig := (tendsto_crossoverScalarDefectMajorant_weighted_sum W q L hW (B := C) hA hδ hc hα hε.1
    hC₁.le (H := 0) (by norm_num) hK hAspect hq 1).const_mul (C*Real.exp 1*B)
  simp only [zero_mul,mul_zero,Real.exp_zero,mul_one,pow_one] at hBig
  have hGeom : ∀ᶠ n in atTop, (C*A)*(W n*ρ^(k n+1)) ≤ 1 := by
    have h := ((tendsto_crossoverWidth_mul_geom ρ hρ hρ₁).comp hk).const_mul (C*A)
    rw [mul_zero] at h
    exact h.eventually_le_const (by norm_num)
  have hMin : 0 < min (δ/9) c := lt_min (by positivity) hc
  have hTail : ∀ᶠ n in atTop, C≤α*W n ∧ 4*C≤Real.sqrt (W n) ∧
      2≤min (δ/9) c * Real.sqrt (W n) := by
    filter_upwards [hW.eventually_ge_atTop (C/α),hSqrt.eventually_ge_atTop (4*C),
      hSqrt.eventually_ge_atTop (2/min (δ/9) c)] with n hn hS hG
    exact ⟨(div_le_iff₀ hα).mp hn |>.trans_eq (mul_comm _ _), hS,
      (div_le_iff₀ hMin).mp hG |>.trans_eq (mul_comm _ _)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBig ?_ ?_
  · filter_upwards [hBulk] with n ha
    refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun D _ ↦ ?_
    unfold crossoverPinnedRankOneNormalizedDefectMass
    dsimp only
    apply div_nonneg (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)
    apply mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg ?_ _)) (sq_nonneg _)
    unfold crossoverRadialGammaConstant
    positivity
  · filter_upwards [(tendsto_atTop.1 hk) N,hl,hAspect,hBulk,hWinding,hGeom,hTail] with n hn hnL hL ha hM hGeom' hTail'
    have hW₀ : 0≤W n := by unfold W; positivity
    have hR : 0 ≤ ρ^(k n+1) := pow_nonneg hρ.le _
    have hE : C*((L n:ℕ):ℝ)*ρ^(k n+1) ≤ 1 := by
      calc
        _ ≤ C*(A*W n)*ρ^(k n+1) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hL hC.le) hR
        _ = (C*A)*(W n*ρ^(k n+1)) := by ring
        _ ≤ _ := hGeom'
    have hqBound : 0≤1-q n := by unfold q; linarith only [ha,hδ]
    have hM₀ (D : Finset (Fin (L n))) : 0≤M n D := by
      have hK₀ : 0≤K := zero_le_one.trans hK
      unfold M crossoverScalarDefectMajorant
      positivity
    have hSum₀ : 0≤∑ D ∈ (Finset.univ : Finset (Fin (L n))).powerset.erase ∅, M n D :=
      Finset.sum_nonneg fun D _ ↦ hM₀ D
    let V := ∑ D ∈ (Finset.univ : Finset (Fin (L n))).powerset.erase ∅, M n D
    have hTerm (j : ℤ) (D : Finset (Fin (L n))) :
        crossoverPinnedRankOneNormalizedDefectMass (2*Real.pi*(j:ℝ)) ε D (k n) (a n)
          (P n j) (Q n j) (f n j) ≤ (C*Real.exp 1)*M n D := by
      refine (H (k n) hn hnL (a n) ha ε hε D _ (P n j) (Q n j) (f n j)
        (hP n j) (hQ n j) (hf n j) hTail'.1 hTail'.2.1 hTail'.2.2).trans ?_
      change (C*Real.exp (C*((L n:ℕ):ℝ)*ρ^(k n+1)))*K^(D.card+1)*_ ≤ _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) hC.le)
        (hM₀ D)
    calc
      _ ≤ ∑ _j ∈ m n, (C*Real.exp 1)*V := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        unfold V
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun D _ ↦ hTerm j D
      _ = ((m n).card:ℝ)*((C*Real.exp 1)*V) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ (B*W n)*((C*Real.exp 1)*V) := mul_le_mul_of_nonneg_right hM (by dsimp only [V]; positivity)
      _ = _ := by unfold V M; ring

set_option maxHeartbeats 2100000 in
theorem exists_crossoverPinnedRankOneDefectMass_tendsto_zero
    {δ A B : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hA : 0≤A)
    (l : ℕ → ℕ) (a : ℕ → ℂ) (m : ℕ → Finset ℤ)
    (hl : ∀ᶠ n in atTop, 3≤l n+1)
    (hAspect : ∀ᶠ n in atTop, ((l n+1:ℕ):ℝ)≤A*(n+1:ℝ))
    (hBulk : ∀ᶠ n in atTop, δ≤1-‖a n‖^2)
    (hWinding : ∀ᶠ n in atTop, ((m n).card:ℝ)≤B*(n+1:ℝ)) :
    ∃ ε₀ : ℝ, 0<ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀,
      let I (n : ℕ) := Fin (l n+1) × (Fin 1 × Fin 1)
      ∀ (P : ∀ n : ℕ, ℤ → (Fin (l n) → ℝ × ℝ) → Matrix (I n ⊕ I n) (Fin 2) ℂ)
        (Q : ∀ n : ℕ, ℤ → (Fin (l n) → ℝ × ℝ) → Matrix (Fin 2) (I n ⊕ I n) ℂ)
        (f : ∀ n : ℕ, ℤ → (Fin (l n) → ℝ × ℝ) → ℝ),
      (∀ n j z, (P n j z)ᴴ*(P n j z)=1) → (∀ n j z, (Q n j z)*(Q n j z)ᴴ=1) →
      (∀ n j z, f n j z ≤ Real.exp (∑ i, |(crossoverPinnedScalarPair (2*Real.pi*(j:ℝ)) z i).1|)) →
      Tendsto (fun n ↦ ∑ j ∈ m n,
        ∑ D ∈ (Finset.univ : Finset (Fin (l n+1))).powerset.erase ∅,
          crossoverPinnedRankOneNormalizedDefectMass (2*Real.pi*(j:ℝ)) ε D n (a n)
            (P n j) (Q n j) (f n j)) atTop (𝓝 0) := by
  exact exists_crossoverPinnedRankOneDefectMass_tendsto_zero_along_width hδ hδ₁ hA l id a m
    tendsto_id hl hAspect hBulk hWinding

end NHBandPoisson
