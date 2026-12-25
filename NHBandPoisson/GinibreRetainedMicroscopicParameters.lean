module

public import NHBandPoisson.CrossoverMicroscopicGeometry
public import NHBandPoisson.GinibreUnitaryAverageLoss
public import NHBandPoisson.GinibreOrbitalKernelDeterminant

/-! Uniform microscopic parameters for the retained Ginibre integral. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

theorem ginibreHilbertSchmidtSq_diagonal {k : ℕ} (u : Fin k→ℂ) :
    ginibreHilbertSchmidtSq (Matrix.diagonal u)=∑ i, ‖u i‖^2 := by
  rw [ginibreHilbertSchmidtSq,trace_ginibreDiagonal_conj_mul,Complex.ofReal_re]

theorem exists_ginibreRetainedMicroscopicParameters {δ d V : ℝ}
    (hδ : 0<δ) (hd : 0<d) (hV : 0≤V) (k : ℕ) :
    ∃ W₀ : ℕ, ∀ {L W : ℕ}, 1≤L → W₀≤W → 0<W →
    ∀ a : ℂ, δ≤1-‖a‖^2 → ∀ u : Fin k→ℂ, ‖u‖≤V →
      let N : ℝ := (L:ℝ)*W
      let σ := (Real.sqrt N)⁻¹
      let ρ := σ*V
      let z (i : Fin k) := crossoverMicroscopicTestPoint L W a (u i)
      let Z := Matrix.diagonal u
      0≤ρ ∧ ρ≤d ∧ (∀ i, ‖z i‖≤1) ∧ (∀ i, ‖z i-a‖≤ρ) ∧
      (L:ℝ)*ρ=V*Real.sqrt ((L:ℝ)/W) ∧
      σ^2=N⁻¹ ∧ Matrix.diagonal z=a • (1:Matrix (Fin k) (Fin k) ℂ)+(σ:ℂ) • Z ∧
      N*∑ i, ‖z i-a‖^2=ginibreHilbertSchmidtSq Z ∧
      ginibreHilbertSchmidtSq Z≤(k:ℝ)*V^2 := by
  let g := min d (1-Real.sqrt (max 0 (1-δ)))
  have hMax : max (0:ℝ) (1-δ)<1 :=
    max_lt (by norm_num) (sub_lt_self _ hδ)
  have hg : 0<g := lt_min hd (sub_pos.mpr
    ((Real.sqrt_lt_sqrt (le_max_left _ _) hMax).trans_eq Real.sqrt_one))
  obtain ⟨W₀,hW₀⟩ := exists_nat_gt ((V/g)^2)
  refine ⟨W₀,?_⟩
  intro L W hL hWide hW a ha u hu N σ ρ z Z
  have hL' : (1:ℝ)≤L := by exact_mod_cast hL
  have hW' : 0<(W:ℝ) := Nat.cast_pos.mpr hW
  have hN : 0<N := mul_pos (lt_of_lt_of_le zero_lt_one hL') hW'
  have hσ : 0<σ := inv_pos.mpr (Real.sqrt_pos.2 hN)
  have hBig : (V/g)^2≤N := hW₀.le.trans ((Nat.cast_le.mpr hWide).trans
    (le_mul_of_one_le_left hW'.le hL'))
  have hBig' : V/g≤Real.sqrt N := Real.le_sqrt_of_sq_le hBig
  have hρg : ρ≤g := by
    change (Real.sqrt N)⁻¹*V≤g
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀ (Real.sqrt_pos.2 hN)).2
    exact mul_comm (Real.sqrt N) g ▸ (div_le_iff₀ hg).1 hBig'
  have ha' : ‖a‖≤Real.sqrt (max 0 (1-δ)) := Real.le_sqrt_of_sq_le
    ((show ‖a‖^2≤1-δ by linarith only [ha]).trans (le_max_right _ _))
  have hui (i : Fin k) : ‖u i‖≤V := (norm_le_pi_norm u i).trans hu
  have hzi (i : Fin k) : ‖z i-a‖=σ*‖u i‖ := by
    change ‖a+(σ:ℂ)*u i-a‖=_
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg hσ.le]
  have hShift (i : Fin k) : ‖z i-a‖≤ρ := by
    rw [hzi i]
    exact mul_le_mul_of_nonneg_left (hui i) hσ.le
  have hz (i : Fin k) : ‖z i‖≤1 := calc
    ‖z i‖ = ‖a+(z i-a)‖ := by rw [add_sub_cancel]
    _ ≤ ‖a‖+‖z i-a‖ := norm_add_le _ _
    _ ≤ Real.sqrt (max 0 (1-δ))+g := add_le_add ha' ((hShift i).trans hρg)
    _ ≤ 1 := by
      have := min_le_right d (1-Real.sqrt (max 0 (1-δ)))
      unfold g
      linarith only [this]
  have hs : σ^2=N⁻¹ := by unfold σ; rw [inv_pow,Real.sq_sqrt hN.le]
  refine ⟨mul_nonneg hσ.le hV,hρg.trans (min_le_left _ _),hz,hShift,?_,hs,?_,?_,?_⟩
  · change (L:ℝ)*(σ*V)=_
    rw [← mul_assoc,crossover_microscopic_scale (lt_of_lt_of_le zero_lt_one hL') hW',mul_comm]
  · ext i j
    by_cases hij : i=j
    · subst j
      simp [Z,z,crossoverMicroscopicTestPoint,σ,N]
    · simp [Z,Matrix.diagonal_apply_ne _ hij,Matrix.one_apply_ne hij]
  · change N*∑ i, ‖z i-a‖^2=ginibreHilbertSchmidtSq (Matrix.diagonal u)
    rw [ginibreHilbertSchmidtSq_diagonal,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hzi i,mul_pow,← mul_assoc,hs,mul_inv_cancel₀ hN.ne',one_mul]
  · change ginibreHilbertSchmidtSq (Matrix.diagonal u)≤_
    rw [ginibreHilbertSchmidtSq_diagonal]
    calc
      (∑ i, ‖u i‖^2) ≤ ∑ _ : Fin k, V^2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hui i) _
      _ = _ := by simp

end NHBandPoisson
