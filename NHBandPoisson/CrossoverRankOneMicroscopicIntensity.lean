module

public import NHBandPoisson.CrossoverMicroscopicGeometry
public import NHBandPoisson.CrossoverRankOneMixedHaarBound

/-! At microscopic distance the normalized mixed intensity has a bound
with constants independent of the radius of the displacement window. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 3000000 in
theorem exists_eventually_crossoverRankOneMicroscopicIntensity_le
    {δ T : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hT : 0<T) :
    ∃ A B : ℝ, 0<A ∧ 0<B ∧
      ∀ (l k : ℕ→ℕ) (a : ℕ→ℂ) (a₀ : ℂ), Tendsto k atTop atTop →
      Tendsto a atTop (𝓝 a₀) → δ<1-‖a₀‖^2 →
      (∀ᶠ n in atTop, 3≤l n+1 ∧ ((l n+1:ℕ):ℝ)≤T*(k n+1:ℝ)) →
      ∀ R≥(0:ℝ), ∀ᶠ n in atTop, ∀ u : ℂ, ‖u‖≤R →
        let d := crossoverRankOneRingLayout (l n) (k n)
        let q := schurFlagRingPivots d (by omega : 1≤1+k n)
        let N := (k n+1)*(l n+1)
        let z := crossoverMicroscopicTestPoint ((l n+1:ℕ):ℝ) (k n+1:ℝ) (a n) u
        let I := crossoverRankOnePinTestIntensity d q (a n) z
        I≠⊤ ∧ I.toReal/((N:ℝ)/Real.pi) ≤
          Real.exp ((N:ℝ)*(‖z‖^2-‖a n‖^2))*(A*Real.exp (B*R)) := by
  obtain ⟨C,D,hC,hD,H⟩ := exists_eventually_crossoverRankOnePinTestIntensity_normalized_le hδ hδ₁ hT
  refine ⟨C*Real.exp D,3*D*Real.sqrt T,by positivity,by positivity,?_⟩
  intro l k a a₀ hk ha hA hL R hR
  let L (n : ℕ) := ((l n+1:ℕ):ℝ)
  let W (n : ℕ) := (k n+1:ℝ)
  let S : Set ℂ := {u | ‖u‖≤R}
  let P (n : ℕ) (u : ℂ) :=
    let d := crossoverRankOneRingLayout (l n) (k n)
    let q := schurFlagRingPivots d (by omega : 1≤1+k n)
    let N := (k n+1)*(l n+1)
    let z := crossoverMicroscopicTestPoint (L n) (W n) (a n) u
    let I := crossoverRankOnePinTestIntensity d q (a n) z
    I≠⊤ ∧ I.toReal/((N:ℝ)/Real.pi) ≤
      Real.exp ((N:ℝ)*(‖z‖^2-‖a n‖^2))*((C*Real.exp D)*Real.exp ((3*D*Real.sqrt T)*R))
  change ∀ᶠ n in atTop,∀ u∈S,P n u
  refine eventually_atTop_forall_of_sequences (show S.Nonempty from ⟨0,by simpa only [S,mem_ofPred_eq,norm_zero]⟩) P ?_
  intro u hu
  let z (n : ℕ) := crossoverMicroscopicTestPoint (L n) (W n) (a n) (u n)
  have hLn (n : ℕ) : 1≤L n := by unfold L; exact_mod_cast Nat.succ_le_succ (Nat.zero_le (l n))
  have hWn (n : ℕ) : 0<W n := by unfold W; positivity
  have hW : Tendsto W atTop atTop := by
    have ht : Tendsto (fun j : ℕ ↦ (j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h := ht.comp (tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hk)
    exact h.congr (fun n ↦ by simp only [Function.comp_apply,Nat.cast_succ,W])
  have hz : Tendsto z atTop (𝓝 a₀) := tendsto_crossoverMicroscopicTestPoint L W hLn hW a u a₀ ha hR hu
  let b (x : ℂ) := 1-‖x‖^2
  have hb : Continuous b := continuous_const.sub (continuous_norm.pow _)
  have hB₀ : ∀ᶠ n in atTop, δ≤b (a n) := ((hb.tendsto a₀).comp ha).eventually (Ici_mem_nhds hA)
  have hB₁ : ∀ᶠ n in atTop, δ≤b (z n) := ((hb.tendsto a₀).comp hz).eventually (Ici_mem_nhds hA)
  have hBulk : ∀ᶠ n in atTop, 3≤l n+1 ∧ δ≤1-‖a n‖^2 ∧ δ≤1-‖z n‖^2 := by
    filter_upwards [hL,hB₀,hB₁] with n hn hn₀ hn₁
    exact ⟨hn.1,hn₀,hn₁⟩
  have hGap : Tendsto (fun n ↦ |‖z n‖^2-‖a n‖^2|) atTop (𝓝 0) := by
    have h := ((hz.norm.pow 2).sub (ha.norm.pow 2)).abs
    simpa only [sub_self,abs_zero] using h
  let G := 2*Real.sqrt T*R+1
  let S₀ := Real.sqrt T*R
  have hCtrl : ∀ᶠ n in atTop, L n≤T*W n ∧ L n*|‖z n‖^2-‖a n‖^2|≤G ∧ L n*‖z n-a n‖≤ S₀ := by
    filter_upwards [hL,hB₀,hW.eventually_ge_atTop (R^2)] with n hn haₙ hw
    have hAn : ‖a n‖≤1 := by
      have h := hδ.trans_le haₙ
      change 0<1-‖a n‖^2 at h
      nlinarith only [h,norm_nonneg (a n)]
    have hDiv : L n/W n≤T := (div_le_iff₀ (hWn n)).mpr hn.2
    have hWide : R^2/W n≤1 := (div_le_iff₀ (hWn n)).mpr (hw.trans_eq (one_mul _).symm)
    have hh := crossoverMicroscopicTestPoint_scaled_bounds (zero_lt_one.trans_le (hLn n))
      (hWn n) hDiv (a n) (u n) hAn (hu n) hWide
    exact ⟨hn.2,by simpa only [G,mul_one] using hh.1,hh.2⟩
  have hBound := H l k a z hk hBulk hGap (show 0≤G by unfold G; positivity)
    (show 0≤S₀ by unfold S₀; positivity) hCtrl
  filter_upwards [hBound] with n hn
  refine ⟨hn.1,hn.2.trans_eq ?_⟩
  have hExp : D*(G+S₀)=D+(3*D*Real.sqrt T)*R := by unfold G S₀; ring
  rw [hExp,Real.exp_add]
  ring

end NHBandPoisson
