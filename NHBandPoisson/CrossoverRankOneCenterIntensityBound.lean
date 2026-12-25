module

public import NHBandPoisson.CrossoverRankOneMicroscopicIntensity
public import NHBandPoisson.CrossoverWindowExponentialBound

/-! In a microscopic disk at the spectral center the two-source
intensity is uniformly bounded in units of the matrix size. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal Topology

namespace NHBandPoisson

theorem crossoverMicroscopicTestPoint_center_testEnergy_le
    {L W : ℝ} (hL : 0<L) (hW : 0<W) (a u : ℂ) {R S : ℝ}
    (hA : ‖a‖≤R) (hu : ‖u‖≤S) :
    let a₀ := crossoverMicroscopicTestPoint L W 0 a
    let z := crossoverMicroscopicTestPoint L W a₀ u
    L*W*(‖z‖^2-‖a₀‖^2)≤(R+S)^2 := by
  intro a₀ z
  let ε := (Real.sqrt (L*W))⁻¹
  have hLW := mul_pos hL hW
  have hε : 0≤ε := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have ha : a₀=(ε:ℂ)*a := by unfold a₀ crossoverMicroscopicTestPoint; rw [zero_add]
  have hz : z=(ε:ℂ)*(a+u) := by unfold z crossoverMicroscopicTestPoint; rw [ha,mul_add]
  have hNorm : L*W*‖z‖^2=‖a+u‖^2 := by
    rw [hz,norm_mul,Complex.norm_real,Real.norm_of_nonneg hε,mul_pow,← mul_assoc]
    have h := Real.sq_sqrt hLW.le
    have hε₂ : L*W*ε^2=1 := by unfold ε; rw [inv_pow,h,mul_inv_cancel₀ hLW.ne']
    rw [hε₂,one_mul]
  calc
    _ ≤ L*W*‖z‖^2 := mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hLW.le
    _ = ‖a+u‖^2 := hNorm
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add hA hu)) 2

set_option maxHeartbeats 2200000 in
theorem exists_eventually_crossoverRankOneCenterPinTestIntensity_le
    {T : ℝ} (hT : 0<T) (R S : ℝ) (hR : 0≤R) (hS : 0≤S) :
    ∃ C : ℝ, 0<C ∧ ∀ (l k : ℕ→ℕ), Tendsto k atTop atTop →
      (∀ᶠ n in atTop, 3≤l n+1 ∧ ((l n+1:ℕ):ℝ)≤T*(k n+1:ℝ)) →
      ∀ᶠ n in atTop, ∀ a u : ℂ, ‖a‖≤R → ‖u‖≤S →
        let d := crossoverRankOneRingLayout (l n) (k n)
        let q := schurFlagRingPivots d (by omega : 1≤1+k n)
        let L := ((l n+1:ℕ):ℝ)
        let W := (k n+1:ℝ)
        let a₀ := crossoverMicroscopicTestPoint L W 0 a
        let z := crossoverMicroscopicTestPoint L W a₀ u
        crossoverRankOnePinTestIntensity d q a₀ z≤ENNReal.ofReal ((L*W)*C) := by
  obtain ⟨A,B,hA,hB,H⟩ :=
    exists_eventually_crossoverRankOneMicroscopicIntensity_le
      (δ:=1/2) (by norm_num) (by norm_num) hT
  let C := Real.exp ((R+S)^2)*(A*Real.exp (B*S))/Real.pi
  refine ⟨C,by unfold C; positivity,?_⟩
  intro l k hk hL
  let L (n : ℕ) := ((l n+1:ℕ):ℝ)
  let W (n : ℕ) := (k n+1:ℝ)
  let D : Set ℂ := {a | ‖a‖≤R}
  let P (n : ℕ) (a : ℂ) := ∀ u : ℂ, ‖u‖≤S →
    let d := crossoverRankOneRingLayout (l n) (k n)
    let q := schurFlagRingPivots d (by omega : 1≤1+k n)
    let a₀ := crossoverMicroscopicTestPoint (L n) (W n) 0 a
    let z := crossoverMicroscopicTestPoint (L n) (W n) a₀ u
    crossoverRankOnePinTestIntensity d q a₀ z≤ENNReal.ofReal (L n*W n*C)
  have hEmpty : D.Nonempty := ⟨0,by simpa only [D,mem_ofPred_eq,norm_zero]⟩
  have hUniform : ∀ᶠ n in atTop,∀ a∈D,P n a := by
    refine eventually_atTop_forall_of_sequences hEmpty P ?_
    intro a ha
    let a₀ (n : ℕ) := crossoverMicroscopicTestPoint (L n) (W n) 0 (a n)
    have hLn (n : ℕ) : 1≤L n := by unfold L; exact_mod_cast Nat.succ_le_succ (Nat.zero_le (l n))
    have hWn (n : ℕ) : 0<W n := by unfold W; positivity
    have hW : Tendsto W atTop atTop := by
      have ht : Tendsto (fun n : ℕ ↦ (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      have h := ht.comp (tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hk)
      exact h.congr (fun n ↦ by simp only [Function.comp_apply,Nat.cast_succ,W])
    have ht : Tendsto a₀ atTop (𝓝 0) := tendsto_crossoverMicroscopicTestPoint L W hLn hW
      (fun _ ↦ 0) a 0 tendsto_const_nhds hR ha
    have h := H l k a₀ 0 hk ht (by norm_num) hL S hS
    filter_upwards [h] with n hn
    intro u hu
    let d := crossoverRankOneRingLayout (l n) (k n)
    let q := schurFlagRingPivots d (by omega : 1≤1+k n)
    let z := crossoverMicroscopicTestPoint (L n) (W n) (a₀ n) u
    let I := crossoverRankOnePinTestIntensity d q (a₀ n) z
    have hN : (((k n+1)*(l n+1):ℕ):ℝ)=L n*W n := by unfold L W; push_cast; ring
    have hK : 0<L n*W n/Real.pi := div_pos
      (mul_pos (zero_lt_one.trans_le (hLn n)) (hWn n)) Real.pi_pos
    obtain ⟨hTop,hBnd⟩ := hn u hu
    change I≠⊤ at hTop
    change I.toReal/((((k n+1)*(l n+1):ℕ):ℝ)/Real.pi)≤_ at hBnd
    rw [hN] at hBnd
    have hBnd' := (div_le_iff₀ hK).mp hBnd
    have hExp := crossoverMicroscopicTestPoint_center_testEnergy_le
      (zero_lt_one.trans_le (hLn n)) (hWn n) (a n) u (ha n) hu
    change I≤ENNReal.ofReal (L n*W n*C)
    rw [← ENNReal.ofReal_toReal hTop]
    apply ENNReal.ofReal_le_ofReal
    refine hBnd'.trans ?_
    calc
      _ ≤ (Real.exp ((R+S)^2)*(A*Real.exp (B*S)))*(L n*W n/Real.pi) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hExp) (by positivity)) hK.le
      _ = _ := by unfold C; ring
  filter_upwards [hUniform] with n hn a u ha hu
  exact hn a ha u hu

/-- The radius-dependent center bound of Lemma 17.1, with a unit
coefficient on the squared microscopic radius. -/
theorem exists_eventually_crossoverRankOneCenterTestIntensity_circle_le
    {T : ℝ} (hT : 0<T) :
    ∃ A B : ℝ, 0<A ∧ 0<B ∧ ∀ (l k : ℕ→ℕ), Tendsto k atTop atTop →
      (∀ᶠ n in atTop, 3≤l n+1 ∧ ((l n+1:ℕ):ℝ)≤T*(k n+1:ℝ)) →
      ∀ s≥(0:ℝ), ∀ᶠ n in atTop, ∀ u : ℂ, ‖u‖^2=s →
        let d := crossoverRankOneRingLayout (l n) (k n)
        let q := schurFlagRingPivots d (by omega : 1≤1+k n)
        let N := (k n+1)*(l n+1)
        let z := crossoverMicroscopicTestPoint ((l n+1:ℕ):ℝ) (k n+1:ℝ) 0 u
        let I := crossoverRankOnePinTestIntensity d q 0 z
        I≤ENNReal.ofReal ((N:ℝ)*(A*Real.exp (s+B*Real.sqrt s))) := by
  obtain ⟨A,B,hA,hB,H⟩ := exists_eventually_crossoverRankOneMicroscopicIntensity_le
    (δ:=1/2) (by norm_num) (by norm_num) hT
  refine ⟨A/Real.pi,B,div_pos hA Real.pi_pos,hB,?_⟩
  intro l k hk hL s hs
  filter_upwards [H l k (fun _ ↦ 0) 0 hk tendsto_const_nhds (by norm_num)
    hL (Real.sqrt s) (Real.sqrt_nonneg s)] with n hn
  intro u hu
  have huR : ‖u‖=Real.sqrt s := by rw [← hu,Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨hTop,hI⟩ := hn u huR.le
  dsimp only at hI hTop ⊢
  rw [← ENNReal.ofReal_toReal hTop]
  apply ENNReal.ofReal_le_ofReal
  let N := (k n+1)*(l n+1)
  have hN : 0<(N:ℝ) := by positivity
  have hEnergy : (N:ℝ)*‖crossoverMicroscopicTestPoint ((l n+1:ℕ):ℝ)
      (k n+1:ℝ) 0 u‖^2=s := by
    unfold crossoverMicroscopicTestPoint
    have hCast : ((l n+1:ℕ):ℝ)*(k n+1:ℝ)=(N:ℝ) := by
      unfold N
      push_cast
      ring
    rw [zero_add,hCast,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),mul_pow,inv_pow,
      Real.sq_sqrt hN.le,← mul_assoc,mul_inv_cancel₀ hN.ne',one_mul,hu]
  simp only [norm_zero,zero_pow (by decide : (2:ℕ)≠0),sub_zero] at hI
  change _ / ((N:ℝ)/Real.pi)≤_ at hI
  rw [hEnergy] at hI
  refine ((div_le_iff₀ (div_pos hN Real.pi_pos)).mp hI).trans_eq ?_
  rw [Real.exp_add]
  ring

end NHBandPoisson
