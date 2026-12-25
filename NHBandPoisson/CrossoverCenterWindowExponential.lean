module

public import NHBandPoisson.CrossoverRankOneCenterIntensityBound
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The two-source estimate at the spectral center gives the
exponential count estimate for microscopic windows. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

def crossoverCenterMicroscopicDisk (l k : ℕ) (r : ℝ) : Set ℂ :=
  closedBall 0 (r*(Real.sqrt (((l+1:ℕ):ℝ)*(k+1:ℝ)))⁻¹)

set_option maxHeartbeats 2600000 in
theorem exists_eventually_crossoverCenterWindow_expCount_le
    {T r s : ℝ} (hT : 0<T) (hr : 0<r) (hs : 0≤s) :
    ∃ C : ℝ, 0<C ∧ ∀ (l k : ℕ→ℕ), Tendsto k atTop atTop →
      (∀ᶠ n in atTop, 3≤l n+1 ∧ ((l n+1:ℕ):ℝ)≤T*(k n+1:ℝ)) →
      ∀ᶠ n in atTop, ∀ D : Set ℂ, MeasurableSet D →
        D⊆crossoverCenterMicroscopicDisk (l n) (k n) r →
        (∫⁻ A : Matrix (Site (1+k n) (l n+1)) (Site (1+k n) (l n+1)) ℂ,
          ENNReal.ofReal (Real.exp (s*(eigenvalueCountIn A D:ℝ))) ∂matrixLaw (1+k n) (l n+1))≤
          1+ENNReal.ofReal C := by
  let R := 2*r*Real.exp (s/2)
  have hR : 0<R := by unfold R; positivity
  obtain ⟨C,hC,H⟩ := exists_eventually_crossoverRankOneCenterPinTestIntensity_le hT r R hr.le hR.le
  refine ⟨Real.exp s*C*Real.pi*r^2,by positivity,?_⟩
  intro l k hk hL
  filter_upwards [H l k hk hL] with n hn D hD hSub
  let L := ((l n+1:ℕ):ℝ)
  let W := (k n+1:ℝ)
  let w := (l n+1)*(1+k n)
  let m := w-1
  let ε := (Real.sqrt (L*W))⁻¹
  let εc : ℂ := ε
  have hw : 0<w := by unfold w; positivity
  have hN : 0<L*W := by unfold L W; positivity
  have hε : 0<ε := inv_pos.mpr (Real.sqrt_pos.mpr hN)
  have hεc : εc≠0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hm : m+1=w := Nat.sub_add_cancel (Nat.succ_le_of_lt hw)
  have hW : w=m+1 := hm.symm
  have hM : 1+m=m+1 := Nat.add_comm _ _
  let disk := crossoverCenterMicroscopicDisk (l n) (k n) r
  have ha (a : ℂ) (ha : a∈D) : ‖a‖≤r*ε := by
    have h := hSub ha
    change a∈closedBall (0:ℂ) (r*ε) at h
    simpa only [mem_closedBall,dist_zero_right] using h
  have hSep (a : ℂ) (hA : a∈D) (z : ℂ) (hZ : z∈D) : ‖εc⁻¹*(z-a)‖≤2*r := by
    have h := (norm_sub_le z a).trans (add_le_add (ha z hZ) (ha a hA))
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hε.le]
    calc
      _ ≤ ε⁻¹*(r*ε+r*ε) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hε.le)
      _ = _ := by field_simp [hε.ne']; ring
  let d := crossoverRankOneRingLayout (l n) (k n)
  let q := schurFlagRingPivots d (by omega : 1≤1+k n)
  have hCircle (a : ℂ) (hA : a∈D) (u : ℂ) (hu : u∈sphere (0:ℂ) R) :
      crossoverRankOnePinTestIntensity d q a (a+εc*u)≤ENNReal.ofReal (L*W*C) := by
    let a₀ := εc⁻¹*a
    have hA₀ : ‖a₀‖≤r := by
      unfold a₀ εc
      rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hε.le]
      exact (mul_le_mul_of_nonneg_left (ha a hA) (inv_nonneg.mpr hε.le)).trans_eq
        (by rw [mul_comm r ε,← mul_assoc,inv_mul_cancel₀ hε.ne',one_mul])
    have hu₀ : ‖u‖≤R := (by
      simpa only [mem_sphere,dist_zero_right] using hu : ‖u‖=R).le
    have h := hn a₀ u hA₀ hu₀
    have hEq : crossoverMicroscopicTestPoint L W 0 a₀=a := by
      unfold crossoverMicroscopicTestPoint a₀
      change 0+εc*(εc⁻¹*a)=a
      rw [zero_add,← mul_assoc,mul_inv_cancel₀ hεc,one_mul]
    change crossoverRankOnePinTestIntensity d q (crossoverMicroscopicTestPoint L W 0 a₀)
      (crossoverMicroscopicTestPoint L W (crossoverMicroscopicTestPoint L W 0 a₀) u)≤_ at h
    rw [hEq] at h
    exact h
  have hBd := lintegral_crossoverRankOneWindow_expCount_le hW hM hD hεc
    (show 0<2*r by positivity) hs hSep (ENNReal.ofReal (L*W*C)) hCircle
  have hArea : volume disk=ENNReal.ofReal (Real.pi*r^2/(L*W)) := by
    change volume (closedBall (0:ℂ) (r*ε))=_
    rw [Complex.volume_closedBall,← ENNReal.ofReal_coe_nnreal,NNReal.coe_real_pi,
      ← ENNReal.ofReal_pow (mul_nonneg hr.le hε.le),← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    unfold ε
    rw [mul_pow,inv_pow,Real.sq_sqrt hN.le,div_eq_mul_inv]
    ring
  refine hBd.trans ?_
  have hNC : 0≤L*W*C := (mul_pos hN hC).le
  calc
    _ ≤ 1+ENNReal.ofReal (Real.exp s)*(ENNReal.ofReal (L*W*C)*volume disk) :=
      add_le_add le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl (measure_mono hSub)))
    _ = _ := by
      rw [hArea,← ENNReal.ofReal_mul hNC,← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      congr 2
      have hL₀ : L≠0 := fun h ↦ hN.ne' (by rw [h,zero_mul])
      have hW₀ : W≠0 := fun h ↦ hN.ne' (by rw [h,mul_zero])
      field_simp [hL₀,hW₀]


/-- The exponential-moment assertion of Proposition 17.2 for all
measurable windows contained in a fixed microscopic disk. -/
theorem proposition17_2_expCount
    {T r s : ℝ} (hT : 0<T) (hr : 0<r) (hs : 0≤s)
    (l k : ℕ→ℕ) (hk : Tendsto k atTop atTop)
    (hL : ∀ᶠ n in atTop, 3≤l n+1 ∧ ((l n+1:ℕ):ℝ)≤T*(k n+1:ℝ)) :
    ∃ M : ℝ≥0∞, M≠⊤ ∧ ∀ n : ℕ, ∀ D : Set ℂ, MeasurableSet D →
      D⊆crossoverCenterMicroscopicDisk (l n) (k n) r →
      (∫⁻ A : Matrix (Site (1+k n) (l n+1)) (Site (1+k n) (l n+1)) ℂ,
        ENNReal.ofReal (Real.exp (s*(eigenvalueCountIn A D:ℝ))) ∂matrixLaw (1+k n) (l n+1))≤M := by
  classical
  obtain ⟨C,_,H⟩ := exists_eventually_crossoverCenterWindow_expCount_le hT hr hs
  obtain ⟨n₀,hN⟩ := eventually_atTop.1 (H l k hk hL)
  let N (n : ℕ) := (1+k n)*(l n+1)
  let K := (Finset.range n₀).sup N
  let M₀ := ENNReal.ofReal (Real.exp (s*(K:ℝ)))
  refine ⟨max (1+ENNReal.ofReal C) M₀,?_ ,?_⟩
  · exact ne_of_lt (max_lt (lt_top_iff_ne_top.mpr (ENNReal.add_ne_top.mpr
      ⟨ENNReal.one_ne_top,ENNReal.ofReal_ne_top⟩)) (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top))
  intro n D hD hSub
  by_cases hn : n₀≤n
  · exact (hN n hn D hD hSub).trans (le_max_left _ _)
  have hK : N n≤K := Finset.le_sup (f:=N) (Finset.mem_range.mpr (lt_of_not_ge hn))
  let B := Matrix (Site (1+k n) (l n+1)) (Site (1+k n) (l n+1)) ℂ
  have hCount (A : B) : eigenvalueCountIn A D≤N n := by
    unfold eigenvalueCountIn
    exact (Finset.card_filter_le _ _).trans_eq (by simp [N,Site,mul_comm])
  have hPt (A : B) : ENNReal.ofReal (Real.exp (s*(eigenvalueCountIn A D:ℝ)))≤M₀ :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ((hCount A).trans hK)) hs))
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_const,measure_univ,mul_one]
  exact le_max_right _ _

end NHBandPoisson
