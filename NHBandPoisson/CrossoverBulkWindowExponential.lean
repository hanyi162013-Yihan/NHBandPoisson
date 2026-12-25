module

public import NHBandPoisson.CrossoverWindowExponentialBound
public import NHBandPoisson.CrossoverRankOneMicroscopicIntensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Uniform exponential moments on bounded microscopic windows at interior bulk centers. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Metric Set
open scoped Topology ENNReal NNReal

namespace NHBandPoisson

def crossoverBulkMicroscopicDisk (l k : ℕ) (a : ℂ) (r : ℝ) : Set ℂ :=
  closedBall a (r*(Real.sqrt (((l+1:ℕ):ℝ)*(k+1:ℝ)))⁻¹)

set_option maxHeartbeats 5200000 in
theorem exists_eventually_crossoverRankOneBulkTiltedPinTestIntensity_le
    {T r R : ℝ} (hT : 0<T) (hr : 0≤r) (hR : 0≤R)
    (l k : ℕ→ℕ) (a : ℕ→ℂ) (a₀ : ℂ) (hK : Tendsto k atTop atTop)
    (ha : Tendsto a atTop (𝓝 a₀)) (ha₀ : ‖a₀‖<1)
    (hL : ∀ᶠ n in atTop,3≤l n+1 ∧ ((l n+1:ℕ):ℝ)≤T*(k n+1:ℝ)) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ n in atTop,
      let L := ((l n+1:ℕ):ℝ)
      let W := (k n+1:ℝ)
      let N := L*W
      let d := crossoverRankOneRingLayout (l n) (k n)
      let q := schurFlagRingPivots d (by omega : 1≤1+k n)
      ∀ u v : ℂ,‖u‖≤r → ‖v‖≤R →
        let b := crossoverMicroscopicTestPoint L W (a n) u
        let z := crossoverMicroscopicTestPoint L W b v
        ENNReal.ofReal (‖Complex.exp ((-(Real.sqrt N:ℂ)*star b)*v)‖^2) *
          crossoverRankOnePinTestIntensity d q b z ≤ ENNReal.ofReal (N*C) := by
  let δ := (1-‖a₀‖^2)/2
  have hδ : 0<δ := by
    unfold δ
    exact half_pos (sub_pos.mpr (by nlinarith only [norm_nonneg a₀,ha₀]))
  have hδ₁ : δ≤1 := by unfold δ; nlinarith only [sq_nonneg ‖a₀‖]
  have hδ' : δ<1-‖a₀‖^2 := by unfold δ at *; linarith
  obtain ⟨A,B,hA,hB,H⟩ := exists_eventually_crossoverRankOneMicroscopicIntensity_le hδ hδ₁ hT
  let C := A*Real.exp (B*R+R^2)/Real.pi
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  let L (n : ℕ) := ((l n+1:ℕ):ℝ)
  let W (n : ℕ) := (k n+1:ℝ)
  let P₀ (n : ℕ) (u : ℂ) :=
    let N := L n*W n
    let d := crossoverRankOneRingLayout (l n) (k n)
    let q := schurFlagRingPivots d (by omega : 1≤1+k n)
    ∀ v : ℂ,‖v‖≤R →
      let b := crossoverMicroscopicTestPoint (L n) (W n) (a n) u
      let z := crossoverMicroscopicTestPoint (L n) (W n) b v
      ENNReal.ofReal (‖Complex.exp ((-(Real.sqrt N:ℂ)*star b)*v)‖^2) *
        crossoverRankOnePinTestIntensity d q b z≤ENNReal.ofReal (N*C)
  change ∀ᶠ n in atTop,∀ u v : ℂ, ‖u‖≤r → ‖v‖≤R → _
  suffices h : ∀ᶠ n in atTop,∀ u∈{u : ℂ | ‖u‖≤r},P₀ n u by
    filter_upwards [h] with n hn u v hu hv
    exact hn u hu v hv
  refine eventually_atTop_forall_of_sequences (show {u : ℂ | ‖u‖≤r}.Nonempty from ⟨0,by simpa⟩)
    P₀ ?_
  intro u hu
  let b n := crossoverMicroscopicTestPoint (L n) (W n) (a n) (u n)
  have hW : Tendsto W atTop atTop := tendsto_atTop_add_const_right atTop 1
    (tendsto_natCast_atTop_atTop.comp hK)
  have hb : Tendsto b atTop (𝓝 a₀) := tendsto_crossoverMicroscopicTestPoint
    L W (fun n ↦ by unfold L; exact_mod_cast Nat.succ_le_succ (Nat.zero_le (l n))) hW a u a₀ ha hr hu
  filter_upwards [H l k b a₀ hK hb hδ' hL R hR] with n hn v hv
  let N := L n*W n
  let z := crossoverMicroscopicTestPoint (L n) (W n) (b n) v
  let d := crossoverRankOneRingLayout (l n) (k n)
  let q := schurFlagRingPivots d (by omega : 1≤1+k n)
  let I := crossoverRankOnePinTestIntensity d q (b n) z
  let t := Complex.exp ((-(Real.sqrt N:ℂ)*star (b n))*v)
  have hN : 0<N := by unfold N L W; positivity
  have hN' : (((k n+1)*(l n+1):ℕ):ℝ)=N := by unfold N L W; push_cast; ring
  have hz : z=b n+(((Real.sqrt N)⁻¹:ℝ):ℂ)*v := rfl
  obtain ⟨hI,hBound⟩ := hn v hv
  change I≠⊤ at hI
  rw [hN'] at hBound
  have hBnd : I.toReal≤Real.exp (N*(‖z‖^2-‖b n‖^2))*(A*Real.exp (B*R))*(N/Real.pi) :=
    (div_le_iff₀ (div_pos hN Real.pi_pos)).mp hBound
  have hTilt : Real.exp (N*(‖z‖^2-‖b n‖^2))*‖t‖^2=Real.exp (‖v‖^2) := by
    rw [hz]
    exact crossover_mixedSourceGaussian_mul_tilt (b n) v hN
  change ENNReal.ofReal (‖t‖^2)*I≤ENNReal.ofReal (N*C)
  rw [← ENNReal.ofReal_toReal hI,← ENNReal.ofReal_mul (sq_nonneg ‖t‖)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ‖t‖^2*(Real.exp (N*(‖z‖^2-‖b n‖^2))*(A*Real.exp (B*R))*(N/Real.pi)) :=
      mul_le_mul_of_nonneg_left hBnd (sq_nonneg _)
    _ = Real.exp (‖v‖^2)*(A*Real.exp (B*R))*(N/Real.pi) := by rw [← hTilt]; ring
    _ ≤ Real.exp (R^2)*(A*Real.exp (B*R))*(N/Real.pi) := by
      gcongr
    _ = N*C := by unfold C; rw [Real.exp_add]; ring

set_option maxHeartbeats 5500000 in
theorem exists_eventually_crossoverBulkWindow_expCount_le
    {T r s : ℝ} (hT : 0<T) (hr : 0<r) (hs : 0≤s)
    (l k : ℕ→ℕ) (a : ℕ→ℂ) (a₀ : ℂ) (hK : Tendsto k atTop atTop)
    (ha : Tendsto a atTop (𝓝 a₀)) (ha₀ : ‖a₀‖<1)
    (hL : ∀ᶠ n in atTop,3≤l n+1 ∧ ((l n+1:ℕ):ℝ)≤T*(k n+1:ℝ)) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ n in atTop,∀ D : Set ℂ, MeasurableSet D →
      D⊆crossoverBulkMicroscopicDisk (l n) (k n) (a n) r →
      (∫⁻ A : BandMatrix (1+k n) (l n+1),
        ENNReal.ofReal (Real.exp (s*(eigenvalueCountIn A D:ℝ))) ∂matrixLaw (1+k n) (l n+1))≤
        1+ENNReal.ofReal C := by
  let R := 2*r*Real.exp (s/2)
  have hR : 0<R := by unfold R; positivity
  obtain ⟨C,hC,H⟩ := exists_eventually_crossoverRankOneBulkTiltedPinTestIntensity_le
    hT hr.le hR.le l k a a₀ hK ha ha₀ hL
  refine ⟨Real.exp s*C*Real.pi*r^2,by positivity,?_⟩
  filter_upwards [H] with n hn D hD hSub
  let L := ((l n+1:ℕ):ℝ)
  let W := (k n+1:ℝ)
  let N := L*W
  let w := (l n+1)*(1+k n)
  let m := w-1
  let ε := (Real.sqrt N)⁻¹
  let εc : ℂ := ε
  have hw : 0<w := by unfold w; positivity
  have hN : 0<N := by unfold N L W; positivity
  have hε : 0<ε := inv_pos.mpr (Real.sqrt_pos.mpr hN)
  have hεc : εc≠0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hm : m+1=w := Nat.sub_add_cancel (Nat.succ_le_of_lt hw)
  have hW : w=m+1 := hm.symm
  have hM : 1+m=m+1 := Nat.add_comm _ _
  let disk := crossoverBulkMicroscopicDisk (l n) (k n) (a n) r
  have hShift (x : ℂ) (hx : x∈D) : ‖x-a n‖≤r*ε := by
    have h := hSub hx
    change x∈closedBall (a n) (r*ε) at h
    simpa only [mem_closedBall,dist_eq_norm] using h
  have hSep (x : ℂ) (hx : x∈D) (z : ℂ) (hz : z∈D) : ‖εc⁻¹*(z-x)‖≤2*r := by
    have h : ‖z-x‖≤r*ε+r*ε := by
      rw [show z-x=(z-a n)-(x-a n) by ring]
      exact (norm_sub_le _ _).trans (add_le_add (hShift z hz) (hShift x hx))
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hε.le]
    calc
      _ ≤ ε⁻¹*(r*ε+r*ε) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hε.le)
      _ = _ := by field_simp [hε.ne']; ring
  let d := crossoverRankOneRingLayout (l n) (k n)
  let q := schurFlagRingPivots d (by omega : 1≤1+k n)
  let c (x : ℂ) := -(Real.sqrt N:ℂ)*star x
  have hCircle (x : ℂ) (hx : x∈D) (v : ℂ) (hv : v∈sphere (0:ℂ) R) :
      ENNReal.ofReal (‖Complex.exp (c x*v)‖^2)*crossoverRankOnePinTestIntensity d q x (x+εc*v)≤
        ENNReal.ofReal (N*C) := by
    let u := εc⁻¹*(x-a n)
    have hu : ‖u‖≤r := by
      unfold u εc
      rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hε.le]
      exact (mul_le_mul_of_nonneg_left (hShift x hx) (inv_nonneg.mpr hε.le)).trans_eq
        (by rw [mul_comm r ε,← mul_assoc,inv_mul_cancel₀ hε.ne',one_mul])
    have hv₀ : ‖v‖≤R := (by simpa only [mem_sphere,dist_zero_right] using hv : ‖v‖=R).le
    have h := hn u v hu hv₀
    have hEq : crossoverMicroscopicTestPoint L W (a n) u=x := by
      change a n+εc*(εc⁻¹*(x-a n))=x
      rw [← mul_assoc,mul_inv_cancel₀ hεc,one_mul]
      ring
    change ENNReal.ofReal (‖Complex.exp (c (crossoverMicroscopicTestPoint L W (a n) u)*v)‖^2) *
      crossoverRankOnePinTestIntensity d q (crossoverMicroscopicTestPoint L W (a n) u)
        (crossoverMicroscopicTestPoint L W (crossoverMicroscopicTestPoint L W (a n) u) v)≤_ at h
    rw [hEq] at h
    exact h
  have hBd := lintegral_crossoverRankOneWindow_expCount_le_tilted hW hM hD hεc
    (show 0<2*r by positivity) hs hSep (ENNReal.ofReal (N*C)) c hCircle
  have hArea : volume disk=ENNReal.ofReal (Real.pi*r^2/N) := by
    change volume (closedBall (a n) (r*ε))=_
    rw [Complex.volume_closedBall,← ENNReal.ofReal_coe_nnreal,NNReal.coe_real_pi,
      ← ENNReal.ofReal_pow (mul_nonneg hr.le hε.le),← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    unfold ε
    rw [mul_pow,inv_pow,Real.sq_sqrt hN.le,div_eq_mul_inv]
    ring
  refine hBd.trans ?_
  calc
    _ ≤ 1+ENNReal.ofReal (Real.exp s)*(ENNReal.ofReal (N*C)*volume disk) :=
      add_le_add le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl (measure_mono hSub)))
    _ = _ := by
      rw [hArea,← ENNReal.ofReal_mul (mul_nonneg hN.le hC.le),← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      congr 2
      field_simp [hN.ne']

theorem crossoverBulkWindow_expCount_le
    {T r s : ℝ} (hT : 0<T) (hr : 0<r) (hs : 0≤s)
    (l k : ℕ→ℕ) (a : ℕ→ℂ) (a₀ : ℂ) (hk : Tendsto k atTop atTop)
    (ha : Tendsto a atTop (𝓝 a₀)) (ha₀ : ‖a₀‖<1)
    (hL : ∀ᶠ n in atTop, 3≤l n+1 ∧ ((l n+1:ℕ):ℝ)≤T*(k n+1:ℝ)) :
    ∃ M : ℝ≥0∞, M≠⊤ ∧ ∀ n : ℕ, ∀ D : Set ℂ, MeasurableSet D →
      D⊆crossoverBulkMicroscopicDisk (l n) (k n) (a n) r →
      (∫⁻ A : Matrix (Site (1+k n) (l n+1)) (Site (1+k n) (l n+1)) ℂ,
        ENNReal.ofReal (Real.exp (s*(eigenvalueCountIn A D:ℝ))) ∂matrixLaw (1+k n) (l n+1))≤M := by
  classical
  obtain ⟨C,_,H⟩ := exists_eventually_crossoverBulkWindow_expCount_le hT hr hs l k a a₀ hk ha ha₀ hL
  obtain ⟨n₀,hN⟩ := eventually_atTop.1 H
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
