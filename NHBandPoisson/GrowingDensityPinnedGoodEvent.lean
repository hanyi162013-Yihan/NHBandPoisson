module

public import NHBandPoisson.GrowingDensityPinnedActualTail
public import NHBandPoisson.GrowingDensityMomentScales
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The good log-increment event in Step 2 for the actual deleted-row law. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace NHBandPoisson

def growingDensityPinnedGoodEvent {n : ℕ} (δ R : ℝ) : Set (Fin n → ℝ) :=
  {y | ∀ i, |y i| ≤ max R (Real.log 20*(14/(14+δ/1000))^pathBondDepth i)}

theorem growingDensityPinnedGoodEvent_compl {n : ℕ} (δ s : ℝ) :
    (growingDensityPinnedGoodEvent (n:=n) δ ((1000/δ)*s))ᶜ =
      growingDensityPinnedBadIncrements δ s := by
  ext y
  simp [growingDensityPinnedGoodEvent, growingDensityPinnedBadIncrements, not_le]

theorem measurableSet_growingDensityPinnedGoodEvent (n : ℕ) (δ R : ℝ) :
    MeasurableSet (growingDensityPinnedGoodEvent (n:=n) δ R) := by
  rw [show growingDensityPinnedGoodEvent (n:=n) δ R =
    ⋂ i : Fin n, {y : Fin n → ℝ | |y i| ≤ max R (Real.log 20*(14/(14+δ/1000))^pathBondDepth i)} by
      ext y
      simp [growingDensityPinnedGoodEvent]]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le
    (continuous_abs.measurable.comp (measurable_pi_apply i)) measurable_const

private theorem eventually_growingDensityPinned_sqrtLog_small {D : ℝ} (hD : 0 < D)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ W : ℝ in atTop, D*Real.sqrt (Real.log (2*W)/W) ≤ ε := by
  let S := 2*((2:ℝ)^(1/8:ℝ))*D
  have hLim : Tendsto (fun W : ℝ ↦ S*W^(-(1/40:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/40))
  filter_upwards [eventually_ge_atTop (1:ℝ), hLim.eventually_lt_const hε] with W hw ht
  exact (growingDensityMoment_box_scale hw hD.le).2.1.trans ht.le

set_option maxHeartbeats 900000 in
theorem eventually_growingDensityPinnedMarginal_goodEvent {δ P : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hP : 0 ≤ P) :
    ∃ d : ℕ, ∃ K C : ℝ, 0 < K ∧ 0 < C ∧
      ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} (r : Fin (n+1)), r.val+2*d+3 ≤ n →
      ∀ (q : ℝ), q ∈ Icc 0 (1-δ) →
        let W := (k:ℝ)+2
        let R := K*Real.sqrt (Real.log (2*W)/W)
        let good := growingDensityPinnedGoodEvent (n:=n) δ R
        (n:ℝ) ≤ W^2 →
        R < 1 ∧ R ≤ Real.log 20 ∧
          (growingDensityPinnedMarginalMeasure k r q).real goodᶜ ≤ C*W^(-P) := by
  obtain ⟨d,c,α,W₀,hc,hα,hW₀,hTail⟩ := exists_growingDensityPinnedMarginal_increment_tail_le hδ hδ₁
  let m := P+2
  have hm : 0 < m := by unfold m; linarith
  let D := 20+Real.sqrt (44*m)+6*(8/c)*m
  let K := (1000/δ)*D
  let C := 4*(1+16/c)^2+2
  have hD : 0 < D := by unfold D; positivity
  have hK : 0 < K := by unfold K; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨d,K,C,hK,hC,?_⟩
  have hAt : Tendsto (fun k : ℕ ↦ (k:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have hSizeLim : Tendsto (fun w : ℝ ↦ w^2*(2*Real.exp (-α*w))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 α hα).const_mul 2
    simpa only [mul_zero, Real.rpow_two, mul_left_comm (2:ℝ)] using h
  have hLogLim : Tendsto (fun w : ℝ ↦ Real.log (2*w)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))
  have hLog20 : 0 < Real.log 20 := Real.log_pos (by norm_num)
  filter_upwards [
    hAt.eventually (eventually_ge_atTop (max W₀ (max (1:ℝ) (12/δ)))),
    hAt.eventually (hSizeLim.eventually_lt_const (show 0 < c/6 by positivity)),
    hAt.eventually (hLogLim.eventually (eventually_ge_atTop (1:ℝ))),
    hAt.eventually (eventually_growingDensityPinned_sqrtLog_small (D:=1) zero_lt_one zero_lt_one),
    hAt.eventually (eventually_growingDensityPinned_sqrtLog_small hD (show (0:ℝ)<1/4 by norm_num)),
    hAt.eventually (eventually_growingDensityPinned_sqrtLog_small hK
      (lt_min (by norm_num : (0:ℝ)<1/2) hLog20))] with k hW hSize hLog hX hSmall hR
  intro n r hr q hq W R good hN
  have hOne : 1 ≤ W := ((le_max_left _ _).trans (le_max_right _ _)).trans hW
  have hw : 0 < W := zero_lt_one.trans_le hOne
  have hq₁ : q ≤ 1 := hq.2.trans (by linarith)
  let x := Real.log (2*W)/W
  let L := m*Real.log (2*W)
  let U := (8/c)*L/W
  have hx : 0 ≤ x := by unfold x; positivity
  have hX₁ : Real.sqrt x ≤ 1 := by simpa only [x, one_mul] using hX
  have hx' : x ≤ Real.sqrt x := by
    have hh := mul_le_mul_of_nonneg_right hX₁ (Real.sqrt_nonneg x)
    rw [one_mul, ← pow_two, Real.sq_sqrt hx] at hh
    exact hh
  have hInv : 1/W ≤ Real.sqrt x :=
    ((div_le_div_iff_of_pos_right hw).mpr hLog).trans hx'
  have hL : 0 ≤ L := by unfold L; positivity
  have hU : 0 ≤ U := by unfold U; positivity
  have hU' : U ≤ ((8/c)*m)*Real.sqrt x := by
    unfold U L
    rw [show (8/c)*(m*Real.log (2*W))/W=((8/c)*m)*x by unfold x; ring]
    exact mul_le_mul_of_nonneg_left hx' (by positivity)
  have hSqrt : Real.sqrt (44*L/W) = Real.sqrt (44*m)*Real.sqrt x := by
    rw [show 44*L/W=(44*m)*x by unfold L x; ring, Real.sqrt_mul (by positivity : 0≤44*m)]
  have hs : 20/W+Real.sqrt (44*L/W)+6*q*U ≤ D*Real.sqrt x := by
    have hFirst := mul_le_mul_of_nonneg_left hInv (show (0:ℝ)≤20 by norm_num)
    rw [mul_one_div] at hFirst
    have hLast := (mul_le_mul_of_nonneg_right hq₁ hU).trans (by simpa only [one_mul] using hU')
    rw [hSqrt]
    unfold D
    nlinarith only [hFirst, hLast]
  have hSR : (1000/δ)*(20/W+Real.sqrt (44*L/W)+6*q*U) ≤ R := by
    unfold R K
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hs (show 0≤1000/δ by positivity)
  have hExp : Real.exp (-L) ≤ W^(-m) := by
    have hE : Real.exp (-L)=(2*W)^(-m) := by
      rw [Real.rpow_def_of_pos (by positivity : 0<2*W)]
      congr 1
      unfold L
      ring
    rw [hE]
    exact Real.rpow_le_rpow_of_nonpos hw (by linarith) (neg_nonpos.mpr hm.le)
  have hPow : W^2*W^(-m)=W^(-P) := by
    rw [← Real.rpow_two, ← Real.rpow_add hw]
    congr 1
    unfold m
    ring
  have hPowers : W^(-m) ≤ W^(-P) := Real.rpow_le_rpow_of_exponent_le hOne (by unfold m; linarith)
  let z : ℂ := Real.sqrt q
  have hz : ‖z‖^2=q := by
    unfold z
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hq.1]
  have hzq : ‖z‖^2 ∈ Icc 0 (1-δ) := hz ▸ hq
  have hδW : 12 ≤ δ*W := by
    have hThreshold : 12/δ ≤ W := ((le_max_right _ _).trans (le_max_right _ _)).trans hW
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp hThreshold
  have : IsProbabilityMeasure (growingDensityPinnedMarginalMeasure k r q) := by
    rw [← hz]
    exact isProbabilityMeasure_growingDensityPinnedMarginalMeasure k z r hδ hzq hδW
  let b := growingDensityPinnedBadIncrements (n:=n) δ (20/W+Real.sqrt (44*L/W)+6*q*U)
  have hTail' := hTail r hr z hzq k ((le_max_left _ _).trans hW)
    ((mul_le_mul_of_nonneg_right hN (by positivity)).trans hSize.le) U L hL
    (by simpa only [hz] using hs.trans hSmall)
  rw [hz, show -c*(W*U)/8 = -L by unfold U; field_simp [hw.ne', hc.ne']] at hTail'
  have hSub : goodᶜ ⊆ b := by
    intro y hy
    change ¬ (∀ i, |y i| ≤ max R _) at hy
    obtain ⟨i,hi⟩ := not_forall.mp hy
    exact ⟨i, ((max_le_max_right _ hSR).trans_lt (lt_of_not_ge hi))⟩
  refine ⟨(hR.trans (min_le_left _ _)).trans_lt (by norm_num),hR.trans (min_le_right _ _),?_⟩
  apply (measureReal_mono hSub).trans
  have hENN : growingDensityPinnedMarginalMeasure k r q b ≤
      ENNReal.ofReal (4*(1+16/c)^2*Real.exp (-L)+(n:ℝ)*(2*Real.exp (-L))) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg n),
      ENNReal.ofReal_natCast]
    exact hTail'
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hENN
  rw [ENNReal.toReal_ofReal (by positivity)] at hReal
  refine hReal.trans ?_
  have hDir := mul_le_mul_of_nonneg_left (hExp.trans hPowers) (show 0≤4*(1+16/c)^2 by positivity)
  have hScore : (n:ℝ)*(2*Real.exp (-L)) ≤ 2*W^(-P) := by
    calc
      _ ≤ W^2*(2*W^(-m)) :=
        mul_le_mul hN (mul_le_mul_of_nonneg_left hExp (by norm_num)) (by positivity) (by positivity)
      _ = _ := by rw [mul_left_comm, hPow]
  exact (add_le_add hDir hScore).trans_eq (by unfold C; ring)


theorem abs_le_of_mem_growingDensityPinnedGoodEvent {n : ℕ} {δ K W : ℝ}
    (hδ : 0 < δ) (hK : 0 ≤ K) (hW : 1 ≤ W) (hLog : 1 ≤ Real.log (2*W))
    {y : Fin n → ℝ}
    (hy : y ∈ growingDensityPinnedGoodEvent δ (K*Real.sqrt (Real.log (2*W)/W)))
    (i : Fin n)
    (hi : ((14+δ/1000)/(δ/1000))*Real.log (2*W) ≤ (pathBondDepth i:ℝ)) :
    |y i| ≤ (K+Real.log 20)*Real.sqrt (Real.log (2*W)/W) := by
  let a := (δ/1000)/(14+δ/1000)
  let τ := 14/(14+δ/1000)
  have hW₀ : 0 < W := zero_lt_one.trans_le hW
  have ha : 0 < a := by unfold a; positivity
  have hτ : 0 ≤ τ := by unfold τ; positivity
  have hτ' : τ=1-a := by
    unfold τ a
    field_simp [show 14+δ/1000 ≠ 0 by positivity]
    ring
  have hPow : τ^(pathBondDepth i) ≤ 1/W := by
    have h := mul_le_mul_of_nonneg_left hi ha.le
    have he : a*((14+δ/1000)/(δ/1000)*Real.log (2*W)) = Real.log (2*W) := by
      unfold a
      field_simp [show δ/1000 ≠ 0 by positivity, show 14+δ/1000 ≠ 0 by positivity]
    rw [he] at h
    calc
      _ ≤ (Real.exp (-a))^(pathBondDepth i) :=
        pow_le_pow_left₀ hτ (by rw [hτ']; linarith [Real.add_one_le_exp (-a)]) _
      _ = Real.exp ((pathBondDepth i:ℝ)*(-a)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-(Real.log (2*W))) := Real.exp_le_exp.mpr (by linarith)
      _ = 1/(2*W) := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
      _ ≤ _ := by gcongr; linarith
  have hInv : 1/W ≤ Real.sqrt (Real.log (2*W)/W) := by
    apply Real.le_sqrt_of_sq_le
    have h₁ : 1/W ≤ 1 := (div_le_one hW₀).mpr hW
    have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 1/W by positivity)
    rw [one_mul, ← pow_two] at h₂
    exact h₂.trans (div_le_div_of_nonneg_right hLog hW₀.le)
  have hL : 0 ≤ Real.log 20 := Real.log_nonneg (by norm_num)
  have hS : 0 ≤ Real.sqrt (Real.log (2*W)/W) := Real.sqrt_nonneg _
  refine (hy i).trans (max_le ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (by linarith) hS
  · exact (mul_le_mul_of_nonneg_left (hPow.trans hInv) hL).trans
      (mul_le_mul_of_nonneg_right (by linarith) hS)

end NHBandPoisson
