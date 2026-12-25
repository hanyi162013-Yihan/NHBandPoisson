module

public import NHBandPoisson.RevisedRingTilted

/-! The increment window needed by the two spectral insertions has
radius proportional to the scale of the count window. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace NHBandPoisson.RevisedRing

def cubeConstant (δ L P : ℝ) := 1000*(2*(L+1)+Real.sqrt (28*(2*P+6)*4))/δ

theorem increment_radius {δ L P A : ℝ} {W n : ℕ} (hδ : 0 < δ)
    (hL : 0 ≤ L) (hP : 0 ≤ P) (hW : 1 ≤ W) (hA : A ≤ W)
    (hl : 1 ≤ Real.log (2*(W:ℝ))) (hn : 0<n)
    (hsize : (n:ℝ) ≤ A*((W:ℝ)*Real.log (2*(W:ℝ)))) :
    gibbsIncrementRadius δ W (L+1) ((2*P+6)*Real.log ((W*n:ℕ):ℝ)) ≤
      cubeConstant δ L P * columnEta W := by
  have hp : 0 < W := hW
  have hw : 0 < (W:ℝ) := by positivity
  have hlog : 0 ≤ Real.log (2*(W:ℝ)) := zero_le_one.trans hl
  have hlog' : Real.log (2*(W:ℝ)) ≤ 2*W := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0<2*(W:ℝ))]
  have hb : Real.log ((W*n:ℕ):ℝ) ≤ 4*Real.log (2*(W:ℝ)) := by
    have h : ((W*n:ℕ):ℝ) ≤ (2*(W:ℝ))^4 := by
      rw [Nat.cast_mul]
      calc
        _ ≤ (W:ℝ)*((W:ℝ)*((W:ℝ)*(2*W))) := by
          apply mul_le_mul_of_nonneg_left (hsize.trans _) hw.le
          exact mul_le_mul hA (mul_le_mul_of_nonneg_left hlog' hw.le)
            (mul_nonneg hw.le hlog) hw.le
        _ ≤ _ := by linarith only [pow_nonneg hw.le 4]
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by positivity) h
  have he : 2*(L+1)/W ≤ 2*(L+1)*columnEta W := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (columnInv_le_eta hW hl) (by positivity)
  have hr : Real.sqrt (28*((2*P+6)*Real.log ((W*n:ℕ):ℝ))/W) ≤
      Real.sqrt (28*(2*P+6)*4) * columnEta W := by
    rw [columnEta, ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hw.le
    linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ 28*(2*P+6) by positivity)]
  unfold gibbsIncrementRadius cubeConstant
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hδ.le
  linarith only [he,hr]

def CubeExit (W k : ℕ) (z : ℂ) (T : ℝ) (m : ℕ) : Prop :=
    (∫⁻ y in (incrementCube (k+1) (T*columnEta W))ᶜ,
      ENNReal.ofReal (Real.exp ‖y.val‖)*ringProfileWeight m k z y ∂pinnedIncrementMeasure k) ≤
      ENNReal.ofReal (8*Real.exp 1*(W:ℝ)⁻¹^5) *
        ∫⁻ y, ringProfileWeight m k z y ∂pinnedIncrementMeasure k

theorem exists_cube_exit {δ A : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ T ≥ 0, ∀ᶠ W : ℕ in atTop, ∀ m k : ℕ, W=m+2 → 4≤k+1 →
      ((k+1:ℕ):ℝ) ≤ A*((W:ℝ)*Real.log (2*(W:ℝ))) →
      ∀ z∈bulk δ, CubeExit W k z T m := by
  obtain ⟨r,L,P,W₀,hr,hL,hP,hPref⟩ := polynomialRingPrefactorComparison_allLengths δ hδ hδ'
  let T := cubeConstant δ L P
  have hT : 0 ≤ T := by unfold T cubeConstant; positivity
  refine ⟨T,hT,?_⟩
  have hlim : Tendsto (fun W ↦ T*columnEta W) atTop (𝓝 0) := by
    have hη : Tendsto columnEta atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
        (eventually_columnLog.mono fun _ h ↦ columnEta_le_rate h) tendsto_columnDensityRate
    simpa only [mul_zero] using hη.const_mul T
  have hw : Tendsto (fun W : ℕ ↦ (W:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_columnLog, eventually_ge_atTop 4, eventually_ge_atTop W₀,
    hw.eventually_ge_atTop A, hw.eventually_gt_atTop (2*(L+1)),
    hlim.eventually (gt_mem_nhds (lt_min hr zero_lt_one))]
    with W hl hW hw₀ hA hGap hR m k hmk hk hsize z hz
  subst W
  have hρ := increment_radius hδ hL hP (by omega : 1≤m+2) hA hl (Nat.succ_pos k) hsize
  obtain ⟨H,hH,hLip,hFG,hGF⟩ := hPref m k hw₀ hk z hz
  have hη : 0 ≤ T*columnEta (m+2) := mul_nonneg hT (Real.sqrt_nonneg _)
  apply tilted_cube_tail hW hk hδ hδ'.le (sq_nonneg ‖z‖) hz hη
    (hR.le.trans (min_le_right _ _)) hL hP (by linarith only [hGap])
    (le_min hρ (hρ.trans (hR.le.trans (min_le_right _ _)))) hH (measurable_ringProfileWeight m k z) hLip
  · intro y
    unfold ringProfileWeight gibbsWeight
    rw [Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
    refine (mul_le_mul' le_rfl (hFG y)).trans_eq ?_
    ac_rfl
  · intro y hy
    have hy₀ : y∈incrementCube (k+1) r := fun b ↦ (hy b).trans (hR.le.trans (min_le_left _ _))
    unfold ringProfileWeight gibbsWeight
    rw [Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
    refine (mul_le_mul' le_rfl (hGF y hy₀)).trans_eq ?_
    ac_rfl

end NHBandPoisson.RevisedRing
