module

public import NHBandPoisson.GrowingDensityPinnedTransverseScoreWidthRate
public import NHBandPoisson.GrowingDensityReferenceLocalWindow
public import NHBandPoisson.GrowingDensityPinnedPrefactorDerivative

/-! The reference good event supplies the two padded orientation
windows at every bond in the clipped moment calculation. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

theorem openPathCoordinateShift_eq_growingDensityLogShift {n : ℕ} (y : Fin n → ℝ)
    (e : Fin n) (t : ℝ) :
    openPathCoordinateShift y e t=growingDensityLogShift y e t := by
  funext i
  by_cases h : i=e
  · subst i
    simp [growingDensityLogShift]
  · rw [openPathCoordinateShift_off _ _ h]
    simp [growingDensityLogShift,h]

theorem growingDensityPartialDeriv_log_rawBranchSum_eq_score {n W : ℕ} (hW : 2≤W)
    (r : Fin (n+2)) (b : Bool) (q : ℝ) (hq : 0≤q) (y : Fin (n+1) → ℝ) (e : Fin (n+1))
    (hZ : 0<growingDensityPinnedTableBranchSum W r b q y) :
    growingDensityPartialDeriv e (fun z ↦ Real.log (growingDensityPinnedRawBranchSum W r b q z)) y =
      growingDensityPinnedBranchLogScore W r b q y e := by
  have hd := hasDerivAt_growingDensityPinnedRawBranchSum_logScore hW r b q hq y e hZ
  have hd' : HasDerivAt (fun t : ℝ ↦ Real.log
      (growingDensityPinnedRawBranchSum W r b q (openPathCoordinateShift y e t)))
      (growingDensityPinnedBranchLogScore W r b q y e) 0 := by
    simpa only [openPathCoordinateShift_eq_growingDensityLogShift] using hd
  rw [growingDensityPartialDeriv_eq_coordinate_deriv e _ y hd'.differentiableAt,hd'.deriv]

theorem eventually_growingDensityReferenceTransverseScore_widthRate {δ κ K : ℝ}
    (hδ : 0<δ) (hδ₁ : δ≤1) (hκ : 0<κ) (hK : 0≤K) :
    ∃ C≥0, ∀ᶠ W : ℕ in atTop,
      let R := ⌈κ*(W:ℝ)*Real.log (2*(W:ℝ))⌉₊
      let p := growingDensityMomentPadding δ W
      ∀ m : ℕ, m+1=2*R → ∀ r : Fin (m+2), r.val=R →
      ∀ q∈Icc 0 (1-δ), ∀ y∈growingDensityPinnedGoodEvent (n:=m+1) δ (growingDensityDiskGoodRadius K W),
      ∀ e : Fin (m+1), (growingDensityPathOffset r.val e).natAbs≤2*p+2 →
      |growingDensityPinnedBranchLogScore W r true q y e|≤C*growingDensityDiskMomentRate W := by
  let D := Real.log 20
  let N := K+D
  let M := 4*κ+3
  let C₀ := 12/δ+4
  have hD : 0<D := Real.log_pos (by norm_num)
  have hN : 0≤N := add_nonneg hK hD.le
  obtain ⟨a,ha,C,hC,hScore⟩ := exists_growingDensityPinnedTransverseBranchLogScore_widthRate
    (Q:=1-δ) (sub_nonneg.mpr hδ₁) (by linarith) M D N C₀ (by unfold M; positivity)
    hD.le hN (by unfold C₀; positivity)
  refine ⟨C,hC,?_⟩
  let A := 12/δ+a+7
  have hA : 0≤A := by unfold A; positivity
  have hCast : Tendsto (fun W : ℕ ↦ (W:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := (Real.tendsto_log_atTop.comp ((tendsto_const_mul_atTop_of_pos (show (0:ℝ)<2 by norm_num)).mpr
    hCast)).eventually_ge_atTop 1
  have hRadius := ((tendsto_rpow_neg_atTop (show (0:ℝ)<1/20 by norm_num)).comp hCast).const_mul K
  have hRadius' : ∀ᶠ W : ℕ in atTop, K*(W:ℝ)^(-(1:ℝ)/20)≤D := by
    simpa only [mul_zero,Function.comp_apply,neg_div] using hRadius.eventually_le_const
      (show K*0<D by simpa)
  filter_upwards [hScore,eventually_growingDensityReferencePath_tableGeometry hκ,
    eventually_growingDensityReferenceMomentPadding_withDepth hδ hκ ha.le 2,
    eventually_growingDensityReferenceGoodEvent_logWindow (A:=A) hδ hκ hK hA,
    eventually_growingDensityDiskGoodRadius_le_transferRate hK,
    eventually_growingDensityDiskGoodRadius_le_transferRate hN,
    hLog,hRadius'] with W hScore hGeometry hFits hGoodBox hRateK hRateN hLog hRadius
  intro R p m hm r hr q hq y hy e he
  let k := growingDensitySignWindowPadding a W
  let φ := Real.log (2*(W:ℝ))
  have hφ : 1≤φ := hLog
  have hFits' : 2*p+3+k+2≤R := hFits
  have hGeom : ((2*R+1:ℕ):ℝ)≤M*(W:ℝ)*Real.log (W:ℝ) ∧ 2*growingDensityPinnedBufferLength W≤R :=
    hGeometry
  have hPath : ((m+2:ℕ):ℝ)≤M*(W:ℝ)*Real.log (W:ℝ) := by
    rw [show m+2=2*R+1 by omega]
    exact hGeom.1
  have hLeft : 2*growingDensityPinnedBufferLength W≤r.val := hr ▸ hGeom.2
  have hRight : r.val+2*growingDensityPinnedBufferLength W≤m+1 := by
    have := hGeom.2
    omega
  have hTree : e.val≤r.val+2*p+2 ∧ r.val≤e.val+2*p+2 := by
    unfold growingDensityPathOffset at he
    omega
  have het : 0<e.val ∧ e.val<m := by omega
  let i : Fin m := ⟨e.val-1,by omega⟩
  let j : Fin m := ⟨e.val,het.2⟩
  have hei : i.succ=e := Fin.ext (by change e.val-1+1=e.val; omega)
  have hej : j.castSucc=e := Fin.ext rfl
  have hij : i.succ=j.castSucc := hei.trans hej.symm
  have hPadding (b : Fin m) (hb : b=i ∨ b=j) : k≤b.val ∧ b.val+k<m := by
    rcases hb with h|h
    · subst b
      change k≤e.val-1 ∧ (e.val-1)+k<m
      omega
    · subst b
      change k≤e.val ∧ e.val+k<m
      omega
  have hNearE : |(e.val:ℝ)-(r.val:ℝ)|≤2*(p:ℝ)+2 := by
    have h₁ : (e.val:ℝ)≤(r.val:ℝ)+2*(p:ℝ)+2 := by exact_mod_cast hTree.1
    have h₂ : (r.val:ℝ)≤(e.val:ℝ)+2*(p:ℝ)+2 := by exact_mod_cast hTree.2
    exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩
  have hPN : (p:ℝ)≤(6/δ)*φ+1 := by
    rw [show (6/δ)*φ=6*φ/δ by ring]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hKN : (k:ℝ)≤a*φ+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hCoefficient : 12/δ=2*(6/δ) := by ring
  have hNear : |(i.succ.val:ℝ)-(r.val:ℝ)|≤C₀*φ := by
    rw [hei]
    apply hNearE.trans
    unfold C₀
    rw [hCoefficient]
    nlinarith only [hPN,hφ]
  have hGlobal (f : Fin (m+1)) : |y f|≤D := by
    have hδτ : 0≤14/(14+δ/1000) := by positivity
    have hδτ' : 14/(14+δ/1000)≤1 := (div_le_one (by positivity)).mpr (by linarith)
    have h := hy f
    refine h.trans (max_le ?_ ?_)
    · exact hRateK.trans hRadius
    · exact mul_le_of_le_one_right hD.le (pow_le_one₀ hδτ hδτ')
  let r' : Fin (2*R+1) := ⟨R,by omega⟩
  let y' (f : Fin (2*R)) := y (f.cast hm.symm)
  have hy' : y'∈growingDensityPinnedGoodEvent δ (growingDensityDiskGoodRadius K W) := by
    intro f
    have hDepth : pathBondDepth (f.cast hm.symm)=pathBondDepth f := by
      simp only [pathBondDepth,Fin.val_cast]
      rw [hm]
    simpa only [y',hDepth] using hy (f.cast hm.symm)
  have hAbsWindow (f : Fin (m+1)) (hf : |(f.val:ℝ)-(e.val:ℝ)|≤(k:ℝ)+2) :
      |y f|≤N*(W:ℝ)^(-(1:ℝ)/20) := by
    have hAbs : |(f.val:ℝ)-(r.val:ℝ)|≤A*φ := by
      refine (abs_sub_le _ (e.val:ℝ) _).trans ((add_le_add hf hNearE).trans ?_)
      unfold A
      rw [hCoefficient]
      nlinarith only [hKN,hPN,hφ]
    let d := ⌈A*φ⌉₊
    have hh := abs_le.mp (hAbs.trans (show A*φ≤(d:ℝ) from Nat.le_ceil _))
    have h₁ : f.val≤r.val+d := by
      exact_mod_cast (show (f.val:ℝ)≤(r.val:ℝ)+(d:ℝ) by linarith only [hh.2])
    have h₂ : r.val≤f.val+d := by
      exact_mod_cast (show (r.val:ℝ)≤(f.val:ℝ)+(d:ℝ) by linarith only [hh.1])
    have hDist : (growingDensityPathOffset r'.val (f.cast hm)).natAbs≤d+1 := by
      unfold growingDensityPathOffset
      simp only [Fin.val_cast,r']
      omega
    have h := (hGoodBox y' hy' (f.cast hm) hDist).trans hRateN
    simpa only [y',Fin.cast_cast,Fin.cast_eq_self] using h
  have hLocal (u : Fin m) (hu : |(u.val:ℝ)-(i.val:ℝ)|≤(k:ℝ)+1) :
      |y u.castSucc|≤N*(W:ℝ)^(-(1:ℝ)/20) ∧ |y u.succ|≤N*(W:ℝ)^(-(1:ℝ)/20) := by
    have hiVal : (e.val:ℝ)=(i.val:ℝ)+1 := by change (e.val:ℝ)=((e.val-1:ℕ):ℝ)+1; rw [Nat.cast_sub (by omega),Nat.cast_one]; ring
    refine ⟨hAbsWindow _ ?_,hAbsWindow _ ?_⟩
    · rw [Fin.val_castSucc,hiVal]
      exact abs_le.mpr ⟨by linarith only [(abs_le.mp hu).1],by linarith only [(abs_le.mp hu).2]⟩
    · rw [Fin.val_succ,Nat.cast_add,Nat.cast_one,hiVal]
      exact abs_le.mpr ⟨by linarith only [(abs_le.mp hu).1],by linarith only [(abs_le.mp hu).2]⟩
  have h := hScore q hq m hPath r i j hij hNear hLeft hRight hPadding y hGlobal hLocal
  rw [hei] at h
  simpa only [growingDensityDiskMomentRate,neg_div] using h

end NHBandPoisson
