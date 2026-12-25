module

public import NHBandPoisson.KernelInteriorDirectional
public import NHBandPoisson.KernelTransferProduct
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.Instances.Matrix

/-! A uniform reference commutator estimate for good interior rows. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

private abbrev TransferParams := Fin 6 → ℝ

private noncomputable def transferAtParams (p : TransferParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  kernelInteriorTransfer (p 0) (p 1) (p 2) (p 3) (p 4) (p 5)

private noncomputable def transferDirectionalAtParams (p : TransferParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  kernelInteriorDirectional (p 0) (p 1) (p 2) (p 3) (p 4) (p 5)

private theorem continuousAt_transfer_pair (p : TransferParams) (ha : p 1 ≠ 0) :
    ContinuousAt transferAtParams p ∧ ContinuousAt transferDirectionalAtParams p := by
  have hC (i : Fin 6) : ContinuousAt (fun q : TransferParams ↦ q i) p :=
    (continuous_apply i).continuousAt
  let E (q : TransferParams) := Real.exp (-q 4)
  let F (q : TransferParams) := Real.exp (q 5)
  let D (q : TransferParams) := neighborhoodRatio (q 4) (q 5)
  let DP (q : TransferParams) := F q-E q
  have hE : ContinuousAt E p := Real.continuous_exp.continuousAt.comp (hC 4).neg
  have hF : ContinuousAt F p := Real.continuous_exp.continuousAt.comp (hC 5)
  have hD : ContinuousAt D p := (hE.const_add 1).add hF
  have hD₀ : D p ≠ 0 := (neighborhoodRatio_pos (p 4) (p 5)).ne'
  have hDP : ContinuousAt DP p := hF.sub hE
  let L (q : TransferParams) := E q/D q
  let R (q : TransferParams) := F q/D q
  let LP (q : TransferParams) := ((-E q)*D q-E q*DP q)/(D q)^2
  let RP (q : TransferParams) := (F q*D q-F q*DP q)/(D q)^2
  have hL : ContinuousAt L p := hE.div hD hD₀
  have hR : ContinuousAt R p := hF.div hD hD₀
  have hLP : ContinuousAt LP p := ((hE.neg.mul hD).sub (hE.mul hDP)).div
    (hD.pow _) (pow_ne_zero _ hD₀)
  have hRP : ContinuousAt RP p := ((hF.mul hD).sub (hF.mul hDP)).div
    (hD.pow _) (pow_ne_zero _ hD₀)
  let a (q : TransferParams) := 3*q 0/q 1
  let c (q : TransferParams) := a q*(1/D q)-1
  let cp (q : TransferParams) := a q*(-DP q/(D q)^2)
  have hA : ContinuousAt a p := ((hC 0).const_mul 3).div (hC 1) ha
  have hc : ContinuousAt c p :=
    (hA.mul (continuousAt_const.div hD hD₀)).sub_const 1
  have hcp : ContinuousAt cp p := hA.mul (hDP.neg.div (hD.pow _) (pow_ne_zero _ hD₀))
  let X (q : TransferParams) := Real.exp (-q 4/2)
  let Y (q : TransferParams) := Real.exp (q 5/2)
  let Z (q : TransferParams) := Real.exp ((q 5-q 4)/2)
  have hX : ContinuousAt X p := Real.continuous_exp.continuousAt.comp ((hC 4).neg.div_const 2)
  have hY : ContinuousAt Y p := Real.continuous_exp.continuousAt.comp ((hC 5).div_const 2)
  have hZ : ContinuousAt Z p := Real.continuous_exp.continuousAt.comp (((hC 5).sub (hC 4)).div_const 2)
  have hLC : ContinuousAt (fun q ↦ 1+c q*L q) p := (hc.mul hL).const_add 1
  have hRC : ContinuousAt (fun q ↦ 1+c q*R q) p := (hc.mul hR).const_add 1
  have hBC : ContinuousAt (fun q ↦ 1+c q*(L q+R q)) p := (hc.mul (hL.add hR)).const_add 1
  constructor
  · apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    fin_cases i <;> fin_cases j
    · exact (hC 2).mul (hY.mul hRC)
    · exact hC 3
    · exact (hC 2).mul (hZ.mul hBC)
    · exact (hC 3).mul (hX.mul hLC)
  · apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    fin_cases i <;> fin_cases j
    · exact (hC 2).mul (((hY.mul_const (1/2)).mul hRC).add
        (hY.mul ((hcp.mul hR).add (hc.mul hRP))))
    · exact continuousAt_const
    · exact (hC 2).mul (hZ.mul ((hcp.mul (hL.add hR)).add (hc.mul (hLP.add hRP))))
    · exact (hC 3).mul (((hX.mul_const (-(1/2))).mul hLC).add
        (hX.mul ((hcp.mul hL).add (hc.mul hLP))))

private theorem continuousAt_kernelReferenceGenerator (q : ℝ) (h₀ : 0 ≤ q) (h₁ : q < 1) :
    ContinuousAt kernelReferenceGenerator q := by
  have hq : 0 < 1-q := by linarith
  have ht : 0 ≤ q/(1-q) := div_nonneg h₀ hq.le
  have hc : 0 < 2*((1+2*(q/(1-q)))/3) := by positivity
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> simp [kernelReferenceGenerator] <;>
    fun_prop (disch := first | exact hq.ne' | exact hc.ne' | positivity)

private theorem kernelReferenceTransfer_ge {δ q : ℝ} (hδ : 0 < δ)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1-δ) (i j : Fin 2) :
    δ/9 ≤ kernelReferenceTransfer q i j := by
  let b := (1-q)/3
  let t := q/(1-q)
  have hb : δ/3 ≤ b := by dsimp only [b]; linarith
  have hbp : 0 ≤ b := (by positivity : 0 ≤ δ/3).trans hb
  have ht : 0 ≤ t := div_nonneg hq₀ (by linarith)
  have hl (s : ℝ) (hs : (1:ℝ)/3 ≤ s) : δ/9 ≤ b*s := by
    calc
      _ = (δ/3)*((1:ℝ)/3) := by ring
      _ ≤ _ := mul_le_mul hb hs (by norm_num) hbp
  fin_cases i <;> fin_cases j
  · exact hl _ (by linarith)
  · exact (by linarith : δ/9 ≤ δ/3).trans hb
  · exact hl _ (by linarith)
  · exact hl _ (by linarith)

private noncomputable def transferDiscrepancy (p : TransferParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  transferDirectionalAtParams p - transferCommutator (kernelReferenceGenerator (p 0)) (transferAtParams p)

private theorem continuousAt_transferDiscrepancy (p : TransferParams) (ha : p 1 ≠ 0)
    (h₀ : 0 ≤ p 0) (h₁ : p 0 < 1) : ContinuousAt transferDiscrepancy p := by
  obtain ⟨hT,hD⟩ := continuousAt_transfer_pair p ha
  have hQ : ContinuousAt (fun x : TransferParams ↦ x 0) p := (continuous_apply 0).continuousAt
  have hK : ContinuousAt (fun x : TransferParams ↦ kernelReferenceGenerator (x 0)) p := by
    change ContinuousAt (kernelReferenceGenerator ∘ (fun x : TransferParams ↦ x 0)) p
    exact ContinuousAt.comp (f := fun x : TransferParams ↦ x 0) (x := p)
      (continuousAt_kernelReferenceGenerator (p 0) h₀ h₁) hQ
  unfold transferDiscrepancy transferCommutator
  exact hD.sub ((hK.mul hT).sub (hT.mul hK))

set_option maxHeartbeats 1600000 in
/-- Uniformly for bulk q, a row sufficiently close to its flat reference
has comparable positive entries and a small entrywise commutator error. -/
theorem kernelInteriorTransfer_nearReference {δ ε : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hε : 0 < ε) :
    ∃ η > 0, ∀ q a bp bm x y : ℝ, 0 ≤ q → q ≤ 1-δ →
      |a-(1-q)| ≤ η → |bp-(1-q)/3| ≤ η → |bm-(1-q)/3| ≤ η → |x| ≤ η → |y| ≤ η →
      ∀ i j, δ/18 ≤ kernelInteriorTransfer q a bp bm x y i j ∧
        |(kernelInteriorDirectional q a bp bm x y -
          transferCommutator (kernelReferenceGenerator q) (kernelInteriorTransfer q a bp bm x y)) i j|
          ≤ ε * kernelInteriorTransfer q a bp bm x y i j := by
  let low : TransferParams := ![0,δ/2,-1,-1,-1,-1]
  let high : TransferParams := ![1-δ,2,2,2,1,1]
  let C : Set TransferParams := Set.Icc low high
  let A (p : TransferParams) (i j : Fin 2) :=
    (transferAtParams p i j, transferDiscrepancy p i j)
  have hC : IsCompact C := isCompact_Icc
  have hAC : ContinuousOn A C := by
    intro p hp
    have h₀ : 0 ≤ p 0 := hp.1 0
    have h₁ : p 0 < 1 := (show p 0 ≤ 1-δ from hp.2 0).trans_lt (by linarith)
    have ha : p 1 ≠ 0 := ne_of_gt ((by positivity : 0 < δ/2).trans_le (show δ/2 ≤ p 1 from hp.1 1))
    have hT := (continuousAt_transfer_pair p ha).1
    have hB := continuousAt_transferDiscrepancy p ha h₀ h₁
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    exact ((continuousAt_pi.mp (continuousAt_pi.mp hT i) j).prodMk
      (continuousAt_pi.mp (continuousAt_pi.mp hB i) j))
  have hu := Metric.uniformContinuousOn_iff.mp (hC.uniformContinuousOn_of_continuous hAC)
  let κ := min (δ/18) (ε*(δ/18))
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  obtain ⟨r,hr,hUC⟩ := hu κ hκ
  let η := min (δ/2) (min (1/2 : ℝ) (r/2))
  have hη : 0 < η := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  refine ⟨η,hη,?_⟩
  intro q a bp bm x y hq₀ hq₁ ha hbp hbm hx hy i j
  have hηδ : η ≤ δ/2 := min_le_left _ _
  have hη₁ : η ≤ 1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηr : η < r := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  let p : TransferParams := ![q,a,bp,bm,x,y]
  let s : TransferParams := ![q,1-q,(1-q)/3,(1-q)/3,0,0]
  have hp : p ∈ C := by
    change (∀ i, low i ≤ p i) ∧ (∀ i, p i ≤ high i)
    constructor <;> intro k <;> fin_cases k <;> simp [low,high,p] <;>
      linarith [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hbp).1,(abs_le.mp hbp).2,
        (abs_le.mp hbm).1,(abs_le.mp hbm).2,(abs_le.mp hx).1,(abs_le.mp hx).2,
        (abs_le.mp hy).1,(abs_le.mp hy).2]
  have hs : s ∈ C := by
    change (∀ i, low i ≤ s i) ∧ (∀ i, s i ≤ high i)
    constructor <;> intro k <;> fin_cases k <;> simp [low,high,s] <;> linarith
  have hdist : dist p s < r := by
    apply (dist_pi_lt_iff hr).mpr
    intro k
    rw [Real.dist_eq]
    fin_cases k <;> simp [p,s] <;> linarith
  have hd := hUC p hp s hs hdist
  have hRef : transferAtParams s = kernelReferenceTransfer q := kernelInteriorTransfer_flat q
  have hZero : transferDiscrepancy s = 0 := by
    unfold transferDiscrepancy transferCommutator
    change kernelInteriorDirectional q (1-q) ((1-q)/3) ((1-q)/3) 0 0 -
      (kernelReferenceGenerator q * transferAtParams s - transferAtParams s * kernelReferenceGenerator q) = _
    rw [kernelInteriorDirectional_flat, hRef, kernelReferenceDerivative_eq_commutator hq₀ (by linarith), sub_self]
  have hxy := (dist_pi_lt_iff hκ).mp ((dist_pi_lt_iff hκ).mp hd i) j
  change dist (transferAtParams p i j, transferDiscrepancy p i j)
    (transferAtParams s i j, transferDiscrepancy s i j) < κ at hxy
  rw [Prod.dist_eq, hRef, hZero, Matrix.zero_apply, Real.dist_eq, Real.dist_eq, sub_zero] at hxy
  have hEntry : |transferAtParams p i j - kernelReferenceTransfer q i j| < κ :=
    (le_max_left _ _).trans_lt hxy
  have hError : |transferDiscrepancy p i j| < κ := (le_max_right _ _).trans_lt hxy
  have hLower : δ/18 ≤ transferAtParams p i j := by
    have hRefL := kernelReferenceTransfer_ge hδ hq₀ hq₁ i j
    have hGap := (abs_lt.mp hEntry).1
    have hBound : κ ≤ δ/18 := min_le_left _ _
    linarith
  refine ⟨hLower,hError.le.trans ?_⟩
  exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hLower hε.le)

end NHBandPoisson
