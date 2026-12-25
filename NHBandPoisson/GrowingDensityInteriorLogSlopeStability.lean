module

public import NHBandPoisson.GrowingDensityPinnedRowLogScore
public import NHBandPoisson.KernelTableTransferSlopes
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The local logarithmic slopes depend Lipschitz-continuously on the
four interior parameters on the compact near-flat parameter box. -/

@[expose] public noncomputable section

open Set
open scoped BigOperators Topology Matrix

namespace NHBandPoisson

theorem growingDensity_unitTransfer_eq_maskedMinor (q a x y : ℝ) (i j : Fin 2) :
    kernelInteriorTransfer q a 1 1 x y i j =
      maskedReferenceLocalMinor Finset.univ x y (3/a) q (kernelIncomingSlots i ∪ kernelOutgoingSlots j) := by
  have hβ : 3*q/a=3/a*q := by ring
  have hExp : (y-x)/2 = -x/2+y/2 := by ring
  fin_cases i <;> fin_cases j <;>
    norm_num [kernelInteriorTransfer,kernelIncomingSlots,kernelOutgoingSlots,
      maskedReferenceLocalMinor_univ,maskedLocalShare_univ,shareNumerator,shareRootRatio,
      hβ,hExp,Matrix.cons_val_zero,Matrix.cons_val_one,Finset.sum_pair,Finset.prod_pair,← Real.exp_add]

theorem growingDensity_unitTransfer_pos (q a x y : ℝ) (hq : 0≤q) (ha : 0≤a) (i j : Fin 2) :
    0<kernelInteriorTransfer q a 1 1 x y i j := by
  rw [growingDensity_unitTransfer_eq_maskedMinor]
  exact maskedReferenceLocalMinor_pos _ (Finset.mem_univ _) _ _ (by positivity) hq
    (by simp [one_notMem_kernelIncomingSlots,one_notMem_kernelOutgoingSlots])

def growingDensityInteriorUnitLogSlope (q a x y : ℝ) (left : Bool) (i j : Fin 2) : ℝ :=
  let u : ℝ := if left then 1 else 0
  let v : ℝ := if left then 0 else 1
  deriv (fun t : ℝ ↦ Real.log (kernelInteriorTransfer q a 1 1 (x+u*t) (y+v*t) i j)) 0

private def growingDensitySlopeTransfer (i j : Fin 2) (p : Fin 4 → ℝ) : ℝ :=
  kernelInteriorTransfer (p 0) (p 1) 1 1 (p 2) (p 3) i j

private def growingDensitySlopeDomain (i j : Fin 2) : Set (Fin 4 → ℝ) :=
  {p | p 1≠0} ∩ (growingDensitySlopeTransfer i j) ⁻¹' {x | x≠0}

private theorem contDiffOn_growingDensitySlopeTransfer (i j : Fin 2) :
    ContDiffOn ℝ 2 (growingDensitySlopeTransfer i j) {p | p 1≠0} := by
  let U : Set (Fin 4 → ℝ) := {p | p 1≠0}
  have h (z : Fin 4) : ContDiffOn ℝ 2 (fun p : Fin 4 → ℝ ↦ p z) U :=
    (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) z).contDiffOn
  have hD : ContDiffOn ℝ 2 (fun p : Fin 4 → ℝ ↦ neighborhoodRatio (p 2) (p 3)) U :=
    (contDiffOn_const.add (h 2).neg.exp).add (h 3).exp
  have hd (p : Fin 4 → ℝ) (_ : p∈U) : neighborhoodRatio (p 2) (p 3)≠0 :=
    (neighborhoodRatio_pos _ _).ne'
  have hOne : ContDiffOn ℝ 2 (fun _ : Fin 4 → ℝ ↦ (1:ℝ)) U := contDiffOn_const
  have hThree : ContDiffOn ℝ 2 (fun _ : Fin 4 → ℝ ↦ (3:ℝ)) U := contDiffOn_const
  have hC := (((hThree.mul (h 0)).div (h 1) (fun _ hp ↦ hp)).mul (hOne.div hD hd)).sub hOne
  have hl := ((h 2).neg.exp).div hD hd
  have hr := (h 3).exp.div hD hd
  have hL := ((h 2).neg.div_const 2).exp.mul (hOne.add (hC.mul hl))
  have hR := ((h 3).div_const 2).exp.mul (hOne.add (hC.mul hr))
  have hB := (((h 3).sub (h 2)).div_const 2).exp.mul (hOne.add (hC.mul (hl.add hr)))
  fin_cases i <;> fin_cases j
  · refine hR.congr ?_
    intro p _
    simp [growingDensitySlopeTransfer,kernelInteriorTransfer]
  · exact hOne
  · refine hB.congr ?_
    intro p _
    simp [growingDensitySlopeTransfer,kernelInteriorTransfer]
  · refine hL.congr ?_
    intro p _
    simp [growingDensitySlopeTransfer,kernelInteriorTransfer]

private theorem isOpen_growingDensitySlopeDomain (i j : Fin 2) :
    IsOpen (growingDensitySlopeDomain i j) := by
  let U : Set (Fin 4 → ℝ) := {p | p 1≠0}
  let O : Set ℝ := {z | z≠0}
  have hU : IsOpen U := isOpen_ne_fun (continuous_apply (1:Fin 4)) continuous_const
  have hO : IsOpen O := isOpen_ne_fun continuous_id continuous_const
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hP : p∈U := hp.1
  have hT : growingDensitySlopeTransfer i j p∈O := hp.2
  have hCont := (contDiffOn_growingDensitySlopeTransfer i j).continuousOn p hP
  have hc := hCont.continuousAt (hU.mem_nhds hP)
  exact Filter.inter_mem (hU.mem_nhds hP) (hc.preimage_mem_nhds (hO.mem_nhds hT))

private def growingDensitySlopeLog (i j : Fin 2) (p : Fin 4 → ℝ) : ℝ :=
  Real.log (growingDensitySlopeTransfer i j p)

private theorem contDiffOn_growingDensitySlopeLog (i j : Fin 2) :
    ContDiffOn ℝ 2 (growingDensitySlopeLog i j) (growingDensitySlopeDomain i j) := by
  exact ((contDiffOn_growingDensitySlopeTransfer i j).mono Set.inter_subset_left).log (fun _ hp ↦ hp.2)

private def growingDensitySlopeDirection (left : Bool) : Fin 4 → ℝ :=
  ![0,0,(if left then 1 else 0),(if left then 0 else 1)]

private theorem growingDensityInteriorUnitLogSlope_eq_fderiv (q a x y : ℝ) (left : Bool) (i j : Fin 2)
    (hp : (![q,a,x,y]:Fin 4 → ℝ)∈growingDensitySlopeDomain i j) :
    growingDensityInteriorUnitLogSlope q a x y left i j =
      fderiv ℝ (growingDensitySlopeLog i j) ![q,a,x,y] (growingDensitySlopeDirection left) := by
  let p : Fin 4 → ℝ := ![q,a,x,y]
  let V := growingDensitySlopeDirection left
  have hF := (contDiffOn_growingDensitySlopeLog i j p hp).contDiffAt
    ((isOpen_growingDensitySlopeDomain i j).mem_nhds hp)
  have hd := (hF.differentiableAt (by norm_num)).hasFDerivAt
  have hC : HasDerivAt (fun t : ℝ ↦ p+t • V) V 0 := by
    simpa only [id_eq,one_smul] using (((hasDerivAt_id (0:ℝ)).smul_const V).const_add p)
  have hB : (fun t : ℝ ↦ (p+t • V)) 0=p := by simp
  have h := hd.comp_hasDerivAt_of_eq (0:ℝ) hC hB.symm
  unfold growingDensityInteriorUnitLogSlope
  dsimp only
  change _ = fderiv ℝ (growingDensitySlopeLog i j) p V
  rw [← h.deriv]
  congr 1
  funext t
  have h' : p+t • V =
      ![q,a,x+(if left then (1:ℝ) else 0)*t,y+(if left then (0:ℝ) else 1)*t] := by
    funext z
    fin_cases z <;> simp [p,V,growingDensitySlopeDirection,mul_comm]
  rw [Function.comp_apply,h']
  rfl

private def growingDensitySlopeBox (Q : ℝ) : Set (Fin 4 → ℝ) :=
  Icc ![0,(1-Q)/2,-1,-1] ![Q,2,1,1]

private theorem growingDensitySlopeBox_subset_domain (Q : ℝ) (hQ : Q<1) (i j : Fin 2) :
    growingDensitySlopeBox Q⊆growingDensitySlopeDomain i j := by
  intro p hp
  have hq : 0≤p 0 := hp.1 (0:Fin 4)
  have ha : (1-Q)/2≤p 1 := hp.1 (1:Fin 4)
  have ha' : 0<p 1 := by linarith
  exact ⟨ha'.ne',(growingDensity_unitTransfer_pos _ _ _ _ hq ha'.le i j).ne'⟩

theorem exists_growingDensityInteriorUnitLogSlope_close {Q : ℝ} (hQ₀ : 0≤Q) (hQ₁ : Q<1) :
    ∃ C≥0, ∀ q∈Icc 0 Q, ∀ ε : ℝ, 0≤ε → ε≤(1-Q)/2 →
      ∀ a x y : ℝ, |a-(1-q)|≤ε → |x|≤ε → |y|≤ε →
      ∀ (left : Bool) (i j : Fin 2), |growingDensityInteriorUnitLogSlope q a x y left i j-
        growingDensityInteriorUnitLogSlope q (1-q) 0 0 left i j|≤C*ε := by
  classical
  let K := growingDensitySlopeBox Q
  let G (left : Bool) (i j : Fin 2) (p : Fin 4 → ℝ) :=
    fderiv ℝ (growingDensitySlopeLog i j) p (growingDensitySlopeDirection left)
  have hK (left : Bool) (i j : Fin 2) : ∃ L, LipschitzOnWith L (G left i j) K := by
    have hD : ContDiffOn ℝ 1 (fderiv ℝ (growingDensitySlopeLog i j)) (growingDensitySlopeDomain i j) :=
      (contDiffOn_growingDensitySlopeLog i j).fderiv_of_isOpen
        (isOpen_growingDensitySlopeDomain i j) (by norm_num)
    have h : ContDiffOn ℝ 1 (G left i j) K :=
      (hD.clm_apply contDiffOn_const).mono (growingDensitySlopeBox_subset_domain Q hQ₁ i j)
    exact h.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  choose L hL using hK
  let M := ∑ p : Bool × Fin 2 × Fin 2, (L p.1 p.2.1 p.2.2:ℝ)
  refine ⟨M,Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _,?_⟩
  intro q hq ε hε hε' a x y ha hx hy b i j
  let u : Fin 4 → ℝ := ![q,a,x,y]
  let v : Fin 4 → ℝ := ![q,1-q,0,0]
  have hu : u∈K := by
    refine ⟨fun k ↦ ?_,fun k ↦ ?_⟩ <;> fin_cases k <;> dsimp [u]
    all_goals linarith [hq.1,hq.2,(abs_le.mp ha).1,(abs_le.mp ha).2,
      (abs_le.mp hx).1,(abs_le.mp hx).2,(abs_le.mp hy).1,(abs_le.mp hy).2]
  have hv : v∈K := by
    refine ⟨fun k ↦ ?_,fun k ↦ ?_⟩ <;> fin_cases k <;> dsimp [v]
    all_goals linarith [hq.1,hq.2]
  have hDist : dist u v≤ε := by
    rw [dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg hε).mpr fun k ↦ ?_
    simp only [Pi.sub_apply,Real.norm_eq_abs,u,v]
    fin_cases k <;> simp_all
  have hLip := (hL b i j).dist_le_mul u hu v hv
  rw [Real.dist_eq] at hLip
  have hM : (L b i j:ℝ)≤M := Finset.single_le_sum
    (fun p _ ↦ NNReal.coe_nonneg (L p.1 p.2.1 p.2.2)) (Finset.mem_univ (b,i,j))
  rw [growingDensityInteriorUnitLogSlope_eq_fderiv _ _ _ _ _ _ _
      (growingDensitySlopeBox_subset_domain Q hQ₁ i j hu),
    growingDensityInteriorUnitLogSlope_eq_fderiv _ _ _ _ _ _ _
      (growingDensitySlopeBox_subset_domain Q hQ₁ i j hv)]
  exact hLip.trans ((mul_le_mul_of_nonneg_left hDist (NNReal.coe_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hM hε))

end NHBandPoisson
