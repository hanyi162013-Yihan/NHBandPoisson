module

public import NHBandPoisson.GrowingDensityPinnedTableFactors
public import NHBandPoisson.KernelLocalTransfer
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! A transverse interior vertex of a pinned table gives the same
two-state transfer as in Appendix D, with the outgoing occupancies
selected using the column owner relative to the pin. -/

@[expose] public noncomputable section

open Set
open scoped BigOperators Matrix

namespace NHBandPoisson

variable {m : ℕ}

def growingDensityPinnedTransverseInteriorTransfer (W : ℕ) (r : Fin (m+2)) (q : ℝ)
    (y : Fin (m+1) → ℝ) (x : KernelFullTable (m+1)) (j : Fin m) : Matrix (Fin 2) (Fin 2) ℝ :=
  let i := j.succ.castSucc
  let owner := growingDensityPinnedColumnOwner r j.succ
  kernelInteriorTransfer q ((growingDensityPinnedTableCapacity W r x.1 i:ℝ)/W)
    ((x.2 i owner:ℝ)/W) ((x.2 j.succ.succ owner:ℝ)/W) (y j.castSucc) (y j.succ)

theorem growingDensityPinnedTransverseInteriorTransfer_eq_local (W : ℕ) (r : Fin (m+2))
    (q : ℝ) (y : Fin (m+1) → ℝ) (x : KernelFullTable (m+1))
    (s : Fin (m+1) → Fin 2) (j : Fin m) :
    growingDensityPinnedTransverseInteriorTransfer W r q y x j (s j.castSucc) (s j.succ) =
      growingDensityPinnedFixedSignMarkFactor W r (kernelPathSignEquiv (m+1) s) x j.succ *
        growingDensityPinnedFixedSignRowFactor W r true (growingDensityPinnedTableCapacity W r x.1)
          q y (kernelPathSignEquiv (m+1) s) j.succ.castSucc := by
  unfold growingDensityPinnedTransverseInteriorTransfer growingDensityPinnedFixedSignMarkFactor
    growingDensityPinnedFixedSignRowFactor
  rw [kernelInteriorTransfer_eq_local,kernelPathInterior_slots,openPathSlots_interior,
    show j.succ.castSucc=j.castSucc.succ from (Fin.succ_castSucc j).symm,
    openPathIncidentLog_succ,
    show j.castSucc.succ=j.succ.castSucc from Fin.succ_castSucc j,
    openPathIncidentLog_castSucc,kernelPathSignEquiv_apply_val]
  simp only [growingDensityPinnedReferenceBeta,Bool.true_eq_false,and_false,ite_false]
  split_ifs <;> rfl

private def growingDensityTransferParameterBox (Q : ℝ) : Set (Fin 6 → ℝ) :=
  Icc ![0,(1-Q)/2,-1,-1,-1,-1] ![Q,2,2,2,1,1]

private theorem contDiffOn_growingDensityTransferParameterBox (Q : ℝ) (hQ : Q<1) (i j : Fin 2) :
    ContDiffOn ℝ 1 (fun v : Fin 6 → ℝ ↦ kernelInteriorTransfer (v 0) (v 1) (v 2) (v 3)
      (v 4) (v 5) i j) (growingDensityTransferParameterBox Q) := by
  let K := growingDensityTransferParameterBox Q
  have h (j : Fin 6) : ContDiffOn ℝ 1 (fun v : Fin 6 → ℝ ↦ v j) K :=
    (contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) j).contDiffOn
  have hA (v : Fin 6 → ℝ) (hv : v∈K) : v 1≠0 := by
    have hh : (1-Q)/2≤v 1 := (show ![0,(1-Q)/2,-1,-1,-1,-1]≤v from hv.1) (1:Fin 6)
    exact ne_of_gt (by linarith)
  have hD : ContDiffOn ℝ 1 (fun v : Fin 6 → ℝ ↦ neighborhoodRatio (v 4) (v 5)) K :=
    (contDiffOn_const.add (h 4).neg.exp).add (h 5).exp
  have hD₀ (v : Fin 6 → ℝ) (_ : v∈K) : neighborhoodRatio (v 4) (v 5)≠0 :=
    (neighborhoodRatio_pos _ _).ne'
  have hL := ((h 4).neg.exp).div hD hD₀
  have hR := ((h 5).exp).div hD hD₀
  have hOne : ContDiffOn ℝ 1 (fun _ : Fin 6 → ℝ ↦ (1:ℝ)) K := contDiffOn_const
  have hThree : ContDiffOn ℝ 1 (fun _ : Fin 6 → ℝ ↦ (3:ℝ)) K := contDiffOn_const
  have hc := (((hThree.mul (h 0)).div (h 1) hA).mul (hOne.div hD hD₀)).sub hOne
  have hfL := ((h 4).neg.div_const 2).exp.mul (hOne.add (hc.mul hL))
  have hfR := ((h 5).div_const 2).exp.mul (hOne.add (hc.mul hR))
  have hfB := (((h 5).sub (h 4)).div_const 2).exp.mul (hOne.add (hc.mul (hL.add hR)))
  fin_cases i <;> fin_cases j
  · exact (h 2).mul hfR
  · exact h 3
  · exact (h 2).mul hfB
  · exact (h 3).mul hfL

private theorem growingDensityFrozenTransfer_uniform_lower {q Q : ℝ} (hq : q∈Icc 0 Q) (hQ : Q<1)
    (i j : Fin 2) : (1-Q)/9≤kernelReferenceTransfer q i j := by
  have ht : 0≤q/(1-q) := div_nonneg hq.1 (by linarith [hq.2])
  have hb : 0≤(1-q)/3 := by linarith [hq.2]
  have h₀ : (1-Q)/9≤((1-q)/3)*(1/3) := by linarith [hq.2]
  fin_cases i <;> fin_cases j
  · exact h₀.trans (mul_le_mul_of_nonneg_left (by linarith) hb)
  · change (1-Q)/9≤(1-q)/3
    linarith [hq.2]
  · exact h₀.trans (mul_le_mul_of_nonneg_left (by linarith) hb)
  · exact h₀.trans (mul_le_mul_of_nonneg_left (by linarith) hb)

theorem exists_growingDensityPinnedFrozenTransfer_relative {Q : ℝ} (hQ₀ : 0≤Q) (hQ₁ : Q<1) :
    ∃ C≥0, ∀ q∈Icc 0 Q, ∀ ε : ℝ, 0≤ε → ε≤(1-Q)/2 →
      ∀ a bPlus bMinus x y : ℝ,
        |a-(1-q)|≤ε → |bPlus-(1-q)/3|≤ε → |bMinus-(1-q)/3|≤ε →
        |x|≤ε → |y|≤ε →
        ∀ i j, |kernelInteriorTransfer q a bPlus bMinus x y i j-kernelReferenceTransfer q i j| ≤
          C*ε*kernelReferenceTransfer q i j := by
  classical
  let K := growingDensityTransferParameterBox Q
  let G (i j : Fin 2) (v : Fin 6 → ℝ) :=
    kernelInteriorTransfer (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) i j
  have hK (i j : Fin 2) : ∃ L, LipschitzOnWith L (G i j) K :=
    (contDiffOn_growingDensityTransferParameterBox Q hQ₁ i j).exists_lipschitzOnWith one_ne_zero
      (convex_Icc _ _) isCompact_Icc
  choose L hL using hK
  let M := ∑ p : Fin 2 × Fin 2, (L p.1 p.2:ℝ)
  let c := (1-Q)/9
  have hc : 0<c := by unfold c; linarith
  have hM : 0≤M := Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _
  refine ⟨M/c,div_nonneg hM hc.le,?_⟩
  intro q hq ε hε hε' a bp bm x y ha hp hm hx hy i j
  let u : Fin 6 → ℝ := ![q,a,bp,bm,x,y]
  let v : Fin 6 → ℝ := ![q,1-q,(1-q)/3,(1-q)/3,0,0]
  have hu : u∈K := by
    refine ⟨fun k ↦ ?_,fun k ↦ ?_⟩ <;> fin_cases k <;> dsimp [u]
    all_goals linarith [hq.1,hq.2,(abs_le.mp ha).1,(abs_le.mp ha).2,
      (abs_le.mp hp).1,(abs_le.mp hp).2,(abs_le.mp hm).1,(abs_le.mp hm).2,
      (abs_le.mp hx).1,(abs_le.mp hx).2,(abs_le.mp hy).1,(abs_le.mp hy).2]
  have hv : v∈K := by
    refine ⟨fun k ↦ ?_,fun k ↦ ?_⟩ <;> fin_cases k <;> dsimp [v]
    all_goals linarith [hq.1,hq.2]
  have hDist : dist u v≤ε := by
    rw [dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg hε).mpr (fun k ↦ ?_)
    simp only [Pi.sub_apply,Real.norm_eq_abs,u,v]
    fin_cases k <;> simp_all
  have hLip := (hL i j).dist_le_mul u hu v hv
  change dist (kernelInteriorTransfer q a bp bm x y i j)
    (kernelInteriorTransfer q (1-q) ((1-q)/3) ((1-q)/3) 0 0 i j)≤(L i j:ℝ)*dist u v at hLip
  rw [kernelInteriorTransfer_flat,Real.dist_eq] at hLip
  have hLM : (L i j:ℝ)≤M := Finset.single_le_sum (fun p _ ↦ NNReal.coe_nonneg (L p.1 p.2))
    (Finset.mem_univ (i,j))
  have hScale : M≤M/c*kernelReferenceTransfer q i j := by
    calc
      _ = M/c*c := (div_mul_cancel₀ _ hc.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (growingDensityFrozenTransfer_uniform_lower hq hQ₁ i j)
        (div_nonneg hM hc.le)
  calc
    _ ≤ (L i j:ℝ)*dist u v := hLip
    _ ≤ (L i j:ℝ)*ε := mul_le_mul_of_nonneg_left hDist (NNReal.coe_nonneg _)
    _ ≤ M*ε := mul_le_mul_of_nonneg_right hLM hε
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hScale hε]

end NHBandPoisson
