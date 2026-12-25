module

public import NHBandPoisson.RevisedOpenBridge
public import NHBandPoisson.RevisedOpenGrouping

/-! In the normalized open matrix the amplitude row has a single
mean vector. Its edge entries have opposite signs at the two endpoints. -/

@[expose] public noncomputable section

open Matrix Finset
open scoped ComplexConjugate

namespace NHBandPoisson.RevisedOpen

variable {W n : ℕ} {μ : Fin (n+1) → ℝ}

def scaleRow (W : ℕ) (μ : Fin (n+1) → ℝ) (b : Fin (n+1)) : ℂ :=
  (Real.sqrt (3*W):ℂ) * (Real.sqrt (μ b):ℂ)

def bondMean (a : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ) (b : Fin (n+1)) (e : Fin n) :=
  z * scaleRow W μ b * openCofactorBondMean a μ b e

theorem scaleRow_square (W : ℕ) (hμ : ∀ b,0<μ b) (b : Fin (n+1)) :
    scaleRow W μ b * conj (scaleRow W μ b) = ((3*W*μ b:ℝ):ℂ) := by
  rw [scaleRow,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,← sq,mul_pow,
    ← Complex.ofReal_pow,← Complex.ofReal_pow,Real.sq_sqrt (hμ b).le,
    Real.sq_sqrt (by positivity),← Complex.ofReal_mul]

theorem baseMean_bond (hn : 0<n) (a : Fin W) (z : ℂ) (hμ : ∀ b,0<μ b)
    (r : Site W (n+1)) (e : Fin n) :
    baseMean a z μ r (e.castSucc,a)=if r.2=a then bondMean a z μ r.1 e else 0 := by
  unfold baseMean openPathSelectColumn bondMean openCofactorBondMean
  by_cases h : PathIncident r.1 e
  · let j := pathBondOutwardVertex r.1 e
    rw [openPathColumnSource_bond_of_incident a μ r e h]
    simp only [kernelCofactorRowMean_aligned_outward a z μ _ _ _ (ne_unused hn r) _
      (pathBondOutwardVertex_adjacent _ _ h) (pathBondOutwardVertex_ne _ _),
      openCofactorBondShare,ite_eq_left h,scaleRow]
    by_cases hr : r.2=a
    · rw [ite_eq_left hr,ite_eq_left hr]
      have hj : ((Real.sqrt (μ j):ℂ))^2=(μ j:ℂ) := by
        rw [← Complex.ofReal_pow,Real.sq_sqrt (hμ _).le]
      push_cast
      linear_combination
        ((pathBondLocalSign r.1 e:ℂ)*(Real.sqrt (3*W):ℂ)*z*(Real.sqrt (μ r.1):ℂ) /
          (openKernelNeighborMass (alignedVector a μ) r.1:ℂ))*hj
    · simp [hr]
  · rw [openPathColumnSource_bond_eq_none _ _ _ _ h]
    simp [openCofactorBondShare,h]

theorem baseMean_transverse (hn : 0<n) (a : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (r c : Site W (n+1)) (hr : r.2=a) (hc : c.2≠a) : baseMean a z μ r c=0 := by
  have hne : r≠c := fun h ↦ hc ((congrArg Prod.snd h.symm).trans hr)
  simp only [baseMean,openPathSelectColumn,openPathColumnSource_transverse a μ r c hc,
    kernelCofactorRowMean_aligned_transverse_column a z μ _ _ _ _ (ne_unused hn r) hc,
    ite_eq_right hne,neg_zero,mul_zero]

theorem baseMoment_bond (hn : 0<n) (a : Fin W) (z : ℂ) (hμ : ∀ b,0<μ b)
    (r : Site W (n+1)) (e d : Fin n) :
    baseMoment a z μ r (e.castSucc,a) (d.castSucc,a)=
      openCofactorBondMoment a μ r.1 0 e d +
        if r.2=a then bondMean a z μ r.1 e * conj (bondMean a z μ r.1 d) else 0 := by
  rw [baseMoment,openArbitraryNormalizedMoment_amplitude (Fin.pos a) a _ _ (ne_unused hn r) z μ hμ]
  by_cases hr : r.2=a
  · rw [ite_eq_left hr,ite_eq_left hr,openCofactorBondMoment_eq_centered_add]
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,
      Pi.star_apply,Complex.star_def,bondMean,map_mul]
    congr 1
    have hs := openKernelNeighborMass_aligned_pos a μ hμ r.1
    have he : openKernelNeighborMass (alignedVector a μ) r.1 * openCofactorRowTilt a z μ r.1 =
        ‖z‖^2 * (3*W*μ r.1) := by
      unfold openCofactorRowTilt
      field_simp
    rw [he,Complex.ofReal_mul,← scaleRow_square W hμ,Complex.ofReal_pow,← Complex.mul_conj']
    ring
  · simp [hr]


theorem baseMoment_cross (hn : 0<n) (a : Fin W) (z : ℂ) (hμ : ∀ b,0<μ b)
    (r c : Site W (n+1)) (hc : c.2≠a) (e : Fin n) :
    baseMoment a z μ r (e.castSucc,a) c=0 ∧ baseMoment a z μ r c (e.castSucc,a)=0 := by
  have h : baseMoment a z μ r (e.castSucc,a) c=0 :=
    openArbitraryNormalizedMoment_cross a _ z μ r _ _ (ne_unused hn r)
      (fun _ _ he ↦ openPathColumnSource_bond_source a μ r e he) hc
      (openKernelNeighborMass_aligned_pos a μ hμ _)
  refine ⟨h,?_⟩
  rw [← map_zero (starRingEnd ℂ),← h]
  unfold baseMoment
  rw [← integral_openArbitraryNormalizedAffineRow,← integral_openArbitraryNormalizedAffineRow,← integral_conj]
  simp_rw [map_mul,starRingEnd_self_apply,mul_comm (a:=conj _)]

theorem baseMoment_transverse (hn : 0<n) (a : Fin W) (z : ℂ) (hμ : ∀ b,0<μ b)
    (r c d : Site W (n+1)) (hc : c.2≠a) (hd : d.2≠a) :
    baseMoment a z μ r c d =
      (if c=d ∧ OpenAdjacent r.1 c.1 then 1 else 0) +
      (if c=d ∧ r=c then ((3*W*‖z‖^2:ℝ):ℂ) else 0) := by
  rw [baseMoment,openArbitraryNormalizedMoment_transverse (Fin.pos a) a _ z μ r c d (ne_unused hn r)
    hc hd (openKernelNeighborMass_aligned_pos a μ hμ _)]
  push_cast
  rfl

end NHBandPoisson.RevisedOpen
