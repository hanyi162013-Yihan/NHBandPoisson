module

public import NHBandPoisson.CrossoverGaussianUnitaryCompleteBlocks
public import NHBandPoisson.CrossoverGaussianBlockGrid
public import NHBandPoisson.GinibreSpectralBridgeGaugedMaximum

/-! The block-aligned unitary grid is obtained from consecutive
independent block intervals by multiplying their endpoint increments. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators Topology

namespace NHBandPoisson

variable {L r k : ℕ}
local notation "I" => Fin k×Fin k
local notation "G" => ComplexUnitary (Fin k)

def crossoverUnitaryPrefixes {U : Type*} [Group U] (v : Fin r→U) (i : Fin (r+1)) : U :=
  ginibreGroupIntervalProduct v 0 i.val

theorem continuous_crossoverUnitaryPrefixes {U : Type*} [Group U] [TopologicalSpace U] [ContinuousMul U] :
    Continuous (crossoverUnitaryPrefixes (U:=U) (r:=r)) := by
  apply continuous_pi
  intro i
  change Continuous (fun v : Fin r→U ↦ ginibreGroupIntervalProduct v 0 i.val)
  simp_rw [ginibreGroupIntervalProduct_prefix _ (Nat.le_of_lt_succ i.isLt)]
  exact (continuous_ginibreOrderedFinProduct _).comp
    (continuous_pi fun j ↦ continuous_apply (Fin.castLE (Nat.le_of_lt_succ i.isLt) j))

theorem ginibreGroupIntervalProduct_grid_eq_prefixes {U : Type*} [Group U]
    (x : Fin L→U) (a : Fin (r+1)→ℕ) (ha : Monotone a) (h₀ : a 0=0) (hL : ∀ i,a i≤L)
    (i : Fin (r+1)) :
    ginibreGroupIntervalProduct x 0 (a i) =
      crossoverUnitaryPrefixes (fun j : Fin r ↦ ginibreGroupIntervalProduct x (a j.castSucc) (a j.succ)) i := by
  let v (j : Fin r) := ginibreGroupIntervalProduct x (a j.castSucc) (a j.succ)
  change ginibreGroupIntervalProduct x 0 (a i)=ginibreGroupIntervalProduct v 0 i.val
  induction i using Fin.induction with
  | zero =>
    change ginibreGroupIntervalProduct x 0 (a 0)=ginibreGroupIntervalProduct v 0 0
    rw [h₀]
    simp [ginibreGroupIntervalProduct]
  | succ j ih =>
    simp only [Fin.val_succ,Fin.val_castSucc] at ih ⊢
    have hab : a j.castSucc≤a j.succ := ha (by exact Nat.le_succ _)
    have hOne : ginibreGroupIntervalProduct v j.val (j.val+1)=v j := by
      unfold ginibreGroupIntervalProduct
      rw [dite_eq_left (Nat.succ_le_of_lt j.isLt)]
      have e : j.val+1-j.val=1 := Nat.add_sub_cancel_left _ _
      rw [← ginibreOrderedFinProduct_cast e.symm
        (ginibreIntervalSlice v j.val (j.val+1) (Nat.succ_le_of_lt j.isLt))]
      rw [ginibreOrderedFinProduct_succ,ginibreOrderedFinProduct_zero,mul_one]
      congr 1
    rw [← ginibreGroupIntervalProduct_add_adjacent x (Nat.zero_le (a j.castSucc)) hab (hL j.succ),
      ← ginibreGroupIntervalProduct_add_adjacent v (Nat.zero_le j.val) (Nat.le_succ _)
        (Nat.succ_le_of_lt j.isLt),ih,hOne]

theorem mul_crossoverBlockGridIndex_le (L d : ℕ) (v : unitInterval) :
    crossoverBlockGridIndex L d v*d≤L := by
  have hv : v≤1 := v.property.2
  have h := crossoverBlockGridIndex_mono L d hv
  rw [crossoverBlockGridIndex_one] at h
  exact (Nat.mul_le_mul_right _ h).trans (Nat.div_mul_le_self _ _)

def crossoverCompactFreeHeatGrid {U : Type*} [Group U] {r L : ℕ}
    (v : Fin (r+1)→unitInterval) (x : Fin L→U) (i : Fin (r+1)) : U :=
  ginibreGroupIntervalProduct x 0 (crossoverBlockGridIndex L 1 (v i)*1)

theorem measurable_crossoverCompactFreeHeatGrid {U : Type*} [Group U]
    [MeasurableSpace U] [MeasurableMul₂ U] {r L : ℕ}
    (v : Fin (r+1)→unitInterval) : Measurable (crossoverCompactFreeHeatGrid (U:=U) (L:=L) v) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_ginibreGroupIntervalProduct _ _ _

def crossoverGaussianUnitaryBlockGrid (d : ℕ) (v : Fin (r+1)→unitInterval) (t : ℝ)
    (x : Fin L×I→ℝ) (i : Fin (r+1)) : G :=
  ginibreGroupIntervalProduct (crossoverGaussianUnitaryStep t x) 0 (crossoverBlockGridIndex L d (v i)*d)

theorem measurable_crossoverGaussianUnitaryBlockGrid (d : ℕ) (v : Fin (r+1)→unitInterval) (t : ℝ) :
    Measurable (crossoverGaussianUnitaryBlockGrid (L:=L) (k:=k) d v t) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (measurable_ginibreGroupIntervalProduct _ _ _).comp (measurable_pi_iff.mpr fun j ↦
    (continuous_ginibreHermitianCoordinateExp.comp (continuous_crossoverCompactHeatCoordinates t)).measurable.comp
      (measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (j,p)))

set_option maxHeartbeats 11500000 in
theorem crossoverGaussianUnitaryBlockGrid_eq_intervals (d : ℕ)
    (v : Fin (r+1)→unitInterval) (hv : Monotone v) (h₀ : v 0=0) (t : ℝ) (x : ℕ→ℝ) :
    let b := crossoverBlockGridIntervalStart L d v
    let n := crossoverBlockGridIntervalLength L d v
    let z (i : Fin r) := ginibreOrderedFinProduct (fun j : Fin (n i) ↦
      crossoverGaussianUnitaryBlock t (crossoverGaussianChannelBlockArray I d (b i) (n i) x j))
    crossoverGaussianUnitaryBlockGrid (L:=L) d v t (crossoverFiniteChannelInnovations I L x)=
      crossoverUnitaryPrefixes z := by
  intro b n z
  let a (i : Fin (r+1)) := crossoverBlockGridIndex L d (v i)*d
  let w := crossoverGaussianUnitaryStep t (crossoverFiniteChannelInnovations I L x)
  have hmono : Monotone a := fun _ _ h ↦ Nat.mul_le_mul_right _ (crossoverBlockGridIndex_mono L d (hv h))
  have ha₀ : a 0=0 := by simp [a,h₀,crossoverBlockGridIndex_zero]
  have haL (i : Fin (r+1)) : a i≤L := mul_crossoverBlockGridIndex_le L d _
  have hz (i : Fin r) : z i=ginibreGroupIntervalProduct w (a i.castSucc) (a i.succ) := by
    have ht : b i+n i=crossoverBlockGridIndex L d (v i.succ) :=
      crossoverBlockGridIntervalStart_add_length L d v hv i
    have hL : (b i+n i)*d≤L := by rw [ht]; exact haL i.succ
    have hLen : a i.succ-a i.castSucc=n i*d := by
      change _-b i*d=_
      rw [show a i.succ=(b i+n i)*d from by simp only [a,ht],Nat.add_mul,Nat.add_sub_cancel_left]
    dsimp only [z]
    rw [crossoverGaussianUnitaryCompleteBlocks_eq_interval hL t x]
    unfold ginibreGroupIntervalProduct
    rw [dite_eq_left (haL i.succ),← ginibreOrderedFinProduct_cast hLen]
    apply congrArg ginibreOrderedFinProduct
    funext j
    apply congrArg w
    apply Fin.ext
    simp only [ginibreIntervalSite,Fin.val_cast]
    rfl
  funext i
  change ginibreGroupIntervalProduct w 0 (a i)=crossoverUnitaryPrefixes z i
  rw [ginibreGroupIntervalProduct_grid_eq_prefixes w a hmono ha₀ haL]
  exact congrArg (fun y ↦ crossoverUnitaryPrefixes y i) (funext hz).symm

end NHBandPoisson
