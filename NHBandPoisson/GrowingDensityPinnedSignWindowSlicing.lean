module

public import NHBandPoisson.GrowingDensityPinnedTransverseSignLaw
public import NHBandPoisson.GrowingDensityExteriorSignWindowWidthRate

/-! Slice out a padded window of the actual sign path while retaining
nonnegativity of all exterior entries. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix

namespace NHBandPoisson

local notation "SignMatrix" => Matrix (Fin 2) (Fin 2) ℝ

def growingDensityPaddedSignWindowIndex (l k r : ℕ) (i : Fin (k+(k+1))) :
    Fin ((l+k)+(k+r+1)) :=
  ⟨l+i.val,by have := i.isLt; omega⟩

theorem growingDensity_exists_signWindow_split {l k r : ℕ} (B : Fin ((l+k)+(k+r+1)) → SignMatrix) :
    ∃ A₀ : Fin l → SignMatrix, ∃ A : Fin k → SignMatrix, ∃ C : Fin k → SignMatrix,
      ∃ C₀ : Fin r → SignMatrix,
      let T := B (growingDensitySignWindowMiddle (l+k) (k+r))
      Fin.append (Fin.append A₀ A) (Fin.cons T (Fin.append C C₀))=B ∧
      (∀ i : Fin (k+(k+1)), (Fin.append A (Fin.cons T C)) i=B (growingDensityPaddedSignWindowIndex l k r i)) ∧
      (∀ z i j, (∀ b,0≤B b i j) → 0≤A₀ z i j) ∧
      (∀ z i j, (∀ b,0≤B b i j) → 0≤C₀ z i j) := by
  let t := growingDensitySignWindowMiddle (l+k) (k+r)
  let A₀ (z : Fin l) := B ⟨z.val,by have := z.isLt; omega⟩
  let A (z : Fin k) := B ⟨l+z.val,by have := z.isLt; omega⟩
  let C (z : Fin k) := B ⟨l+k+1+z.val,by have := z.isLt; omega⟩
  let C₀ (z : Fin r) := B ⟨l+2*k+1+z.val,by have := z.isLt; omega⟩
  refine ⟨A₀,A,C,C₀,?_,?_,fun z i j h ↦ h _,fun z i j h ↦ h _⟩
  · funext i
    refine Fin.addCases ?_ ?_ i
    · intro z
      refine Fin.addCases ?_ ?_ z
      · intro p
        simp only [Fin.append_left,A₀]
        congr 1
      · intro p
        simp only [Fin.append_left,Fin.append_right,A]
        congr 1
    · intro z
      refine Fin.cases ?_ ?_ z
      · simp [growingDensitySignWindowMiddle]
      · intro p
        refine Fin.addCases ?_ ?_ p
        · intro b
          simp only [Fin.append_right,Fin.cons_succ,Fin.append_left,C]
          congr 1
          apply Fin.ext
          simp only [Fin.val_natAdd,Fin.val_succ,Fin.val_castAdd]
          omega
        · intro b
          simp only [Fin.append_right,Fin.cons_succ,C₀]
          congr 1
          apply Fin.ext
          simp only [Fin.val_natAdd,Fin.val_succ]
          omega
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro z
      simp only [Fin.append_left,A,growingDensityPaddedSignWindowIndex]
      congr 1
    · intro z
      refine Fin.cases ?_ ?_ z
      · simp only [Fin.append_right,Fin.cons_zero,growingDensitySignWindowMiddle,growingDensityPaddedSignWindowIndex]
        congr 1
      · intro b
        simp only [Fin.append_right,Fin.cons_succ,C,growingDensityPaddedSignWindowIndex]
        congr 1
        apply Fin.ext
        simp only [Fin.val_natAdd,Fin.val_succ]
        omega

theorem growingDensityPinnedTransverseSignFactors_nonneg {W m : ℕ} (r : Fin (m+2))
    (q D : ℝ) (hq : 0≤q) (hq' : q≤1) (hD : 0≤D) (y : Fin (m+1) → ℝ)
    (hy : ∀ e,|y e|≤D) (x : KernelFullTable (m+1)) :
    (∀ i,0≤growingDensityPinnedTransverseStart W r q y x i) ∧
      (∀ i,0≤growingDensityPinnedTransverseEnd W r q y x i) ∧
      (∀ a i j,0≤growingDensityPinnedTransverseInteriorTransfer W r q y x a i j) := by
  let A := growingDensityPinnedTableCapacity W r x.1
  have hRow (s : Fin (m+1) → Fin 2) (i : Fin (m+2)) :
      0≤growingDensityPinnedFixedSignRowFactor W r true A q y (kernelPathSignEquiv (m+1) s) i :=
    (by positivity : 0≤Real.exp (-3*D)/3).trans
      (growingDensityPinnedFixedSignRowFactor_bounds W r true A q D hq hq' hD y hy _ i).1
  refine ⟨fun i ↦ ?_,fun i ↦ ?_,fun a i j ↦ ?_⟩
  · let s : Fin (m+1) → Fin 2 := fun _ ↦ i
    have h : growingDensityPinnedTransverseStart W r q y x (s 0) =
        growingDensityPinnedFixedSignMarkFactor W r (kernelPathSignEquiv (m+1) s) x 0 *
          growingDensityPinnedFixedSignRowFactor W r true A q y (kernelPathSignEquiv (m+1) s) 0 := by
      unfold growingDensityPinnedTransverseStart growingDensityPinnedFixedSignMarkFactor
        growingDensityPinnedFixedSignRowFactor
      rw [kernelPathStart_slots,openPathIncidentLog_start,
        show (0:Fin (m+2))=(0:Fin (m+1)).castSucc from rfl,openPathIncidentLog_castSucc,
        kernelPathSignEquiv_apply_val]
    change 0≤growingDensityPinnedTransverseStart W r q y x (s 0)
    rw [h]
    exact mul_nonneg (by unfold growingDensityPinnedFixedSignMarkFactor; positivity) (hRow s 0)
  · let s : Fin (m+1) → Fin 2 := fun _ ↦ i
    have h : growingDensityPinnedTransverseEnd W r q y x (s (Fin.last m)) =
        growingDensityPinnedFixedSignRowFactor W r true A q y (kernelPathSignEquiv (m+1) s) (Fin.last (m+1)) := by
      unfold growingDensityPinnedTransverseEnd growingDensityPinnedFixedSignRowFactor
      rw [kernelPathEnd_slots,openPathIncidentLog_end,← Fin.succ_last,openPathIncidentLog_succ]
    change 0≤growingDensityPinnedTransverseEnd W r q y x (s (Fin.last m))
    rw [h]
    exact hRow s _
  · let s (z : Fin (m+1)) := if z=a.castSucc then i else j
    have hNe : a.succ≠a.castSucc := by simp [Fin.ext_iff]
    rw [show i=s a.castSucc by simp [s],show j=s a.succ by simp [s,hNe],
      growingDensityPinnedTransverseInteriorTransfer_eq_local]
    exact mul_nonneg (by unfold growingDensityPinnedFixedSignMarkFactor; positivity) (hRow s _)

end NHBandPoisson
