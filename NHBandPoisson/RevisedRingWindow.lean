module

public import NHBandPoisson.RevisedRingFirst
public import NHBandPoisson.RevisedRingProfile
public import NHBandPoisson.RevisedOpenCutoff

/-! Prove the local two-switch tests in the periodic case for the
twice-averaged cutoff. The width is measured in integer cell counts. -/

@[expose] public noncomputable section

open Finset
open NHBandPoisson.RevisedOpen
open scoped Fin.NatCast Fin.CommRing

namespace NHBandPoisson.RevisedRing

def switchCost (δ T : ℝ) := 100/δ^2*T

namespace Profile

variable {W n M : ℕ} [NeZero n] {f : Profile W n} {R : Fin n → ℝ}
  {δ T η : ℝ} {B : Table (Fin n)}

structure Window (f : Profile W n) (M : ℕ) (R : Fin n → ℝ) : Prop where
  cutoff : f.χ = RevisedOpen.cutoff Adjacent M f.m R
  width : f.u = outer M R

omit [NeZero n] in
theorem Window.cutoff_bounds (h : f.Window M R) (hM : 0 < M) (B : Table (Fin n)) :
    0 ≤ f.χ B ∧ f.χ B ≤ sharp Adjacent f.m (fun i ↦ f.u i + 1) B := by
  rw [h.cutoff,h.width]
  obtain ⟨hl,hu⟩ := cutoff_unit (P := Adjacent) (m := f.m) (R := R) hM B
  refine ⟨hl,?_⟩
  by_cases hb : RevisedOpen.cutoff Adjacent M f.m R B = 0
  · rw [hb]
    exact sharp_nonneg _ _ _ _
  · unfold sharp
    rw [ite_eq_left]
    · exact hu
    intro i j hij
    exact (cutoff_support hM hb i j hij).trans (by unfold outer; linarith)

omit [NeZero n] in
theorem Window.inner (h : f.Window M R) (hM : 0 < M)
    (hb : ∀ i j, Adjacent i j → |(B i j:ℝ)-f.m| ≤ R j) :
    f.χ B = 1 := by rw [h.cutoff]; exact cutoff_one hM hb

variable (hf : f.Typical δ T η)
include hf

theorem Typical.cell_margin (hW : 0 < W) (hs : T*η ≤ δ/48)
    (hsize : 2 ≤ (W:ℝ)*δ/4) (i : Fin n) : 2 ≤ f.m - f.u i := by
  have hw : 0 < (W:ℝ) := by exact_mod_cast hW
  have hb := mul_le_mul_of_nonneg_left hf.bulk hw.le
  have ht := mul_le_mul_of_nonneg_right hs hw.le
  unfold m
  linarith [hf.width i]

theorem Typical.first (hW : 0 < W) (hδ : 0 < δ) (hT : 1 ≤ T)
    (hs : T*η ≤ δ/48) (hsize : 2 ≤ (W:ℝ)*δ/4)
    (hb : ∀ i j, Adjacent i j → |(B i j:ℝ)-f.m| ≤ f.u j) (i : Fin n) :
    (ends i).FirstBound B (signedWeight f.μ f.b i) (markWeight f.S i) (switchCost δ T) η := by
  have hcell (s : Bool) :
      |(ends i).count B s - f.m| ≤ T*η*W :=
    (hb _ _ (ends_supported i s)).trans (hf.width _)
  have h₂ (s : Bool) : 2 ≤ (ends i).count B s := by
    have h₀ := (abs_le.mp (hb _ _ (ends_supported i s))).1
    unfold Endpoints.count
    linarith [hf.cell_margin hW hs hsize (ends i).col]
  have hμ (j) := (hf.masses j).le
  have h₀ (j) : f.μ j ≤ f.S j := by unfold S; linarith [hμ (j-1),hμ (j+1)]
  have h₁ : f.μ i ≤ f.S (i+1) := by
    rw [S,add_sub_cancel_right]
    linarith [hμ (i+1),hμ (i+1+1)]
  have h₃ : f.μ (i+1) ≤ f.S i := by unfold S; linarith [hμ (i-1),hμ i]
  have hh : (ends i).FirstBound B (signedWeight f.μ f.b i) (markWeight f.S i)
      (100/δ^2) (T*η) := regular_firstBound (by exact_mod_cast hW : 0 < (W:ℝ))
    hδ hf.radius hf.bulk hs (hμ _) (hμ _) (hf.S_pos _) (hf.S_pos _) (h₀ i) h₁ h₃ (h₀ _)
    (hf.flat i).2.1 (hf.flat (i+1)).2.2.1 (hf.flat i).2.2.2 (hf.flat (i+1)).2.2.2
    hcell h₂ rfl rfl rfl rfl
  refine ⟨fun s ↦ (hh.abs_le s).trans ?_,?_,hh.cells⟩
  · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hT)
      (mul_nonneg (hf.S_pos _).le ((ends i).count_nonneg _ _))
  · rw [switchCost, mul_assoc (100/δ^2) T η]
    exact hh.cancellation

theorem Typical.switches (hW : 0 < W) (hδ : 0 < δ) (hT : 1 ≤ T) (hη : 0 < η)
    (hs : T*η ≤ δ/48) (hsize : 2 ≤ (W:ℝ)*δ/4)
    (hcell : 1 ≤ η^2*((W:ℝ)*δ/4))
    (h : f.Window M R) (hM : 0 < M) (hwidth : 2/(M:ℝ) ≤ η) :
    f.Switches (switchCost δ T) η := by
  refine ⟨ends_supported,fun _ _ ↦ (hf.S_pos _).le, sharp_nonneg _ _ _,
    fun _ ↦ hη.le, ?_⟩
  intro i j _ _ B hb
  rw [h.cutoff] at hb
  have hB (a b) (hab : Adjacent a b) : |(B a b:ℝ)-f.m| ≤ f.u b := by
    rw [h.width]
    exact cutoff_augmented hM hb a b hab
  refine ⟨hf.first hW hδ hT hs hsize hB i,hf.first hW hδ hT hs hsize hB j,?_,?_⟩
  · have h₀ := hf.cell_margin hW hs hsize
    rw [h.width] at h₀
    rw [h.cutoff,h.width]
    exact RevisedOpen.cutoff_bounds hM (ends_supported i) (ends_supported j)
      hwidth hwidth (h₀ _) (h₀ _) hb
  · intro s _
    rw [← sq]
    have ht := (hB _ _ (ends_supported i s)).trans (hf.width _)
    exact hcell.trans (mul_le_mul_of_nonneg_left
      (typical_cell (by exact_mod_cast hW : 0 < (W:ℝ)) hδ hf.radius hf.bulk hs ht).1 (sq_nonneg _))

end Profile

end NHBandPoisson.RevisedRing
