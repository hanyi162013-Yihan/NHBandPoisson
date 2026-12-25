module

public import NHBandPoisson.PathPartitionDiskComparison

/-! A logarithmic collar makes the trace error smaller than any
prescribed inverse power of the number of scalar sites. -/

@[expose] public section

open MeasureTheory Metric
open scoped Matrix ENNReal

namespace NHBandPoisson

namespace OpenPathPartition

theorem cutCount_add_one_le_length {ℓ : ℕ} (P : OpenPathPartition ℓ)
    (hP : P.minimumLength 1) : P.cutCount+1≤ℓ := by
  induction P with
  | single => exact hP
  | @split L M P ih =>
    have hL : 1≤L := hP.1
    have hM := ih hP.2
    change P.cutCount+1+1≤L+M
    omega

theorem minimumLength_mono {ℓ k k' : ℕ} (P : OpenPathPartition ℓ) (hk : k≤k')
    (h : P.minimumLength k') : P.minimumLength k := by
  induction P with
  | single => exact hk.trans h
  | split L P ih => exact ⟨hk.trans h.1,ih h.2⟩

end OpenPathPartition

theorem cutDiskTraceError_mul_le_inv_power
    {W ℓ h j : ℕ} (hW : 0<W) (hJ : j≤ℓ) (hSize : 2*h+2*h≤ℓ) (hℓ : 0<ℓ)
    {R R₀ C c D : ℝ} (hR : 0≤R) (hR₀ : R≤R₀) (hc : 0<c) (hD : 0≤D)
    (hScale : (9/c)*(D+41)*(W:ℝ)*Real.log ((ℓ*W:ℕ):ℝ)≤(↑(h-1):ℝ)) :
    (j:ℝ≥0∞)*cutDiskTraceError W ℓ h R C c≤
      ENNReal.ofReal (5760*R₀*(max 1 C)^2*(((ℓ*W:ℕ):ℝ)^(-D))) := by
  let N := ((ℓ*W:ℕ):ℝ)
  have hN : 0<N := by unfold N; positivity
  have hWR : 0<(W:ℝ) := by exact_mod_cast hW
  have hWL : (W:ℝ)≤N := by
    unfold N
    exact_mod_cast (Nat.le_mul_of_pos_left W hℓ)
  have hj : (j:ℝ)≤N := by
    unfold N
    exact_mod_cast hJ.trans (Nat.le_mul_of_pos_right ℓ hW)
  have hNum : ((ℓ*W+(2*h+2*h)*W:ℕ):ℝ)≤2*N := by
    have hSites := Nat.mul_le_mul_right W hSize
    have h' : ℓ*W+(2*h+2*h)*W≤2*(ℓ*W) := by omega
    unfold N
    exact_mod_cast h'
  have hExp : Real.exp (-(c/9)*(↑(h-1):ℝ)/W)≤N^(-(D+41)) := by
    rw [Real.rpow_def_of_pos hN]
    apply Real.exp_le_exp.mpr
    have hScaled := mul_le_mul_of_nonneg_left hScale (show 0≤c/9 by positivity)
    rw [show (c/9)*((9/c)*(D+41)*(W:ℝ)*Real.log N)=(D+41)*(W:ℝ)*Real.log N by
      field_simp] at hScaled
    apply (div_le_iff₀ hWR).mpr
    calc
      -(c/9)*(↑(h-1):ℝ) ≤ -((D+41)*(W:ℝ)*Real.log N) := by linarith
      _ = Real.log N * (-(D+41))*(W:ℝ) := by ring
  have hCoeff : (j:ℝ)*(R*((ℓ*W+(2*h+2*h)*W:ℕ):ℝ)*
      (2880*(max 1 C)^2*(W:ℝ)^39))≤
      N*(R₀*(2*N)*(2880*(max 1 C)^2*N^39)) := by
    have hP : (W:ℝ)^39≤N^39 := pow_le_pow_left₀ hWR.le hWL _
    apply mul_le_mul hj _ (by positivity) hN.le
    have hR₀n : 0≤R₀ := hR.trans hR₀
    apply mul_le_mul (mul_le_mul hR₀ hNum (by positivity) hR₀n) _ (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left hP (by positivity)
  unfold cutDiskTraceError
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg j)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = ((j:ℝ)*(R*((ℓ*W+(2*h+2*h)*W:ℕ):ℝ)*(2880*(max 1 C)^2*(W:ℝ)^39)))*
        Real.exp (-(c/9)*(↑(h-1):ℝ)/W) := by ring
    _ ≤ (N*(R₀*(2*N)*(2880*(max 1 C)^2*N^39)))*N^(-(D+41)) :=
      mul_le_mul hCoeff hExp (by positivity) (by have := hR.trans hR₀; positivity)
    _ = (5760*R₀*(max 1 C)^2)*(N^41*N^(-(D+41))) := by ring
    _ = _ := by
      have hPower : N^41*N^(-(D+41))=N^(-D) := by
        rw [← Real.rpow_natCast N 41,← Real.rpow_add hN]
        congr 1
        push_cast
        ring
      rw [hPower]

/-- The count comparison for an ordered partition of the ring.
Each cut contributes one collar of length 4h before the cut
and its two halves after the cut. -/
theorem exists_ringPartition_count_comparison
    {δ D R₀ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hD : 0≤D) (hR₀ : 0<R₀) :
    ∃ a>0, ∃ b>0, ∀ {W m h : ℕ} (P : OpenPathPartition (m+3)),
      P.minimumLength (2*h) → 0<W → 0<h → 2*h+2*h<m+3 →
      a*(W:ℝ)*Real.log (((m+3)*W:ℕ):ℝ)≤(↑(h-1):ℝ) →
      ∀ U : SpectralCountRegion, U.factor≤R₀ → U.boundary⊆{w : ℂ | ‖w‖^2≤1-δ} →
      (∫⁻ A : BandMatrix W (m+3), ENNReal.ofReal
        |(eigenvalueCountIn A U.interior:ℝ)-(P.eigenvalueCount U.interior (cutPeriodicWrap A):ℝ)| ∂matrixLaw W (m+3))≤
        ((P.cutCount+1:ℕ):ℝ≥0∞)*cutCollarExpectedCount W h U.interior+
        ENNReal.ofReal (b*(((m+3)*W:ℕ):ℝ)^(-D)) := by
  obtain ⟨q,hq,hq',C,hC,c,hc,hDecay⟩ := exists_gaussianBoxBlockDecay_allWidths hδ hδ'
  refine ⟨(9/c)*(D+41),by positivity,5760*R₀*(max 1 C)^2,by positivity,?_⟩
  intro W m h P hP hW hh hr hScale U hR' hBoundary
  have hLow : P.minimumLength 1 := P.minimumLength_mono (by omega) hP
  have hLeaf : P.cutCount+1≤m+3 := P.cutCount_add_one_le_length hLow
  have hTrace := cutDiskTraceError_mul_le_inv_power (C := C) hW hLeaf hr.le (by omega : 0<m+3) U.factor_nonneg hR' hc hD hScale
  refine (lintegral_ringPartition_count_sub_le P hP hW hh hr U hq hq' hC hc.le
    hBoundary (hDecay W hW)).trans ?_
  unfold cutCountError
  rw [mul_add,add_comm]
  exact add_le_add le_rfl hTrace

/-- Disk case of Lemma 4.4 for an ordered partition of the ring.
Each cut contributes one collar of length 4h before the cut
and its two halves after the cut. -/
theorem exists_ringPartition_diskCount_comparison
    {δ D R₀ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hD : 0≤D) (hR₀ : 0<R₀) :
    ∃ a>0, ∃ b>0, ∀ {W m h : ℕ} (P : OpenPathPartition (m+3)),
      P.minimumLength (2*h) → 0<W → 0<h → 2*h+2*h<m+3 →
      a*(W:ℝ)*Real.log (((m+3)*W:ℕ):ℝ)≤(↑(h-1):ℝ) →
      ∀ (z : ℂ) (R : ℝ), 0≤R → R≤R₀ → sphere z R⊆{w : ℂ | ‖w‖^2≤1-δ} →
      (∫⁻ A : BandMatrix W (m+3), ENNReal.ofReal
        |(eigenvalueCountIn A (ball z R):ℝ)-(P.eigenvalueCount (ball z R) (cutPeriodicWrap A):ℝ)| ∂matrixLaw W (m+3))≤
        ((P.cutCount+1:ℕ):ℝ≥0∞)*cutCollarExpectedDiskCount W h z R+
        ENNReal.ofReal (b*(((m+3)*W:ℕ):ℝ)^(-D)) := by
  obtain ⟨a,ha,b,hb,hCompare⟩ := exists_ringPartition_count_comparison hδ hδ' hD hR₀
  refine ⟨a,ha,b,hb,?_⟩
  intro W m h P hP hW hh hr hScale z R hR hR' hCircle
  exact hCompare P hP hW hh hr hScale (SpectralCountRegion.disk z R hR) hR' hCircle

end NHBandPoisson
