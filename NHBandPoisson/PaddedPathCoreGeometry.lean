module

public import NHBandPoisson.BoxIntervalTailGeometry

/-! A partition of the interior of a long path into cores of at most
one padding length, each lying inside a short path with two margins. -/

@[expose] public section

namespace NHBandPoisson

def paddedPathCoreCount (L M : ℕ) := L/M+1

def paddedPathCoreStart (M j : ℕ) := j*M-M

def paddedPathCoreStop (L M j : ℕ) := min L ((j+2)*M)

def paddedPathCoreLength (L M j : ℕ) := paddedPathCoreStop L M j-paddedPathCoreStart M j

def paddedPathCoreIndex (M : ℕ) {L : ℕ} (b : Fin L) : Fin (paddedPathCoreCount L M) :=
  ⟨b.val/M,by unfold paddedPathCoreCount; exact Nat.lt_succ_of_le (Nat.div_le_div_right b.isLt.le)⟩

theorem paddedPathCoreStop_le (L M j : ℕ) : paddedPathCoreStop L M j≤L := min_le_left _ _

theorem paddedPathCoreLength_le (L M j : ℕ) : paddedPathCoreLength L M j≤3*M := by
  have h : min L ((j+2)*M)≤j*M+2*M := by
    simpa only [Nat.add_mul] using min_le_right L ((j+2)*M)
  change min L ((j+2)*M)-(j*M-M)≤3*M
  omega

theorem paddedPathCoreLength_ge (L M : ℕ) (hM : M≤L) (j : Fin (paddedPathCoreCount L M)) :
    M≤paddedPathCoreLength L M j.val := by
  have hj : j.val≤L/M := by have := j.isLt; unfold paddedPathCoreCount at this; omega
  have hJ := (Nat.mul_le_mul_right M hj).trans (Nat.div_mul_le_self L M)
  have hStop : j.val*M≤paddedPathCoreStop L M j.val := by
    unfold paddedPathCoreStop
    exact le_min hJ (Nat.mul_le_mul_right _ (by omega))
  by_cases h₀ : j.val=0
  · simp [paddedPathCoreLength,paddedPathCoreStart,paddedPathCoreStop,h₀,hM]
    omega
  · have hjM : M≤j.val*M := by simpa using Nat.mul_le_mul_right M (show 1≤j.val by omega)
    unfold paddedPathCoreLength paddedPathCoreStart
    omega

theorem paddedPathCoreStart_add_length (L M : ℕ) (j : Fin (paddedPathCoreCount L M)) :
    paddedPathCoreStart M j.val+paddedPathCoreLength L M j.val=paddedPathCoreStop L M j.val := by
  have hj : j.val≤L/M := by have := j.isLt; unfold paddedPathCoreCount at this; omega
  have hJ := (Nat.mul_le_mul_right M hj).trans (Nat.div_mul_le_self L M)
  have hStop : j.val*M≤paddedPathCoreStop L M j.val :=
    le_min hJ (Nat.mul_le_mul_right _ (by omega))
  unfold paddedPathCoreLength paddedPathCoreStart
  omega

theorem paddedPathCoreIndex_padding {L M : ℕ} (hM : 0<M) (b : Fin L)
    (hL : M≤b.val) (hR : b.val+M < L) :
    paddedPathCoreStart M (paddedPathCoreIndex M b).val+M≤b.val ∧
      b.val+M < paddedPathCoreStop L M (paddedPathCoreIndex M b).val := by
  let j := b.val/M
  have hFloor : j*M≤b.val := Nat.div_mul_le_self b.val M
  have hNext : b.val < (j+1)*M := by
    have hmod := Nat.mod_lt b.val hM
    have h : j*M+b.val%M=b.val := by
      unfold j
      rw [mul_comm (b.val/M) M]
      exact Nat.div_add_mod b.val M
    rw [Nat.add_mul,one_mul]
    omega
  change j*M-M+M≤b.val ∧ b.val+M < min L ((j+2)*M)
  constructor
  · omega
  · have hh : b.val+M < (j+2)*M := by
      have he : (j+2)*M=(j+1)*M+M := by rw [show j+2=j+1+1 by omega,Nat.add_mul,one_mul]
      omega
    exact lt_min hR hh

theorem paddedPathCoreCount_mul_le {L M : ℕ} (hM : M≤L) :
    paddedPathCoreCount L M*(3*M)≤6*L := by
  have h := Nat.div_mul_le_self L M
  unfold paddedPathCoreCount
  rw [show (L/M+1)*(3*M)=3*((L/M)*M+M) by ring]
  omega

end NHBandPoisson
