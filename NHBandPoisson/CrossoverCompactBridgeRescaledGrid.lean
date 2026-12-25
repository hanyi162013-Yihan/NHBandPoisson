module

public import NHBandPoisson.CrossoverCompactBridgePrefixGridDisplacement

/-! A retained observation grid augmented by the prefix endpoint is
a full grid in the prefix's own time coordinate. -/

@[expose] public noncomputable section

namespace NHBandPoisson

def crossoverCompactRescaledPrefixGrid {r : ℕ} (θ : unitInterval) (hθ : 0<(θ:ℝ))
    (v : Fin (r+1)→unitInterval) (hv : ∀ i,v i≤θ) : Fin (r+2)→unitInterval :=
  Fin.snoc (fun i ↦ crossoverCompactPrefixGridTime θ (v i) hθ (hv i)) 1

theorem monotone_crossoverCompactRescaledPrefixGrid {r : ℕ} (θ : unitInterval) (hθ : 0<(θ:ℝ))
    (v : Fin (r+1)→unitInterval) (hv : ∀ i,v i≤θ) (hm : Monotone v) :
    Monotone (crossoverCompactRescaledPrefixGrid θ hθ v hv) := by
  intro i j
  refine Fin.lastCases ?_ (fun j ↦ ?_) j
  · intro _
    rw [crossoverCompactRescaledPrefixGrid,Fin.snoc_last]
    exact (crossoverCompactRescaledPrefixGrid θ hθ v hv i).property.2
  · refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · intro hij
      have h := j.isLt
      change r+1≤j.val at hij
      omega
    · intro hij
      simp only [crossoverCompactRescaledPrefixGrid,Fin.snoc_castSucc]
      change (v i:ℝ)/(θ:ℝ)≤(v j:ℝ)/(θ:ℝ)
      exact div_le_div_of_nonneg_right (hm (show i≤j from hij)) hθ.le

theorem crossoverCompactRescaledPrefixGrid_zero {r : ℕ} (θ : unitInterval) (hθ : 0<(θ:ℝ))
    (v : Fin (r+1)→unitInterval) (hv : ∀ i,v i≤θ) (h₀ : v 0=0) :
    crossoverCompactRescaledPrefixGrid θ hθ v hv 0=0 := by
  rw [show (0:Fin (r+2))=(0:Fin (r+1)).castSucc from Fin.ext rfl,
    crossoverCompactRescaledPrefixGrid,Fin.snoc_castSucc]
  apply Subtype.ext
  change (v 0:ℝ)/(θ:ℝ)=0
  rw [h₀]
  exact zero_div _

theorem crossoverCompactRescaledPrefixGrid_last {r : ℕ} (θ : unitInterval) (hθ : 0<(θ:ℝ))
    (v : Fin (r+1)→unitInterval) (hv : ∀ i,v i≤θ) :
    crossoverCompactRescaledPrefixGrid θ hθ v hv (Fin.last (r+1))=1 :=
  Fin.snoc_last _ _

theorem crossoverCompactRescaledPrefixGrid_projection {G : Type*} [Group G] {L r : ℕ}
    (θ : unitInterval) (hθ : 0<(θ:ℝ)) (v : Fin (r+1)→unitInterval) (hv : ∀ i,v i≤θ)
    (x : Fin L→G) (i : Fin (r+1)) :
    let m := crossoverBlockGridIndex L 1 θ
    let hm : m≤L := by simpa only [Nat.mul_one] using mul_crossoverBlockGridIndex_le L 1 θ
    crossoverCompactFreeHeatGrid (crossoverCompactRescaledPrefixGrid θ hθ v hv)
      (x ∘ Fin.castLE hm) i.castSucc=crossoverCompactRetainedHeatGrid θ hθ v hv x i := by
  intro m hm
  unfold crossoverCompactFreeHeatGrid crossoverCompactRetainedHeatGrid
  simp only [crossoverCompactRescaledPrefixGrid,Fin.snoc_castSucc]
  rfl

end NHBandPoisson
