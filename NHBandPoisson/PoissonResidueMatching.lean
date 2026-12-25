module

public import NHBandPoisson.PoissonResidueMean
public import NHBandPoisson.PoissonWindowCountLimit

/-! Section 7.3, Step 7. Separated path eigenvalues inside a slightly
smaller disk have distinct matches in the original disk, except for the
misses controlled by the area integral. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem card_le_diskCount_of_separated_matches {I J : Type*} [Fintype I]
    (X : I→ℂ) (Y : J→ℂ) (S : Finset J) {u : ℂ} {r ρ : ℝ}
    (hInside : ∀ j∈S,Y j∈ball u (r-ρ))
    (hSep : ∀ j∈S,∀ k∈S,j≠k → 2*ρ≤dist (Y j) (Y k))
    (hMatch : ∀ j∈S,∃ i,dist (X i) (Y j)<ρ) :
    S.card≤finitePointWindowCount X (ball u r) := by
  classical
  let T := Finset.univ.filter fun i ↦ X i∈ball u r
  have hT (j : S) : ∃ i : T,dist (X i) (Y j)<ρ := by
    obtain ⟨i,hi⟩ := hMatch j j.property
    have h := mem_ball.mp (hInside j j.property)
    have hxu : X i∈ball u r := mem_ball.mpr ((dist_triangle (X i) (Y j) u).trans_lt (by linarith))
    exact ⟨⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxu⟩⟩,hi⟩
  choose f hf using hT
  apply Finset.card_le_card_of_injective (f:=f)
  intro j k hjk
  by_contra h
  have hlow := hSep j j.property k k.property (fun he ↦ h (Subtype.ext he))
  have hj := hf j
  rw [hjk,dist_comm] at hj
  linarith [dist_triangle (Y j) (X (f k)) (Y k),hf k]

/-- A point with enough mark mass on core sites passing the derivative test. -/
def PoissonGoodRoot {W l : ℕ} (Q : BandMatrix W l) (core : Finset (Site W l))
    (w : ℂ) (c : ℝ) : Prop :=
  Q.charpoly.Separable ∧ (∀ i∈core,(principalMinor (shiftedBandMatrix Q w) i).det≠0) ∧
    c≤∑ i,poissonOpenMark Q w i ∧ ∃ good : Finset (Site W l),good⊆core ∧
      (∑ i,poissonOpenMark Q w i)/2≤∑ i ∈ good,poissonOpenMark Q w i ∧
      ∀ i∈good,c*W≤(Real.sqrt (poissonOpenMark Q w i))⁻¹

theorem unfolded_root_of_shift {W l : ℕ} {Q : BandMatrix W l} {w z v : ℂ}
    {t : ℝ} (ht : 0<t) (hQ : Q.charpoly.IsRoot (w+v/t)) :
    ∃ k,(t:ℂ)*(orderedEigenvalues Q k-z)=(t:ℂ)*(w-z)+v := by
  obtain ⟨k,hk⟩ := (mem_roots_iff_exists_orderedEigenvalues Q _).mp
    ((Polynomial.mem_roots Q.charpoly_monic.ne_zero).mpr hQ)
  refine ⟨k,?_⟩
  rw [hk]
  have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp
  ring

namespace OpenPathPartition

variable {W L : ℕ}

theorem poissonCoreMiss_of_no_match (P : OpenPathPartition L)
    (core : ∀ j : P.Leaf,Finset (Site W (P.leafLength j))) (X : BandMatrix W L)
    {z : ℂ} {t R ρ c : ℝ} (ht : 0<t) (hρ' : ρ≤1)
    (j : P.LeafEigenvalue W)
    (hGood : PoissonGoodRoot (P.leafMatrix (cutPeriodicWrap X) j.1) (core j.1)
      (orderedEigenvalues (P.leafMatrix (cutPeriodicWrap X) j.1) j.2) c)
    (hR : ‖P.unfoldedRingLeafEigenvalues t z X j‖≤R)
    (hAlone : ∀ k : P.LeafEigenvalue W,k.1=j.1 →
      ‖P.unfoldedRingLeafEigenvalues t z X k‖<R+1 → k=j)
    (hNo : ¬∃ i,dist ((t:ℂ)*(orderedEigenvalues X i-z)) (P.unfoldedRingLeafEigenvalues t z X j)<ρ) :
    PoissonCoreMiss X (P.leafMatrix (cutPeriodicWrap X) j.1) (core j.1) z t R ρ c W := by
  let Q := P.leafMatrix (cutPeriodicWrap X) j.1
  let w := orderedEigenvalues Q j.2
  let Y := P.unfoldedRingLeafEigenvalues t z X
  obtain ⟨hq,hm,hg,hg'⟩ := hGood
  refine ⟨w,hR,hq,orderedEigenvalues_isRoot Q j.2,hm,?_,?_,hg,hg'⟩
  · intro v hv hv'
    obtain ⟨k,hk⟩ := unfolded_root_of_shift (z:=z) ht hv'
    apply hNo
    refine ⟨k,?_⟩
    change dist _ ((t:ℂ)*(w-z))<ρ
    rw [hk,dist_eq_norm,add_sub_cancel_left]
    exact hv
  · intro v hv₀ hv hv'
    obtain ⟨k,hk⟩ := unfolded_root_of_shift (z:=z) ht hv'
    let i : P.LeafEigenvalue W := ⟨j.1,k⟩
    have he : Y i=Y j+v := hk
    have hi : ‖Y i‖<R+1 := by
      rw [he]
      exact (norm_add_le _ _).trans_lt (add_lt_add_of_le_of_lt hR (hv.trans_le hρ'))
    rw [hAlone i rfl hi] at he
    exact (norm_pos_iff.mp hv₀) (by simpa only [left_eq_add] using he)

set_option maxHeartbeats 1500000 in
theorem poisson_separated_good_count_le (P : OpenPathPartition L)
    (core : ∀ j : P.Leaf,Finset (Site W (P.leafLength j))) (X : BandMatrix W L)
    {z u : ℂ} {t R ρ c r : ℝ} (hW : 0<W) (ht : 0<t) (hρ : 0<ρ) (hρ' : ρ≤1) (hc : 0<c)
    (S : Finset (P.LeafEigenvalue W))
    (hGood : ∀ j∈S,PoissonGoodRoot (P.leafMatrix (cutPeriodicWrap X) j.1) (core j.1)
      (orderedEigenvalues (P.leafMatrix (cutPeriodicWrap X) j.1) j.2) c)
    (hR : ∀ j∈S,‖P.unfoldedRingLeafEigenvalues t z X j‖≤R)
    (hAlone : ∀ j∈S,∀ k : P.LeafEigenvalue W,k.1=j.1 →
      ‖P.unfoldedRingLeafEigenvalues t z X k‖<R+1 → k=j)
    (hInside : ∀ j∈S,P.unfoldedRingLeafEigenvalues t z X j∈ball u (r-ρ))
    (hSep : ∀ j∈S,∀ k∈S,j≠k → 2*ρ≤dist (P.unfoldedRingLeafEigenvalues t z X j)
      (P.unfoldedRingLeafEigenvalues t z X k)) :
    (S.card:ℝ≥0∞)≤(finitePointWindowCount (fun i ↦ (t:ℂ)*(orderedEigenvalues X i-z)) (ball u r):ℝ≥0∞)+
      P.poissonMissBound core z t R ρ c X := by
  classical
  let Y := P.unfoldedRingLeafEigenvalues t z X
  let x i := (t:ℂ)*(orderedEigenvalues X i-z)
  let p (j : P.LeafEigenvalue W) := ∃ i,dist (x i) (Y j)<ρ
  let M := S.filter (fun j ↦ ¬p j)
  have hM : (M.card:ℝ≥0∞)≤P.poissonMissBound core z t R ρ c X := by
    have hinj : Set.InjOn Sigma.fst (M:Set (P.LeafEigenvalue W)) := by
      intro j hj k hk he
      exact hAlone k (Finset.mem_filter.mp hk).1 j he
        ((hR j (Finset.mem_filter.mp hj).1).trans_lt (lt_add_one _))
    rw [← Finset.card_image_of_injOn hinj]
    apply P.card_misses_le_poissonMissBound core X hW ht hρ hρ' hc
    intro l hl
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨hj,hNo⟩ := Finset.mem_filter.mp hj
    exact P.poissonCoreMiss_of_no_match core X ht hρ' j (hGood j hj) (hR j hj) (hAlone j hj) hNo
  have hcard := card_le_diskCount_of_separated_matches x Y (S.filter p)
    (fun j hj ↦ hInside j (Finset.mem_filter.mp hj).1)
    (fun j hj k hk ↦ hSep j (Finset.mem_filter.mp hj).1 k (Finset.mem_filter.mp hk).1)
    (fun j hj ↦ (Finset.mem_filter.mp hj).2)
  rw [← Finset.card_filter_add_card_filter_not (s:=S) p,Nat.cast_add]
  exact add_le_add (Nat.cast_le.mpr hcard) hM

end OpenPathPartition

end NHBandPoisson
