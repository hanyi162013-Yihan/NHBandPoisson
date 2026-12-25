module

public import NHBandPoisson.PoissonNearCrossPairs

/-! A finite selection on the cut spectrum. Charge each rejected point
to a bad mark, a multiple hit on one path, or an ordered cross-path pair. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

open scoped Classical

variable {J : Type} [Fintype J] {I : J→Type} [∀ j,Fintype (I j)]

def poissonMultipleLoss (Y : (Σ j,I j)→ℂ) (R : ℝ) : ℝ≥0∞ :=
  ∑ j,ENNReal.ofReal (multipleHitCount (configurationDiskCount (fun i ↦ Y ⟨j,i⟩) 0 R))

def poissonBadLoss {D : Type} [Fintype D] (Y : D→ℂ) (R : ℝ) (good : D→Prop) : ℝ≥0∞ := by
  classical
  exact ∑ i,if ‖Y i‖<R ∧ ¬good i then 1 else 0

def poissonSharesPath (Y : (Σ j,I j)→ℂ) (R : ℝ) (i : Σ j,I j) : Prop :=
  ∃ k : Σ j,I j,k.1=i.1 ∧ ‖Y k‖<R ∧ k≠i

def poissonTouchesOther (Y : (Σ j,I j)→ℂ) (d : ℝ) (i : Σ j,I j) : Prop :=
  ∃ k : Σ j,I j,i.1≠k.1 ∧ dist (Y k) (Y i)<d

theorem poisson_shared_le_multiple (Y : (Σ j,I j)→ℂ) (R : ℝ) :
    ∑ i,(if ‖Y i‖<R ∧ poissonSharesPath Y R i then (1:ℝ≥0∞) else 0)≤
      poissonMultipleLoss Y R := by
  classical
  rw [Fintype.sum_sigma,poissonMultipleLoss]
  apply Finset.sum_le_sum
  intro j _
  let X (i : I j) := Y ⟨j,i⟩
  let V := Finset.univ.filter (fun i ↦ X i∈ball 0 R)
  have hv : configurationDiskCount X 0 R=(V.card:ℝ) :=
    configurationDiskCount_eq_finitePointWindowCount X 0 R
  change _≤ENNReal.ofReal (multipleHitCount (configurationDiskCount X 0 R))
  rw [hv]
  by_cases h : 2≤V.card
  · rw [multipleHitCount,ite_eq_left (by exact_mod_cast h : (2:ℝ)≤V.card),ENNReal.ofReal_natCast]
    unfold V
    rw [Finset.card_filter,Nat.cast_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs with hi hi'
    · simp
    · exact (hi' (mem_ball.mpr (by rw [dist_zero_right]; exact hi.1))).elim
    · exact bot_le
    · exact bot_le
  · refine le_trans (b:=0) (le_of_eq (Finset.sum_eq_zero ?_)) bot_le
    intro i _
    split_ifs with hi
    · obtain ⟨⟨k,l⟩,hk,hk',hne⟩ := hi.2
      change k=j at hk
      subst k
      have hne' : l≠i := by intro he; subst l; exact hne rfl
      have hiV : i∈V := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        mem_ball.mpr (by rw [dist_zero_right]; exact hi.1)⟩
      have hlV : l∈V := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        mem_ball.mpr (by rw [dist_zero_right]; exact hk')⟩
      have hsub : ({l,i}:Finset (I j))⊆V := by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact hlV
        · obtain rfl := Finset.mem_singleton.mp hk
          exact hiV
      exact (h (by simpa only [Finset.card_pair hne'] using Finset.card_le_card hsub)).elim
    · rfl

theorem poisson_touch_le_cross (Y : (Σ j,I j)→ℂ) (R d : ℝ) :
    ∑ i,(if ‖Y i‖<R ∧ poissonTouchesOther Y d i then (1:ℝ≥0∞) else 0)≤
      poissonCrossLoss Sigma.fst Y R d := by
  classical
  unfold poissonCrossLoss
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with hi
  · obtain ⟨k,hk,hd⟩ := hi.2
    refine le_trans ?_ (Finset.single_le_sum (f:=fun j ↦
      if i.1≠j.1 then poissonClosePair R d (Y i,Y j) else 0)
      (fun _ _ ↦ bot_le) (Finset.mem_univ k))
    simp [hk,poissonClosePair,hi.1,hd]
  · exact bot_le

set_option maxHeartbeats 1400000 in
theorem exists_poisson_retained_subset (Y : (Σ j,I j)→ℂ) (good : (Σ j,I j)→Prop)
    {u : ℂ} {K r ρ : ℝ} (hu : ‖u‖≤K) (hρ : 0<ρ) :
    ∃ S : Finset (Σ j,I j),
      ((∀ j∈S,good j) ∧ (∀ j∈S,‖Y j‖≤K+r) ∧
        (∀ j∈S,∀ k : Σ j,I j,k.1=j.1 → ‖Y k‖<K+r+1 → k=j) ∧
        (∀ j∈S,Y j∈ball u (r-ρ)) ∧
        (∀ j∈S,∀ k∈S,j≠k → 2*ρ≤dist (Y j) (Y k))) ∧
      ENNReal.ofReal (configurationDiskCount Y u (r-ρ))≤
        (S.card:ℝ≥0∞)+(poissonBadLoss Y (K+r) good+poissonMultipleLoss Y (K+r+1)+
          poissonCrossLoss Sigma.fst Y (K+r) (2*ρ)) := by
  classical
  let R := K+r
  let T (j : Σ j,I j) := Y j∈ball u (r-ρ) ∧ good j ∧ ¬poissonSharesPath Y (R+1) j ∧
    ¬poissonTouchesOther Y (2*ρ) j
  let S := Finset.univ.filter T
  have hIn (j : Σ j,I j) (hj : j∈S) : T j := (Finset.mem_filter.mp hj).2
  have hR (j : Σ j,I j) (hj : Y j∈ball u (r-ρ)) : ‖Y j‖<K+r := by
    rw [← dist_zero_right]
    exact (dist_triangle _ u _).trans_lt (by rw [dist_zero_right]; rw [mem_ball] at hj; linarith)
  have hAlone (j) (hj : j∈S) (k : Σ j,I j) (he : k.1=j.1) (hk : ‖Y k‖<K+r+1) : k=j := by
    by_contra h
    exact (hIn j hj).2.2.1 ⟨k,he,hk,h⟩
  refine ⟨S,⟨fun j hj ↦ (hIn j hj).2.1,fun j hj ↦ (hR j (hIn j hj).1).le,hAlone,
    fun j hj ↦ (hIn j hj).1,?_⟩,?_⟩
  · intro j hj k hk hne
    by_contra! h
    apply (hIn k hk).2.2.2
    refine ⟨j,?_,h⟩
    intro he
    exact hne (hAlone k hk j he.symm ((hR j (hIn j hj).1).trans (lt_add_one _)))
  · refine le_trans ?_ (add_le_add (le_refl (S.card:ℝ≥0∞))
      (add_le_add (add_le_add (le_refl (poissonBadLoss Y (K+r) good))
        (poisson_shared_le_multiple Y (K+r+1))) (poisson_touch_le_cross Y (K+r) (2*ρ))))
    rw [configurationDiskCount_eq_finitePointWindowCount,ENNReal.ofReal_natCast]
    unfold finitePointWindowCount S poissonBadLoss
    rw [Finset.card_filter,Finset.card_filter,Nat.cast_sum,Nat.cast_sum,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : Y i∈ball u (r-ρ)
    · have hiR := hR i hi
      have hiR' := hiR.trans (lt_add_one _)
      by_cases hg : good i
      · by_cases hm : poissonSharesPath Y (K+r+1) i
        · simp [hi,R,hiR,hiR',hm,hg]
        · by_cases hd : poissonTouchesOther Y (2*ρ) i <;> simp [hi,R,hiR,hiR',hm,hg,hd]
      · simp [hi,R,hiR,hiR',hg]
        exact le_add_right (le_add_right le_rfl)
    · simp [hi]

end NHBandPoisson
