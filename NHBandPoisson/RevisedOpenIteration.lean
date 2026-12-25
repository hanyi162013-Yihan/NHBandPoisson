module

public import NHBandPoisson.RevisedOpenClosure

/-! Iteration of (B.5). For an interior set the exterior cost is paid
by the next layer. The affine barrier gives a geometric remainder at
the terminal scale, uniformly in the number of vertices. -/

@[expose] public noncomputable section

open Finset

namespace NHBandPoisson.RevisedOpen

variable {I : Type*} [Fintype I] [DecidableEq I] {W : ℕ}
    {P : I → I → Prop} [DecidableRel P] {D S : Finset I}
    {C ε : ℝ} {e : I → ℝ}

theorem Thin.terminal (h : Thin P D S) (he : ∀ i,e i≤W) :
    boundaryCost P W D S e≤2*W := by
  have h₁ : (∑ p∈edgeBoundary P S,e p.2)≤((edgeBoundary P S).card:ℝ)*W :=
    (sum_le_sum fun _ _ ↦ he _).trans_eq (by simp)
  have h₂ : ((edgeBoundary P S).card:ℝ)+((S∩D).card:ℝ)≤2 := by
    unfold Thin at h
    exact_mod_cast h
  unfold boundaryCost
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) W)]

theorem Thin.interior (h : Thin P D S) (hd : Disjoint S D) (he : ∀ i,0≤e i)
    (hε : 0<ε) (hε' : ε≤1) :
    boundaryCost P W D S (capped W ε e) ≤
      2/ε*((∑ i∈grow P S,e i)-(∑ i∈S,e i)) := by
  let X := (∑ i∈grow P S,e i)-(∑ i∈S,e i)
  have hz : 0≤X := sub_nonneg.mpr (sum_le_sum_of_subset_of_nonneg grow_subset (fun _ _ _ ↦ he _))
  have hx (p : I × I) (hp : p∈edgeBoundary P S) : capped W ε e p.2 ≤ X/ε := by
    have hs : p.2∉S := (mem_edgeBoundary.mp hp).2.1
    have hi : insert p.2 S⊆grow P S := insert_subset (mem_union_right _ (mem_image_of_mem _ hp)) grow_subset
    have hu := sum_le_sum_of_subset_of_nonneg (f:=e) hi (fun _ _ _ ↦ he _)
    rw [sum_insert hs] at hu
    have hb : e p.2≤X := le_sub_iff_add_le.mpr hu
    rw [le_div_iff₀ hε,capped]
    split
    · exact (mul_le_of_le_one_right (he _) hε').trans hb
    next hh =>
      rw [mul_comm]
      exact (not_le.mp hh).le.trans hb
  rw [boundaryCost,disjoint_iff_inter_eq_empty.mp hd,card_empty,Nat.cast_zero,zero_mul,add_zero]
  refine (sum_le_sum hx).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have ht : ((edgeBoundary P S).card:ℝ)≤2 := by
    exact_mod_cast ((Nat.le_add_right _ _).trans h : (edgeBoundary P S).card≤2)
  exact (mul_le_mul_of_nonneg_right ht (by positivity : 0≤X/ε)).trans_eq (by unfold X; ring)

def contraction (C ε : ℝ) := costFactor C*(2/ε)
def decay (C ε : ℝ) := contraction C ε/(1+contraction C ε)
def energyConstant (C ε : ℝ) := costFactor C*(2+2*contraction C ε)

theorem contraction_pos (hC : 0≤C) (hε : 0<ε) : 0<contraction C ε := by
  unfold contraction costFactor
  positivity

theorem decay_unit (hC : 0≤C) (hε : 0<ε) : 0<decay C ε ∧ decay C ε<1 := by
  have hc := contraction_pos hC hε
  exact ⟨div_pos hc (by positivity),(div_lt_one (by positivity)).mpr (by linarith)⟩

theorem Controlled.iterate (h : Controlled P W D C ε e) (hc : Chain P D)
    (he : ∀ i,0≤e i) (hε : 0<ε) (hε' : ε≤1) (hC : 0≤C)
    (hw : costFactor C*Real.log (2*(W:ℝ)) ≤ ε*W) (hl : 0≤Real.log (2*(W:ℝ)))
    (hs : S.Nonempty) (ht : Thin P D S) (d : I → ℕ) (hd : ∀ i∈D,d i=0)
    (hd' : ∀ i j,P i j → d i≤d j+1) (m : ℕ) (hm : ∀ i∈S,m≤d i) :
    let K := costFactor C
    let a := contraction C ε
    (∑ i∈S,e i) ≤ K*(((S.card:ℝ)+2*a)*Real.log (2*(W:ℝ))+decay C ε^m*(2*W)) := by
  intro K a
  have hK : 0≤K := by unfold K costFactor; positivity
  have ha : 0<a := contraction_pos hC hε
  induction m generalizing S with
  | zero =>
    refine (h.all_sets hc he hε' hC hw hs).trans (mul_le_mul_of_nonneg_left ?_ hK)
    rw [pow_zero,one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hl)
      (ht.terminal fun i ↦ (capped_unit he hε' i).2)
  | succ m ih =>
    have hD : Disjoint S D := disjoint_left.mpr fun i hi hi' ↦ by
      have := hm i hi
      rw [hd i hi'] at this
      omega
    have hm' (i : I) (hi : i∈grow P S) : m≤d i := by
      rcases mem_union.mp hi with hi | hi
      · exact Nat.le_of_succ_le (hm i hi)
      obtain ⟨⟨u,v⟩,hu,hv⟩ := mem_image.mp hi
      obtain ⟨hu,_,hP⟩ := mem_edgeBoundary.mp hu
      change v=i at hv
      subst v
      exact Nat.le_of_succ_le_succ ((hm u hu).trans (hd' _ _ hP))
    have hsum := ih (hs.mono grow_subset) (ht.expand hc) hm'
    have hcard : ((grow P S).card:ℝ)≤S.card+2 := by exact_mod_cast ht.card_grow
    let Y := ∑ i∈S,e i
    let Z := ∑ i∈grow P S,e i
    let L := Real.log (2*(W:ℝ))
    have hstep : Y ≤ K*((S.card:ℝ)*L)+a*(Z-Y) := by
      refine (h.all_sets hc he hε' hC hw hs).trans ?_
      rw [mul_add]
      exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left
        (ht.interior hD he hε hε') hK).trans_eq (mul_assoc _ _ _).symm)
    have hZ : Z≤K*(((S.card:ℝ)+2+2*a)*L+decay C ε^m*(2*W)) := by
      refine hsum.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hK)
      exact mul_le_mul_of_nonneg_right (by linarith only [hcard]) hl
    have hdec : (1+a)*decay C ε=a := by
      change (1+a)*(a/(1+a))=a
      field_simp
    rw [pow_succ]
    change Y≤K*(((S.card:ℝ)+2*a)*L+decay C ε^m*decay C ε*(2*W))
    apply le_of_mul_le_mul_left _ (by positivity : 0<1+a)
    linear_combination hstep+a*hZ-2*K*decay C ε^m*W*hdec

end NHBandPoisson.RevisedOpen
