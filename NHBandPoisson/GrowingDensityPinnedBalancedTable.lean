module

public import NHBandPoisson.GrowingDensityPinnedFluxWitness
public import NHBandPoisson.GrowingDensityTableBadBuffer
public import NHBandPoisson.KernelBalancedWitnessProbability

/-! The rounded flat table is feasible for any location of the missing label.
An interior pin still pays the polynomial multinomial cost of an interior row. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

variable {W n : ℕ}

def growingDensityPinnedBalancedWitness (W : ℕ) (q : ℝ) (r : Fin (n+1)) : KernelFullTable n :=
  let a := W-kernelBalancedLevel W q
  ⟨fun _ ↦ kernelBalancedLevel W q,
    growingDensityPathFluxTable (growingDensityPinnedAllocationCapacity a r) (fun _ ↦ a/3)⟩

theorem growingDensityPinnedBalancedWitness_capacity (W : ℕ) (q : ℝ) (r i : Fin (n+1)) :
    growingDensityPinnedTableCapacity W r (growingDensityPinnedBalancedWitness W q r).1 i =
      growingDensityPinnedAllocationCapacity (W-kernelBalancedLevel W q) r i := by
  by_cases h : i=r
  · subst i
    simp [growingDensityPinnedBalancedWitness,growingDensityPinnedTableCapacity,
      growingDensityPinnedAllocationCapacity,Nat.sub_right_comm]
  · simp [growingDensityPinnedBalancedWitness,growingDensityPinnedTableCapacity,
      growingDensityPinnedAllocationCapacity,h,Ne.symm h]

private theorem growingDensityPathFluxCell_const (b : ℕ) {i j : Fin (n+1)}
    (h : j∈kernelPathNeighbors i) : growingDensityPathFluxCell (fun _ ↦ b) i j=b :=
  let h' := growingDensityPathFluxCell_bounds (n:=n) (lower:=b) (upper:=b)
    (fun _ ↦ b) (fun _ ↦ ⟨le_rfl,le_rfl⟩) h
  le_antisymm h'.2 h'.1

private theorem growingDensityPathFluxCell_const_sum (b : ℕ) (i : Fin (n+1)) :
    (∑ j∈kernelPathNeighbors i,growingDensityPathFluxCell (fun _ ↦ b) i j) =
      (kernelPathNeighbors i).card*b := by
  rw [Finset.sum_congr rfl (fun j hj ↦ growingDensityPathFluxCell_const b hj)]
  simp

private theorem growingDensityPinnedBalancedWitness_capacity_ge {a : ℕ} (ha : 3≤a)
    (r i : Fin (n+1)) : 2*(a/3) ≤ growingDensityPinnedAllocationCapacity a r i := by
  unfold growingDensityPinnedAllocationCapacity
  split <;> omega

theorem growingDensityPinnedBalancedWitness_feasible (hW : 0<W) (q : ℝ) (hq : 0≤q) (hq' : q<1)
    (r : Fin (n+1)) (ha : 3≤W-kernelBalancedLevel W q) :
    growingDensityPinnedBalancedWitness W q r∈growingDensityPinnedFeasibleTables W r := by
  let a := W-kernelBalancedLevel W q
  let A := growingDensityPinnedAllocationCapacity a r
  let b := a/3
  let B := growingDensityPathFluxTable A (fun _ ↦ b)
  have hS (i : Fin (n+1)) :
      (∑ j∈kernelPathNeighbors i,growingDensityPathFluxCell (fun _ ↦ b) i j) ≤ A i := by
    rw [growingDensityPathFluxCell_const_sum]
    exact (Nat.mul_le_mul_right b (card_kernelPathNeighbors_le_two i)).trans
      (growingDensityPinnedBalancedWitness_capacity_ge ha r i)
  have hRow (i : Fin (n+1)) : (∑ j,B i j)=A i :=
    growingDensityPathFluxTable_rowMargin A (fun _ ↦ b) i (hS i)
  apply Finset.mem_sigma.mpr
  refine ⟨(mem_kernelAllForcedProfiles hW _).mpr fun _ ↦ kernelBalancedLevel_le hW hq hq',?_⟩
  apply (mem_canonicalSupportedTables _ _ OpenAdjacent _).mpr
  refine ⟨fun i ↦ ?_,fun j ↦ ?_,growingDensityPathFluxTable_supported A (fun _ ↦ b)⟩
  · rw [growingDensityPinnedBalancedWitness_capacity]
    exact hRow i
  · rw [growingDensityPinnedBalancedWitness_capacity]
    change (∑ i,B i j)=A j
    simp_rw [show ∀ i, B i j=B j i from fun i ↦ growingDensityPathFluxTable_comm A _ i j]
    exact hRow j

theorem growingDensityPinnedBalancedWitness_cell_lower (W : ℕ) (q : ℝ)
    (r i j : Fin (n+1)) (hij : OpenAdjacent i j) :
    (W-kernelBalancedLevel W q)/3-1 ≤ (growingDensityPinnedBalancedWitness W q r).2 i j := by
  let a := W-kernelBalancedLevel W q
  let A := growingDensityPinnedAllocationCapacity a r
  let b := a/3
  change b-1 ≤ growingDensityPathFluxTable A (fun _ ↦ b) i j
  rcases hij with h | h
  · subst j
    rw [growingDensityPathFluxTable,ite_eq_left rfl,growingDensityPathFluxCell_const_sum]
    have hb := Nat.mul_le_mul_right b (card_kernelPathNeighbors_le_two i)
    dsimp only [b,A,growingDensityPinnedAllocationCapacity] at *
    split_ifs <;> omega
  · have hne : i≠j := by rintro rfl; rcases h with h|h <;> omega
    have hj : j∈kernelPathNeighbors i := by simpa [kernelPathNeighbors] using h.symm
    rw [growingDensityPathFluxTable,ite_eq_right hne,growingDensityPathFluxCell_const b hj]
    exact Nat.sub_le _ _

theorem growingDensityPinnedBalancedWitness_cell_scaled_lower (hW : 0<W) {q δ : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hq' : q≤1-δ) (hlarge : 12≤δ*(W:ℝ))
    (r i j : Fin (n+1)) (hij : OpenAdjacent i j) :
    δ*(W:ℝ)/6 ≤ ((growingDensityPinnedBalancedWitness W q r).2 i j:ℝ) := by
  let a := W-kernelBalancedLevel W q
  let b := a/3
  have hA : δ*(W:ℝ) ≤ (a:ℝ) := kernelBalancedUnforced_ge hW hq hδ hq'
  have ha : 12≤a := by exact_mod_cast hlarge.trans hA
  have hb : 1≤b := by dsimp [b]; omega
  have hab : a≤3*b+2 := by dsimp [b]; omega
  have hab' : (a:ℝ)≤3*(b:ℝ)+2 := by exact_mod_cast hab
  have hB : ((b-1:ℕ):ℝ) ≤ ((growingDensityPinnedBalancedWitness W q r).2 i j:ℝ) := by
    exact_mod_cast growingDensityPinnedBalancedWitness_cell_lower W q r i j hij
  rw [Nat.cast_sub hb] at hB
  norm_num at hB
  linarith only [hB,hab',hA,hlarge]

private theorem card_kernelPathNeighbors_eq_two_of_interior (i : Fin (n+1))
    (h0 : i≠0) (hN : i≠Fin.last n) : (kernelPathNeighbors i).card=2 := by
  have hLeft : 0 < i.val :=
    Nat.pos_of_ne_zero (fun h ↦ h0 (Fin.ext (show i.val = (0 : Fin (n+1)).val from h)))
  have hRight : i.val < n :=
    lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun h ↦ hN (Fin.ext (show i.val = (Fin.last n).val from h)))
  let l : Fin (n+1) := ⟨i.val-1,by omega⟩
  let r : Fin (n+1) := ⟨i.val+1,by omega⟩
  have hl : l∈kernelPathNeighbors i := by
    simp only [kernelPathNeighbors,Finset.mem_filter,Finset.mem_univ,true_and]
    left
    change i.val-1+1=i.val
    omega
  have hr : r∈kernelPathNeighbors i := by simp [kernelPathNeighbors,r]
  have hne : l≠r := by intro h; have hh := congrArg Fin.val h; change i.val-1=i.val+1 at hh; omega
  have hSub : ({l,r} : Finset (Fin (n+1))) ⊆ kernelPathNeighbors i := by
    simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro hl hr
  have hCard := Finset.card_le_card hSub
  rw [Finset.card_pair hne] at hCard
  exact le_antisymm (card_kernelPathNeighbors_le_two i) hCard

private theorem growingDensityPinnedBalancedWitness_nominal_nearBalanced (W : ℕ) (q : ℝ)
    (r i : Fin (n+1)) (h0 : i≠0) (hN : i≠Fin.last n) (ha : 3≤W-kernelBalancedLevel W q)
    (j : Fin 3) :
    (pathNominalRow (growingDensityPinnedBalancedWitness W q r).2 i j:ℝ) ≤
      (growingDensityPinnedAllocationCapacity (W-kernelBalancedLevel W q) r i:ℝ)/3+2 := by
  let a := W-kernelBalancedLevel W q
  let A := growingDensityPinnedAllocationCapacity a r
  let b := a/3
  have hb : 3*b ≤ a := by dsimp only [b]; omega
  have ha' : a ≤ 3*b+2 := by dsimp only [b]; omega
  have hA := growingDensityPinnedBalancedWitness_capacity_ge ha r i
  have hAb : A i≤3*b+2 := (Nat.sub_le _ _).trans ha'
  have hAb' : (A i:ℝ)≤3*(b:ℝ)+2 := by exact_mod_cast hAb
  have hbA : 3*b≤A i+1 := by dsimp only [A,growingDensityPinnedAllocationCapacity]; split_ifs <;> omega
  have hbA' : 3*(b:ℝ)≤(A i:ℝ)+1 := by exact_mod_cast hbA
  unfold pathNominalRow
  split_ifs with hj
  · rcases pathNominalColumn_adjacent i j hj with h | h
    · change (growingDensityPathFluxTable A (fun _ ↦ b) i (pathNominalColumn i j):ℝ) ≤ _
      rw [← h,growingDensityPathFluxTable,ite_eq_left rfl,growingDensityPathFluxCell_const_sum,
        card_kernelPathNeighbors_eq_two_of_interior i h0 hN,Nat.cast_sub hA]
      push_cast
      linarith
    · have hne : i≠pathNominalColumn i j := by intro hh; rw [← hh] at h; rcases h with h|h <;> omega
      have hM : pathNominalColumn i j∈kernelPathNeighbors i := by
        simpa [kernelPathNeighbors] using h.symm
      change (growingDensityPathFluxTable A (fun _ ↦ b) i (pathNominalColumn i j):ℝ) ≤ _
      rw [growingDensityPathFluxTable,ite_eq_right hne,growingDensityPathFluxCell_const b hM]
      linarith
  · push_cast
    positivity

theorem growingDensityPinnedBalancedWitness_referenceWeight_lower (hW : 0<W)
    (q : ℝ) (hq : 0≤q) (hq' : q<1) (r : Fin (n+1)) (ha : 3≤W-kernelBalancedLevel W q) :
    (Real.exp (-11)/((W:ℝ)+1)^4)^(n+1)*(1/3:ℝ)^(W*2) ≤
      growingDensityPinnedTableReferenceWeight W r q (growingDensityPinnedBalancedWitness W q r) := by
  let L := kernelBalancedLevel W q
  let x := growingDensityPinnedBalancedWitness W q r
  let A := growingDensityPinnedAllocationCapacity (W-L) r
  let C (i : Fin (n+1)) := pathNominalRow x.2 i
  let p := Real.exp (-2)/((W:ℝ)+1)
  let d := Real.exp (-9)/((W:ℝ)+1)^3
  let e := (1/3:ℝ)^W
  let K := Finset.univ.filter (fun i : Fin (n+1) ↦ i=0 ∨ i=Fin.last n)
  let f (i : Fin (n+1)) : ℝ := if i∈K then e else 1
  have hx := growingDensityPinnedBalancedWitness_feasible hW q hq hq' r ha
  obtain ⟨hRows,_,hSupp⟩ := (mem_canonicalSupportedTables _ _ OpenAdjacent _).mp (Finset.mem_sigma.mp hx).2
  have hA (i : Fin (n+1)) : A i≤W := (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  have hc (i : Fin (n+1)) : (∑ j : Fin 3,C i j)=A i := by
    rw [sum_pathNominalRow x.2 i (hSupp i),hRows i,growingDensityPinnedBalancedWitness_capacity]
  have hp : p ≤ kernelPoissonWeight ((W:ℝ)*q) L := by
    refine le_trans ?_ (kernelPoissonWeight_floor_lower ((W:ℝ)*q) L (Nat.floor_le (by positivity))
      (Nat.lt_floor_add_one _).le)
    unfold p
    have hL : (L:ℝ) ≤ W := by exact_mod_cast (kernelBalancedLevel_le hW hq hq').trans (Nat.sub_le W 1)
    exact div_le_div₀ (Real.exp_pos _).le le_rfl (by positivity) (add_le_add hL le_rfl)
  have hd : 0≤d := by unfold d; positivity
  have hd1 : d≤1 := by
    unfold d
    apply (div_le_iff₀ (by positivity : (0:ℝ)<((W:ℝ)+1)^3)).mpr
    rw [one_mul]
    have h1 : (1:ℝ)≤(W:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg W)
    exact (Real.exp_le_one_iff.mpr (by norm_num)).trans (one_le_pow₀ h1)
  have hf (i : Fin (n+1)) : 0≤f i := by unfold f e; split <;> positivity
  have hD (i : Fin (n+1)) : d*f i≤kernelMultinomialWeight (A i) (C i) := by
    by_cases hi : i∈K
    · unfold f
      rw [ite_eq_left hi]
      calc
        _ ≤ e := mul_le_of_le_one_left (by unfold e; positivity) hd1
        _ ≤ (1/3:ℝ)^(A i) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (hA i)
        _ ≤ _ := kernelMultinomialWeight_ge_uniform_base _ _ (hc i)
    · unfold f
      rw [ite_eq_right hi,mul_one]
      have h0 : i≠0 := fun h ↦ hi (by simp [K,h])
      have hN : i≠Fin.last n := fun h ↦ hi (by simp [K,h])
      refine le_trans ?_ (kernelMultinomialWeight_nearBalanced_lower _ _ (hc i)
        (growingDensityPinnedBalancedWitness_nominal_nearBalanced W q r i h0 hN ha))
      unfold d
      have hAi : (A i:ℝ)≤W := by exact_mod_cast hA i
      exact div_le_div₀ (Real.exp_pos _).le le_rfl (by positivity)
        (pow_le_pow_left₀ (by positivity) (add_le_add hAi le_rfl) _)
  have hK : K.card≤2 := by
    have h : K ⊆ ({0,Fin.last n} : Finset (Fin (n+1))) := by
      intro i hi
      simpa [K] using hi
    exact (Finset.card_le_card h).trans ((Finset.card_insert_le 0 {Fin.last n}).trans_eq (by simp))
  have he : e^2≤∏ i,f i := by
    have hF : Finset.univ.filter (fun i ↦ i∈K)=K := by ext i; simp
    unfold f
    rw [← Finset.prod_filter,hF,Finset.prod_const]
    exact pow_le_pow_of_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) hK
  have hpd : p*d=Real.exp (-11)/((W:ℝ)+1)^4 := by
    unfold p d
    rw [div_mul_div_comm,← Real.exp_add]
    norm_num
    ring
  change _ ≤ ∏ i,kernelPoissonWeight ((W:ℝ)*q) L *
    kernelMultinomialWeight (growingDensityPinnedTableCapacity W r x.1 i) (C i)
  simp_rw [show ∀ i, growingDensityPinnedTableCapacity W r x.1 i=A i from
    growingDensityPinnedBalancedWitness_capacity W q r]
  calc
    _ = (p*d)^(n+1)*e^2 := by rw [hpd]; unfold e; rw [pow_mul]
    _ ≤ (p*d)^(n+1)*∏ i,f i := mul_le_mul_of_nonneg_left he (by unfold p d; positivity)
    _ = ∏ i : Fin (n+1),p*(d*f i) := by
      simp_rw [← mul_assoc,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow]
    _ ≤ _ := by
      apply Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (by unfold p; positivity) (mul_nonneg hd (hf i)))
      intro i _
      exact mul_le_mul hp (hD i) (mul_nonneg hd (hf i))
        ((by unfold p; positivity : 0≤p).trans hp)

end NHBandPoisson
