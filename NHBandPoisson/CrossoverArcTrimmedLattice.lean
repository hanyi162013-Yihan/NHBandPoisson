module

public import NHBandPoisson.CrossoverArcStepMarks
public import NHBandPoisson.CrossoverArcMovingMarkedReadout

/-! Continuum cells for the trimmed restrictions and the exact
continuum representatives of the rotated closed lattice supports. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

def crossoverArcLatticeCut (L : ℕ) (S : Set ℝ) : Finset (Fin L) := by
  classical
  exact Finset.univ.filter (fun i ↦ (quadraticRingSiteTime i:ℝ)∈S)

@[simp] theorem mem_crossoverArcLatticeCut {L : ℕ} {S : Set ℝ} {i : Fin L} :
    i∈crossoverArcLatticeCut L S ↔ (quadraticRingSiteTime i:ℝ)∈S := by
  classical
  simp [crossoverArcLatticeCut]

theorem crossoverArcLatticeCut_mono (L : ℕ) {S R : Set ℝ} (h : S⊆R) :
    crossoverArcLatticeCut L S⊆crossoverArcLatticeCut L R :=
  fun _ hi ↦ mem_crossoverArcLatticeCut.mpr (h (mem_crossoverArcLatticeCut.mp hi))

theorem injective_crossoverArcMeshTime (n : ℕ) : Function.Injective (crossoverArcMeshTime n) := by
  intro i j h
  unfold crossoverArcMeshTime at h
  have he : (i:ℝ)=(j:ℝ) := by
    rwa [div_eq_div_iff (by positivity) (by positivity),mul_left_inj' (by positivity)] at h
  exact_mod_cast he

theorem quadraticRingSiteTime_eq_crossoverArcMeshTime {n : ℕ} (i : Fin (n+1)) :
    (quadraticRingSiteTime i:ℝ)=crossoverArcMeshTime n i.val := by
  change (i.val:ℝ)/((n+1:ℕ):ℝ)=(i.val:ℝ)/(n+1)
  rw [Nat.cast_succ]

theorem injective_quadraticRingSiteTime_real (n : ℕ) :
    Function.Injective (fun i : Fin (n+1) ↦ (quadraticRingSiteTime i:ℝ)) := by
  intro i j h
  simp only [quadraticRingSiteTime_eq_crossoverArcMeshTime] at h
  exact Fin.ext (injective_crossoverArcMeshTime n h)

theorem crossoverArcMarkedMeshDiscrepancy_stepMark_le_of_agree_off
    (n : ℕ) (S R : Set ℝ) (B : Finset ℝ) (hOff : ∀ t∉B,t∈S ↔ t∈R) :
    crossoverArcMarkedMeshDiscrepancy n (crossoverArcStepMark S) (crossoverArcStepMark R) ≤
      (B.card:ℝ)/(n+1:ℝ) := by
  classical
  apply crossoverArcMarkedMeshDiscrepancy_le_of_card n _ _
    (norm_crossoverArcStepMark_le_one _) (norm_crossoverArcStepMark_le_one _)
  apply Finset.card_le_card_of_injOn (crossoverArcMeshTime n) ?_
    (injective_crossoverArcMeshTime n).injOn
  intro j hj
  have hNe := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
  by_contra h
  have hEq := hOff _ h
  by_cases hS : crossoverArcMeshTime n j∈S
  · exact hNe (by simp [crossoverArcStepMark,hS,hEq.mp hS])
  · have hR : crossoverArcMeshTime n j∉R := fun hr ↦ hS (hEq.mpr hr)
    exact hNe (by simp [crossoverArcStepMark,hS,hR])

theorem tendsto_crossoverArcMarkedMeshDiscrepancy_stepMark_of_agree_off
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (S : ℕ→Set ℝ) (R : Set ℝ)
    (B : ℕ→Finset ℝ) {K : ℕ} (hCard : ∀ n,(B n).card≤K)
    (hOff : ∀ n t,t∉B n → (t∈S n ↔ t∈R)) :
    Tendsto (fun n ↦ crossoverArcMarkedMeshDiscrepancy (l n)
      (crossoverArcStepMark (S n)) (crossoverArcStepMark R)) atTop (𝓝 0) := by
  have hWidth : Tendsto (fun n ↦ (l n+1:ℝ)) atTop atTop := tendsto_atTop_mono
    (fun _ ↦ le_add_of_nonneg_right (by norm_num : 0≤(1:ℝ))) (tendsto_natCast_atTop_atTop.comp hl)
  refine squeeze_zero (g:=fun n ↦ (K:ℝ)/(l n+1:ℝ))
    (fun n ↦ by unfold crossoverArcMarkedMeshDiscrepancy; positivity)
    (fun n ↦ (crossoverArcMarkedMeshDiscrepancy_stepMark_le_of_agree_off
      (l n) (S n) R (B n) (hOff n)).trans ?_) ?_
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hCard n) (by positivity)
  · simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hWidth).const_mul (K:ℝ)

def crossoverArcPartitionInterval {q : ℕ} (j : Fin q) : Set ℝ :=
  Ico ((j.val:ℝ)/(q:ℝ)) (((j.val:ℝ)+1)/(q:ℝ))

theorem crossoverArcPartitionInterval_subset {q : ℕ} (j : Fin q) :
    crossoverArcPartitionInterval j⊆Ico (0:ℝ) 1 := by
  have hq : 0<(q:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hJ : (j.val:ℝ)+1≤q := by exact_mod_cast Nat.succ_le_of_lt j.isLt
  exact fun _ ht ↦ ⟨(by positivity : 0≤(j.val:ℝ)/q).trans ht.1,
    ht.2.trans_le ((div_le_one hq).mpr hJ)⟩

theorem existsUnique_mem_crossoverArcPartitionInterval {q : ℕ} (hq : 0<q)
    {t : ℝ} (ht : t∈Ico (0:ℝ) 1) : ∃! j : Fin q,t∈crossoverArcPartitionInterval j := by
  have hq' : 0<(q:ℝ) := by exact_mod_cast hq
  let j := ⌊t*(q:ℝ)⌋₊
  have htq : 0≤t*(q:ℝ) := mul_nonneg ht.1 hq'.le
  have hj : j<q := by
    have h : (j:ℝ)<(q:ℝ) := (Nat.floor_le htq).trans_lt (by
      simpa using mul_lt_mul_of_pos_right ht.2 hq')
    exact_mod_cast h
  refine ⟨⟨j,hj⟩,⟨(div_le_iff₀ hq').mpr (Nat.floor_le htq),
    (lt_div_iff₀ hq').mpr (Nat.lt_floor_add_one _)⟩,?_⟩
  intro i hi
  apply Fin.ext
  change i.val=j
  have hi₁ := (div_le_iff₀ hq').mp hi.1
  have hi₂ := (lt_div_iff₀ hq').mp hi.2
  have h₁ : i.val≤j := (Nat.le_floor_iff htq).mpr hi₁
  have h₂ : j < i.val+1 := (Nat.floor_lt htq).mpr (by exact_mod_cast hi₂)
  omega

theorem mem_crossoverArcPartitionInterval_iff_lattice {q L : ℕ} (hq : 0<q)
    (j : Fin q) (i : Fin L) : (quadraticRingSiteTime i:ℝ)∈crossoverArcPartitionInterval j ↔
      i∈crossoverArcLatticePartition L q j :=
  (mem_crossoverArcLatticePartition_iff_time hq j i).symm

def crossoverArcClosedExtraTimes {l q : ℕ} (hq : 0<q) (hqL : q≤l+1) (j : Fin q) : Finset ℝ :=
  ((crossoverArcRotateSet (crossoverArcLatticeStart hq hqL j)
    (crossoverArcDiscreteInterval l (crossoverArcReciprocalLength hq)))\
      crossoverArcLatticePartition (l+1) q j).image (fun i ↦ (quadraticRingSiteTime i:ℝ))

theorem card_crossoverArcClosedExtraTimes_le_one {l q : ℕ} (hq : 0<q) (hqL : q≤l+1) (j : Fin q) :
    (crossoverArcClosedExtraTimes hq hqL j).card≤1 :=
  Finset.card_image_le.trans (card_crossoverArcRotatedClosed_sdiff_partition_le_one hq hqL j)

theorem mem_crossoverArcClosedExtraTimes_iff {l q : ℕ} (hq : 0<q) (hqL : q≤l+1) (j : Fin q)
    (i : Fin (l+1)) :
    (quadraticRingSiteTime i:ℝ)∈crossoverArcClosedExtraTimes hq hqL j ↔
      i∈crossoverArcRotateSet (crossoverArcLatticeStart hq hqL j)
          (crossoverArcDiscreteInterval l (crossoverArcReciprocalLength hq)) ∧
        i∉crossoverArcLatticePartition (l+1) q j := by
  unfold crossoverArcClosedExtraTimes
  rw [Finset.mem_image]
  constructor
  · rintro ⟨u,hu,he⟩
    exact Finset.mem_sdiff.mp ((injective_quadraticRingSiteTime_real l he) ▸ hu)
  · intro hi
    exact ⟨i,Finset.mem_sdiff.mpr hi,rfl⟩

theorem mem_crossoverArcPartitionInterval_union_extra_iff {l q : ℕ} (hq : 0<q) (hqL : q≤l+1)
    (j : Fin q) (i : Fin (l+1)) :
    (quadraticRingSiteTime i:ℝ)∈crossoverArcPartitionInterval j ∪ ↑(crossoverArcClosedExtraTimes hq hqL j) ↔
      i∈crossoverArcRotateSet (crossoverArcLatticeStart hq hqL j)
        (crossoverArcDiscreteInterval l (crossoverArcReciprocalLength hq)) := by
  rw [mem_union,Finset.mem_coe,mem_crossoverArcPartitionInterval_iff_lattice hq,
    mem_crossoverArcClosedExtraTimes_iff]
  have hSub := crossoverArcLatticePartition_subset_rotated_closed hq hqL j
  exact ⟨fun h ↦ h.elim (fun hB ↦ hSub hB) And.left,fun h ↦
    if hB : i∈crossoverArcLatticePartition (l+1) q j then Or.inl hB else Or.inr ⟨h,hB⟩⟩

theorem crossoverArcPartitionInterval_bounds {q : ℕ} (j : Fin q) :
    0≤(j.val:ℝ)/q ∧ ((j.val:ℝ)+1)/q≤1 ∧
      ((j.val:ℝ)+1)/q-(j.val:ℝ)/q=1/(q:ℝ) := by
  have hq : 0<(q:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hJ : (j.val:ℝ)+1≤q := by exact_mod_cast Nat.succ_le_of_lt j.isLt
  refine ⟨by positivity,(div_le_one hq).mpr hJ,?_⟩
  rw [← sub_div]
  ring_nf

def crossoverArcPartitionMiddle {q : ℕ} (j : Fin q) (r : ℝ) : Set ℝ :=
  Ico ((j.val:ℝ)/q+r) (((j.val:ℝ)+1)/q-r)

def crossoverArcPartitionCore {q : ℕ} (j : Fin q) (r : ℝ) : Set ℝ :=
  Icc ((j.val:ℝ)/q+2*r) (((j.val:ℝ)+1)/q-2*r)

theorem crossoverArcPartitionMiddle_subset {q : ℕ} (j : Fin q) {r : ℝ} (hr : 0≤r) :
    crossoverArcPartitionMiddle j r⊆crossoverArcPartitionInterval j :=
  Ico_subset_Ico (le_add_of_nonneg_right hr) (sub_le_self _ hr)

theorem crossoverArcPartitionCore_subset_middle {q : ℕ} (j : Fin q) {r : ℝ} (hr : 0<r) :
    crossoverArcPartitionCore j r⊆crossoverArcPartitionMiddle j r := by
  intro t ht
  exact ⟨(by linarith : (j.val:ℝ)/q+r≤(j.val:ℝ)/q+2*r).trans ht.1,
    ht.2.trans_lt (by linarith)⟩

theorem frontier_crossoverArcPartitionInterval_countable {q : ℕ} (j : Fin q) :
    (frontier (crossoverArcPartitionInterval j)).Countable := by
  have h := (crossoverArcPartitionInterval_bounds j).2.2
  have hq : 0<(q:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hlt : (j.val:ℝ)/q<((j.val:ℝ)+1)/q := sub_pos.mp (h.symm ▸ one_div_pos.mpr hq)
  rw [crossoverArcPartitionInterval,frontier_Ico hlt]
  exact ((finite_singleton _).insert _).countable

theorem frontier_crossoverArcPartitionMiddle_countable {q : ℕ} (j : Fin q) {r : ℝ}
    (hr : 0<r) (hFit : 4*r<1/(q:ℝ)) :
    (frontier (crossoverArcPartitionMiddle j r)).Countable := by
  have hd := (crossoverArcPartitionInterval_bounds j).2.2
  rw [crossoverArcPartitionMiddle,frontier_Ico (by linarith only [hd,hr,hFit])]
  exact ((finite_singleton _).insert _).countable

theorem frontier_crossoverArcPartitionCore_countable {q : ℕ} (j : Fin q) {r : ℝ}
    (hFit : 4*r<1/(q:ℝ)) :
    (frontier (crossoverArcPartitionCore j r)).Countable := by
  have hd := (crossoverArcPartitionInterval_bounds j).2.2
  rw [crossoverArcPartitionCore,frontier_Icc (by linarith only [hd,hFit])]
  exact ((finite_singleton _).insert _).countable

theorem crossoverArcPartitionCore_nonempty {q : ℕ} (j : Fin q) {r : ℝ}
    (hFit : 4*r<1/(q:ℝ)) : (crossoverArcPartitionCore j r).Nonempty := by
  have hd := (crossoverArcPartitionInterval_bounds j).2.2
  exact nonempty_Icc.mpr (by linarith only [hd,hFit])

theorem crossoverArcPartitionCore_dist_from_middle {q : ℕ} (j : Fin q) {r : ℝ} (hr : 0≤r)
    {x y : ℝ} (hx : x∈crossoverArcPartitionCore j r) (hy : y∈Icc (0:ℝ) 1)
    (hOutside : y∉crossoverArcPartitionMiddle j r) :
    r≤dist (x:AddCircle (1:ℝ)) (y:AddCircle (1:ℝ)) :=
  crossoverArcTrimmedCore_dist_from_middle_compl (crossoverArcPartitionInterval_bounds j).1
    (crossoverArcPartitionInterval_bounds j).2.1 hr hx hy hOutside

end NHBandPoisson
