module

public import NHBandPoisson.CrossoverLatticeInterpolation

/-! A uniform continuum shear mesh rounds to a partition of the
lattice edges, with error bounded by one lattice spacing. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

def crossoverRoundShearEndpoint (l : ℕ) (t : unitInterval) : Fin (l+2) :=
  ⟨⌈(l+1:ℝ)*(t:ℝ)⌉₊,Nat.lt_succ_of_le (Nat.ceil_le.mpr (by
    push_cast
    exact mul_le_of_le_one_right (by positivity) t.2.2))⟩

theorem crossoverRoundShearEndpoint_le_iff (l : ℕ) (t : unitInterval) (i : Fin (l+2)) :
    (crossoverRoundShearEndpoint l t).val ≤ i.val ↔ t ≤ crossoverGridEndpoint l i := by
  change ⌈(l+1:ℝ)*(t:ℝ)⌉₊ ≤ i.val ↔ (t:ℝ) ≤ (i.val:ℝ)/(l+1:ℝ)
  rw [Nat.ceil_le,le_div_iff₀ (by positivity : 0<(l+1:ℝ)),mul_comm (t:ℝ)]

theorem crossoverRoundShearEndpoint_mono (l : ℕ) : Monotone (crossoverRoundShearEndpoint l) := by
  intro s t h
  change ⌈(l+1:ℝ)*(s:ℝ)⌉₊ ≤ ⌈(l+1:ℝ)*(t:ℝ)⌉₊
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_left h (by positivity))

theorem dist_crossoverRoundShearEndpoint_le (l : ℕ) (t : unitInterval) :
    dist (crossoverGridEndpoint l (crossoverRoundShearEndpoint l t)) t ≤ 1/(l+1:ℝ) := by
  let L : ℝ := l+1
  have hL : 0<L := by unfold L; positivity
  have ht : 0≤L*(t:ℝ) := mul_nonneg hL.le t.2.1
  have h := Nat.abs_sub_ceil_le ht
  change |((⌈L*(t:ℝ)⌉₊:ℕ):ℝ)/L-(t:ℝ)|≤1/L
  rw [← abs_sub_comm,show (t:ℝ)-((⌈L*(t:ℝ)⌉₊:ℕ):ℝ)/L=
    (L*(t:ℝ)-((⌈L*(t:ℝ)⌉₊:ℕ):ℝ))/L by field_simp,abs_div,abs_of_pos hL]
  exact div_le_div_of_nonneg_right h hL.le

theorem tendsto_crossoverRoundShearEndpoint (l : ℕ→ℕ) (hL : Tendsto l atTop atTop)
    (t : unitInterval) :
    Tendsto (fun n ↦ crossoverGridEndpoint (l n) (crossoverRoundShearEndpoint (l n) t)) atTop (𝓝 t) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hL)
    (fun _ ↦ dist_nonneg) (fun n ↦ dist_crossoverRoundShearEndpoint_le (l n) t)

theorem crossoverLatticeCell_eq_of_left_le_lt_right (m : ℕ) (t : unitInterval)
    (j : Fin (m+1)) (h₀ : crossoverGridEndpoint m j.castSucc ≤ t)
    (h₁ : t < crossoverGridEndpoint m j.succ) : crossoverLatticeCell m t=j := by
  let M : ℝ := m+1
  have hM : 0<M := by unfold M; positivity
  change (j.val:ℝ)/M≤(t:ℝ) at h₀
  change (t:ℝ) < (j.succ.val:ℝ)/M at h₁
  have ht : 0≤M*(t:ℝ) := mul_nonneg hM.le t.2.1
  have hj₀ : (j.val:ℝ) ≤ M*(t:ℝ) := by
    rw [mul_comm M]
    exact (div_le_iff₀ hM).mp h₀
  have hj₁ : M*(t:ℝ) < (j.succ.val:ℝ) := by
    rw [mul_comm M]
    exact (lt_div_iff₀ hM).mp h₁
  have hFloor : ⌊M*(t:ℝ)⌋₊=j.val := le_antisymm
    (Nat.lt_succ_iff.mp ((Nat.floor_lt ht).mpr hj₁)) ((Nat.le_floor_iff ht).mpr hj₀)
  apply Fin.ext
  change min ⌊M*(t:ℝ)⌋₊ m=j.val
  rw [hFloor,min_eq_left (Nat.le_of_lt_succ j.isLt)]

theorem crossoverLatticeCell_grid_bounds (m : ℕ) (t : unitInterval) (ht : (t:ℝ) < 1) :
    let j := crossoverLatticeCell m t
    crossoverGridEndpoint m j.castSucc ≤ t ∧ t < crossoverGridEndpoint m j.succ := by
  intro j
  have hM : 0<(m+1:ℝ) := by positivity
  have hMt : (m+1:ℝ)*(t:ℝ) < (m+1:ℝ) :=
    (mul_lt_mul_of_pos_left ht hM).trans_eq (mul_one _)
  have htPos : 0≤(m+1:ℝ)*(t:ℝ) := mul_nonneg hM.le t.2.1
  have hFloor : ⌊(m+1:ℝ)*(t:ℝ)⌋₊ ≤ m := Nat.le_of_lt_succ
    ((Nat.floor_lt htPos).mpr (by simpa only [Nat.cast_succ] using hMt))
  have hj : j.val=⌊(m+1:ℝ)*(t:ℝ)⌋₊ := min_eq_left hFloor
  constructor
  · change (j.val:ℝ)/(m+1:ℝ) ≤ (t:ℝ)
    rw [div_le_iff₀ hM,mul_comm (t:ℝ)]
    exact (crossoverLatticeCell_bounds m t).2.1
  · change (t:ℝ) < (j.succ.val:ℝ)/(m+1:ℝ)
    rw [lt_div_iff₀ hM,mul_comm (t:ℝ),Fin.val_succ,Nat.cast_succ,hj]
    exact Nat.lt_floor_add_one _

theorem crossoverRoundedShearMesh_mem_iff (l m : ℕ) (i : Fin (l+1)) (j : Fin (m+1)) :
    let t := crossoverGridEndpoint l i.castSucc
    let a := crossoverRoundShearEndpoint l (crossoverGridEndpoint m j.castSucc)
    let b := crossoverRoundShearEndpoint l (crossoverGridEndpoint m j.succ)
    a.val ≤ i.val ∧ i.val < b.val ↔ crossoverLatticeCell m t=j := by
  intro t a b
  have ht : (t:ℝ) < 1 := by
    change (i.val:ℝ)/(l+1:ℝ) < 1
    exact (div_lt_one (by positivity)).mpr (by exact_mod_cast i.isLt)
  change a.val ≤ i.castSucc.val ∧ i.castSucc.val < b.val ↔ _
  rw [lt_iff_not_ge,crossoverRoundShearEndpoint_le_iff,
    crossoverRoundShearEndpoint_le_iff,not_le]
  refine ⟨fun h ↦ crossoverLatticeCell_eq_of_left_le_lt_right m t j h.1 h.2,?_⟩
  intro h
  simpa only [h] using crossoverLatticeCell_grid_bounds m t ht

theorem dist_crossoverShearMeshLeft_le (m : ℕ) (t : unitInterval) :
    dist t (crossoverGridEndpoint m (crossoverLatticeCell m t).castSucc)≤1/(m+1:ℝ) := by
  let j := crossoverLatticeCell m t
  have hM : 0<(m+1:ℝ) := by positivity
  have h := (crossoverLatticeCell_bounds m t).2
  change |(t:ℝ)-(j.val:ℝ)/(m+1:ℝ)|≤1/(m+1:ℝ)
  have h₀ : (j.val:ℝ)/(m+1:ℝ) ≤ (t:ℝ) := (div_le_iff₀ hM).mpr (by
    rw [mul_comm (t:ℝ)]
    exact h.1)
  rw [abs_of_nonneg (sub_nonneg.mpr h₀),le_div_iff₀ hM,sub_mul,div_mul_cancel₀ _ hM.ne']
  linarith only [h.2,mul_comm (t:ℝ) (m+1:ℝ)]

end NHBandPoisson
