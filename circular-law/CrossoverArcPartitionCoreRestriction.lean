module

public import CrossoverArcStepMarkRestriction
public import NHBandPoisson.CrossoverArcTrimmedLattice
public import NHBandPoisson.CrossoverFullRingShiftedCounts

/-! The full-ring core restriction for the piecewise constant shift
profile used in the Poisson comparison. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem crossoverArcSampledSupport_Ico_zero_one (W L : ℕ) :
    crossoverArcSampledSupport W L (Ico (0:ℝ) 1)=Finset.univ := by
  ext i
  simp only [mem_crossoverArcSampledSupport,Finset.mem_univ,iff_true]
  have hL : 0<(L:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.1.isLt
  exact ⟨(quadraticRingSiteTime i.1).property.1,
    (div_lt_one hL).mpr (by exact_mod_cast i.1.isLt)⟩

theorem crossoverArcSampledSupport_partitionInterval {W L q : ℕ} (hq : 0<q) (j : Fin q) :
    crossoverArcSampledSupport W L (crossoverArcPartitionInterval j)=
      (crossoverArcLatticePartition L q j).product Finset.univ := by
  ext i
  obtain ⟨i,u⟩ := i
  simp only [mem_crossoverArcSampledSupport,Finset.product_eq_sprod,Finset.mem_product,Finset.mem_univ,and_true]
  exact mem_crossoverArcPartitionInterval_iff_lattice hq j i

theorem countable_frontier_crossoverArc_sdiff {S V : Set ℝ}
    (hS : (frontier S).Countable) (hV : (frontier V).Countable) :
    (frontier (S\V)).Countable := by
  change (frontier (S∩Vᶜ)).Countable
  apply (hS.union hV).mono
  refine (frontier_inter_subset S Vᶜ).trans ?_
  rw [frontier_compl]
  exact union_subset_union inter_subset_left inter_subset_right

set_option linter.unusedVariables false in
theorem exists_eventually_crossoverArcFullRingCore_rectangleComparison
    (a₁ a₂ b₁ b₂ : ℝ) (ha : a₁≤a₂) (hb : b₁≤b₂) :
    ∃ D A B C c₀ K₀ : ℝ, 0≤D ∧ 0≤A ∧ 0≤B ∧ 0≤C ∧ 0<c₀ ∧ 0≤K₀ ∧
      ∀ {τ : ℝ} (hτ : 0<τ) (hT : 2≤3*τ/2) (l k : ℕ→ℕ)
        (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
        (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
        {q : ℕ} (hq : 0<q) (j : Fin q) {r K J₀ δ : ℝ}
        (hr : 0<r) (hFit : 4*r<1/(q:ℝ)) (hK : 0≤K) (hJ : 2≤J₀) (hδ : 0<δ),
        let e := K₀*Real.exp (-c₀*(3*τ/2)*r)+δ
        ∀ᶠ n in atTop,∀ t : Fin q→ℂ, (∀ j,‖t j‖≤K) →
          let U : Finset (Site (1+k n) (l n+1)) := Finset.univ
          let V := crossoverArcSampledSupport (1+k n) (l n+1) (crossoverArcPartitionMiddle j r)
          let P := crossoverArcSampledSupport (1+k n) (l n+1) (crossoverArcPartitionCore j r)
          let H (i : Site (1+k n) (l n+1)) :=
            crossoverArcShiftProfile (crossoverArcLatticePartition (l n+1) q) t i.1
          let ε : ℂ := (crossoverArcIntervalMicroscopicScale (l n) (k n) : ℂ)
          let f := (planarClosedRectangle a₁ a₂ b₁ b₂).indicator (fun _ ↦ (1:ℂ))
          (∫⁻ X,‖crossoverArcEndpointTrace V X H (crossoverArcSiteIndicator P) ε f-
            crossoverArcEndpointTrace U X H (crossoverArcSiteIndicator P) ε f‖ₑ
            ∂matrixLaw (1+k n) (l n+1)) ≤
            ENNReal.ofReal (B*((q:ℝ)*(D+K)*e)*(14*Real.pi+4*Real.pi*Real.log J₀) +
              C*A*(1/J₀+2*e)*(4*Real.pi*Real.log 2)) := by
  obtain ⟨D,A,B,C,c₀,K₀,hD,hA,hB,hC,hc,hK₀,hRestriction⟩ :=
    exists_eventually_crossoverArcEndpointTrace_rectangleComparison_of_step_marks a₁ a₂ b₁ b₂ ha hb
  refine ⟨D,A,B,C,c₀,K₀,hD,hA,hB,hC,hc,hK₀,?_⟩
  intro τ hτ hT l k hl hk hLen hRatio q hq j r K J₀ δ hr hFit hK hJ hδ e
  let P := crossoverArcPartitionCore j r
  let V := crossoverArcPartitionMiddle j r
  let S := Ico (0:ℝ) 1
  let cell (i : Fin q) := crossoverArcPartitionInterval i\V
  have hPV : P⊆V := crossoverArcPartitionCore_subset_middle j hr
  have hVS : V⊆S := (crossoverArcPartitionMiddle_subset j hr.le).trans
    (crossoverArcPartitionInterval_subset j)
  have hSub (i : Fin q) : cell i⊆S\V := fun _ ht ↦
    ⟨crossoverArcPartitionInterval_subset i ht.1,ht.2⟩
  have hCell (x : ℝ) : x∈S\V ↔ ∃! i,x∈cell i := by
    constructor
    · intro hx
      obtain ⟨i,hi,hu⟩ := existsUnique_mem_crossoverArcPartitionInterval hq hx.1
      exact ⟨i,⟨hi,hx.2⟩,fun k hk ↦ hu k hk.1⟩
    · rintro ⟨i,hi,_⟩
      exact hSub i hi
  have hMeas : ∀ Q ∈ {P,S,S\V} ∪ range cell,MeasurableSet Q := by
    intro Q hQ
    simp only [mem_union,mem_insert_iff,mem_singleton_iff,mem_range] at hQ
    rcases hQ with (rfl|rfl|rfl)|⟨i,rfl⟩
    · exact measurableSet_Icc
    · exact measurableSet_Ico
    · exact measurableSet_Ico.diff measurableSet_Ico
    · exact measurableSet_Ico.diff measurableSet_Ico
  have hFrV := frontier_crossoverArcPartitionMiddle_countable j hr hFit
  have hFrS : (frontier S).Countable := by
    rw [show S=Ico (0:ℝ) 1 from rfl,frontier_Ico zero_lt_one]
    exact ((finite_singleton _).insert _).countable
  have hFr : ∀ Q ∈ {P,S,S\V} ∪ range cell,(frontier Q).Countable := by
    intro Q hQ
    simp only [mem_union,mem_insert_iff,mem_singleton_iff,mem_range] at hQ
    rcases hQ with (rfl|rfl|rfl)|⟨i,rfl⟩
    · exact frontier_crossoverArcPartitionCore_countable j hFit
    · exact hFrS
    · exact countable_frontier_crossoverArc_sdiff hFrS hFrV
    · exact countable_frontier_crossoverArc_sdiff (frontier_crossoverArcPartitionInterval_countable i) hFrV
  have hr₁ : r≤1 := by
    have hq' : (1:ℝ)≤q := by exact_mod_cast hq
    have hd := one_div_le_one_div_of_le (zero_lt_one : (0:ℝ)<1) hq'
    linarith only [hd,hFit,hr]
  have hP := (crossoverArcPartitionCore_nonempty j hFit).image
    (fun t : ℝ ↦ (t:AddCircle (1:ℝ)))
  have hFar (x : ℝ) (hx : x∈P) (y : ℝ) (hy : y∈S\V) :
      r≤dist (x:AddCircle (1:ℝ)) (y:AddCircle (1:ℝ)) :=
    crossoverArcPartitionCore_dist_from_middle j hr.le hx ⟨hy.1.1,hy.1.2.le⟩ hy.2
  have hResult := hRestriction hτ hT l k hl hk hLen hRatio hPV hVS cell hSub
    (fun _ ↦ S) (fun _ ↦ cell) (fun _ ↦ hVS) (fun _ ↦ hCell) (fun _ ↦ hSub)
    hMeas hFr (by simp) (by simp) (fun _ ↦ by simp) hr hr₁ hK hJ hδ hP hFar
  filter_upwards [hResult] with n hn t ht
  let shift := crossoverArcShiftProfile (crossoverArcLatticePartition (l n+1) q) t
  have hShift i j' (hi : (quadraticRingSiteTime i:ℝ)∈crossoverArcPartitionInterval j') :
      shift i=t j' :=
    crossoverArcShiftProfile_eq_of_mem _ (pairwiseDisjoint_crossoverArcLatticePartition (l n+1) q) t
      ((mem_crossoverArcPartitionInterval_iff_lattice hq j' i).mp hi)
  have hShiftBound i : ‖shift i‖≤K := by
    have hi : i∈(Finset.univ : Finset (Fin q)).biUnion (crossoverArcLatticePartition (l n+1) q) := by
      rw [biUnion_crossoverArcLatticePartition _ q hq]
      exact Finset.mem_univ _
    obtain ⟨j',_,hj'⟩ := Finset.mem_biUnion.mp hi
    rw [hShift i j' ((mem_crossoverArcPartitionInterval_iff_lattice hq j' i).mpr hj')]
    exact ht j'
  have hh := hn shift t hShiftBound ht (fun i j' hi ↦ hShift i j' hi.1)
  simpa only [P,S,shift,crossoverArcSampledSupport_Ico_zero_one,
    crossoverArcStepMark_eq_siteIndicator,Fintype.card_fin] using hh

end NHBandPoisson
