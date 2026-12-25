module

public import CrossoverArcPartitionCoreRestriction

/-! The closed-arc core restriction uses the actual rotated lattice
arc. Its possible extra site is included in each sampled mark. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem crossoverArcSampledSupport_partitionInterval_union_extra
    {W l q : ℕ} (hq : 0<q) (hqL : q≤l+1) (j : Fin q) :
    crossoverArcSampledSupport W (l+1)
        (crossoverArcPartitionInterval j ∪ ↑(crossoverArcClosedExtraTimes hq hqL j)) =
      (crossoverArcRotateSet (crossoverArcLatticeStart hq hqL j)
        (crossoverArcDiscreteInterval l (crossoverArcReciprocalLength hq))).product Finset.univ := by
  ext i
  obtain ⟨i,u⟩ := i
  simp only [mem_crossoverArcSampledSupport,Finset.product_eq_sprod,Finset.mem_product,Finset.mem_univ,and_true]
  exact mem_crossoverArcPartitionInterval_union_extra_iff hq hqL j i

set_option linter.unusedVariables false in
theorem exists_eventually_crossoverArcClosedArcCore_rectangleComparison
    (a₁ a₂ b₁ b₂ : ℝ) (ha : a₁≤a₂) (hb : b₁≤b₂) :
    ∃ D A B C c₀ K₀ : ℝ, 0≤D ∧ 0≤A ∧ 0≤B ∧ 0≤C ∧ 0<c₀ ∧ 0≤K₀ ∧
      ∀ {τ : ℝ} (hτ : 0<τ) (hT : 2≤3*τ/2) (l k : ℕ→ℕ)
        (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
        (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
        {q : ℕ} (hq : 0<q) (j : Fin q) {r K J₀ δ : ℝ}
        (hr : 0<r) (hFit : 4*r<1/(q:ℝ)) (hK : 0≤K) (hJ : 2≤J₀) (hδ : 0<δ),
        let e := K₀*Real.exp (-c₀*(3*τ/2)*r)+δ
        ∀ᶠ n in atTop,∃ hqL : q≤l n+1,∀ t : ℂ,‖t‖≤K →
          let U := (crossoverArcRotateSet (crossoverArcLatticeStart hq hqL j)
            (crossoverArcDiscreteInterval (l n) (crossoverArcReciprocalLength hq))).product
              (Finset.univ : Finset (Fin (1+k n)))
          let V := crossoverArcSampledSupport (1+k n) (l n+1) (crossoverArcPartitionMiddle j r)
          let P := crossoverArcSampledSupport (1+k n) (l n+1) (crossoverArcPartitionCore j r)
          let H (_ : Site (1+k n) (l n+1)) := t
          let ε : ℂ := (crossoverArcIntervalMicroscopicScale (l n) (k n) : ℂ)
          let f := (planarClosedRectangle a₁ a₂ b₁ b₂).indicator (fun _ ↦ (1:ℂ))
          (∫⁻ X,‖crossoverArcEndpointTrace V X H (crossoverArcSiteIndicator P) ε f-
            crossoverArcEndpointTrace U X H (crossoverArcSiteIndicator P) ε f‖ₑ
            ∂matrixLaw (1+k n) (l n+1)) ≤
            ENNReal.ofReal (B*((D+K)*e)*(14*Real.pi+4*Real.pi*Real.log J₀) +
              C*A*(1/J₀+2*e)*(4*Real.pi*Real.log 2)) := by
  classical
  obtain ⟨D,A,B,C,c₀,K₀,hD,hA,hB,hC,hc,hK₀,hRestriction⟩ :=
    exists_eventually_crossoverArcEndpointTrace_rectangleComparison_of_step_marks a₁ a₂ b₁ b₂ ha hb
  refine ⟨D,A,B,C,c₀,K₀,hD,hA,hB,hC,hc,hK₀,?_⟩
  intro τ hτ hT l k hl hk hLen hRatio q hq j r K J₀ δ hr hFit hK hJ hδ e
  let P := crossoverArcPartitionCore j r
  let V := crossoverArcPartitionMiddle j r
  let S := crossoverArcPartitionInterval j
  let extra (n : ℕ) : Finset ℝ := if hqL : q≤l n+1 then crossoverArcClosedExtraTimes hq hqL j else ∅
  let Sₙ (n : ℕ) := S ∪ ↑(extra n)
  have hPV : P⊆V := crossoverArcPartitionCore_subset_middle j hr
  have hVS : V⊆S := crossoverArcPartitionMiddle_subset j hr.le
  have hCard (n : ℕ) : (extra n).card≤1 := by
    unfold extra
    split
    · exact card_crossoverArcClosedExtraTimes_le_one hq _ j
    · simp
  have hOff (n : ℕ) (x : ℝ) (hx : x∉extra n) : x∈Sₙ n ↔ x∈S := by
    simp [Sₙ,hx]
  have hDiffOff (n : ℕ) (x : ℝ) (hx : x∉extra n) : x∈Sₙ n\V ↔ x∈S\V := by
    change (x∈Sₙ n ∧ x∉V) ↔ (x∈S ∧ x∉V)
    rw [hOff n x hx]
  have hDS := tendsto_crossoverArcMarkedMeshDiscrepancy_stepMark_of_agree_off l hl Sₙ S extra hCard hOff
  have hDR := tendsto_crossoverArcMarkedMeshDiscrepancy_stepMark_of_agree_off
    l hl (fun n ↦ Sₙ n\V) (S\V) extra hCard hDiffOff
  let cell (_ : Unit) := S\V
  let cellₙ (n : ℕ) (_ : Unit) := Sₙ n\V
  have hCell (n : ℕ) (x : ℝ) : x∈Sₙ n\V ↔ ∃! i,x∈cellₙ n i :=
    ⟨fun hx ↦ ⟨(),hx,fun _ _ ↦ Subsingleton.elim _ _⟩,fun ⟨_,hx,_⟩ ↦ hx⟩
  have hMeas : ∀ Q ∈ {P,S,S\V} ∪ range cell,MeasurableSet Q := by
    intro Q hQ
    simp only [mem_union,mem_insert_iff,mem_singleton_iff,mem_range] at hQ
    rcases hQ with (rfl|rfl|rfl)|⟨i,rfl⟩
    · exact measurableSet_Icc
    · exact measurableSet_Ico
    · exact measurableSet_Ico.diff measurableSet_Ico
    · exact measurableSet_Ico.diff measurableSet_Ico
  have hFrS := frontier_crossoverArcPartitionInterval_countable j
  have hFrR := countable_frontier_crossoverArc_sdiff hFrS
    (frontier_crossoverArcPartitionMiddle_countable j hr hFit)
  have hFr : ∀ Q ∈ {P,S,S\V} ∪ range cell,(frontier Q).Countable := by
    intro Q hQ
    simp only [mem_union,mem_insert_iff,mem_singleton_iff,mem_range] at hQ
    rcases hQ with (rfl|rfl|rfl)|⟨i,rfl⟩
    · exact frontier_crossoverArcPartitionCore_countable j hFit
    · exact hFrS
    · exact hFrR
    · exact hFrR
  have hr₁ : r≤1 := by
    have hq' : (1:ℝ)≤q := by exact_mod_cast hq
    have hd := one_div_le_one_div_of_le (zero_lt_one : (0:ℝ)<1) hq'
    linarith only [hd,hFit,hr]
  have hP := (crossoverArcPartitionCore_nonempty j hFit).image
    (fun t : ℝ ↦ (t:AddCircle (1:ℝ)))
  have hFar (x : ℝ) (hx : x∈P) (y : ℝ) (hy : y∈S\V) :
      r≤dist (x:AddCircle (1:ℝ)) (y:AddCircle (1:ℝ)) := by
    have hY := crossoverArcPartitionInterval_subset j hy.1
    exact crossoverArcPartitionCore_dist_from_middle j hr.le hx ⟨hY.1,hY.2.le⟩ hy.2
  have hResult := hRestriction hτ hT l k hl hk hLen hRatio hPV hVS cell (fun _ ↦ Subset.rfl)
    Sₙ cellₙ (fun _ _ hx ↦ Or.inl (hVS hx)) hCell (fun _ _ ↦ Subset.rfl)
    hMeas hFr hDS hDR (fun _ ↦ hDR) hr hr₁ hK hJ hδ hP hFar
  have hqL : ∀ᶠ n in atTop,q≤l n+1 := (hl.eventually_ge_atTop q).mono fun _ hn ↦ hn.trans (Nat.le_succ _)
  filter_upwards [hResult,hqL] with n hn hSize
  refine ⟨hSize,?_⟩
  intro t ht
  have heq : Sₙ n = S ∪ ↑(crossoverArcClosedExtraTimes hq hSize j) := by
    simp [Sₙ,extra,hSize]
  have hBound := hn (fun _ ↦ t) (fun _ ↦ t) (fun _ ↦ ht) (fun _ ↦ ht) (fun _ _ _ ↦ rfl)
  simpa only [heq,S,P,crossoverArcSampledSupport_partitionInterval_union_extra,
    crossoverArcStepMark_eq_siteIndicator,Fintype.card_unit,Nat.cast_one,one_mul] using hBound

end NHBandPoisson
