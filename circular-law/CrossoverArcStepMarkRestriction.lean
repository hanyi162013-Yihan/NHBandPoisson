module

public import CrossoverArcRectangleRestriction
public import NHBandPoisson.CrossoverArcStepMarks

/-! Applying the rectangular restriction estimate to sampled step marks.
The removed region is partitioned into cells on which the diagonal profile
is constant. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal BigOperators Topology

namespace NHBandPoisson

local notation "Circle" => AddCircle (1:ℝ)
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def crossoverArcSampledSupport (W L : ℕ) (S : Set ℝ) : Finset (Site W L) := by
  classical
  exact Finset.univ.filter (fun i ↦ (quadraticRingSiteTime i.1:ℝ)∈S)

@[simp] theorem mem_crossoverArcSampledSupport {W L : ℕ} {S : Set ℝ} {i : Site W L} :
    i∈crossoverArcSampledSupport W L S ↔ (quadraticRingSiteTime i.1:ℝ)∈S := by
  classical
  simp [crossoverArcSampledSupport]

theorem crossoverArcStepMark_eq_siteIndicator {W L : ℕ} (S : Set ℝ) (i : Site W L) :
    crossoverArcStepMark S (quadraticRingSiteTime i.1)=
      crossoverArcSiteIndicator (crossoverArcSampledSupport W L S) i := by
  by_cases hi : (quadraticRingSiteTime i.1:ℝ)∈S <;>
    simp [crossoverArcStepMark,crossoverArcSiteIndicator,hi]

theorem crossoverArcRestrictionWeight_sampledSupport {W L : ℕ} {S V : Set ℝ}
    (hVS : V⊆S) (s : ℂ) (i : Site W L) :
    crossoverArcRestrictionWeight (crossoverArcSampledSupport W L S)
      (crossoverArcSampledSupport W L V) s i =
        crossoverArcStepMark S (quadraticRingSiteTime i.1)-
          s*crossoverArcStepMark (S\V) (quadraticRingSiteTime i.1) := by
  by_cases hv : (quadraticRingSiteTime i.1:ℝ)∈V
  · simp [crossoverArcRestrictionWeight,crossoverArcStepMark,hv,hVS hv]
  · by_cases hs : (quadraticRingSiteTime i.1:ℝ)∈S <;>
      simp [crossoverArcRestrictionWeight,crossoverArcStepMark,hv,hs]

theorem crossoverArcRestrictionVelocity_sampledSupport {W L : ℕ}
    {E : Type*} [Fintype E] {S V : Set ℝ} (cell : E→Set ℝ)
    (hCell : ∀ t : ℝ, t∈S\V ↔ ∃! j,t∈cell j)
    (hSub : ∀ j,cell j⊆S\V) (h : Fin L→ℂ) (c : E→ℂ)
    (hh : ∀ i : Fin L,∀ j,(quadraticRingSiteTime i:ℝ)∈cell j → h i=c j)
    (z : ℂ) (i : Site W L) :
    (h i.1-z)*crossoverArcRestrictionWeightSlope (crossoverArcSampledSupport W L S)
      (crossoverArcSampledSupport W L V) i =
        ∑ j,(z-c j)*crossoverArcStepMark (cell j) (quadraticRingSiteTime i.1) := by
  classical
  let t : ℝ := quadraticRingSiteTime i.1
  simp only [crossoverArcRestrictionWeightSlope,mem_crossoverArcSampledSupport]
  change (h i.1-z)*(if t∈S ∧ t∉V then -1 else 0)=
    ∑ j,(z-c j)*crossoverArcStepMark (cell j) t
  by_cases ht : t∈S\V
  · obtain ⟨j,hj,hUnique⟩ := (hCell t).mp ht
    rw [Finset.sum_eq_single j]
    · have ht' : t∈S ∧ t∉V := ht
      rw [ite_eq_left ht',hh i.1 j hj,crossoverArcStepMark,indicator_of_mem hj]
      ring
    · intro j' _ hne
      have hn : t∉cell j' := fun hmem ↦ hne (hUnique j' hmem)
      simp [crossoverArcStepMark,hn]
    · simp
  · have hzero (j : E) : t∉cell j := fun hj ↦ ht (hSub j hj)
    simp [crossoverArcStepMark,show ¬ (t∈S ∧ t∉V) from ht,hzero]

set_option linter.unusedVariables false in
theorem exists_eventually_crossoverArcEndpointTrace_rectangleComparison_of_step_marks
    (a₁ a₂ b₁ b₂ : ℝ) (ha : a₁≤a₂) (hb : b₁≤b₂) :
    ∃ D A B C c₀ K₀ : ℝ, 0≤D ∧ 0≤A ∧ 0≤B ∧ 0≤C ∧ 0<c₀ ∧ 0≤K₀ ∧
      ∀ {τ : ℝ} (hτ : 0<τ) (hT : 2≤3*τ/2) (l k : ℕ→ℕ)
        (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
        (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
        {E : Type*} [Fintype E] {S V P : Set ℝ} (hPV : P⊆V) (hVS : V⊆S)
        (cell : E→Set ℝ) (hSub : ∀ j,cell j⊆S\V)
        (Sₙ : ℕ→Set ℝ) (cellₙ : ℕ→E→Set ℝ) (hVSₙ : ∀ n,V⊆Sₙ n)
        (hCellₙ : ∀ n (t : ℝ),t∈Sₙ n\V ↔ ∃! j,t∈cellₙ n j)
        (hSubₙ : ∀ n j,cellₙ n j⊆Sₙ n\V)
        (hMeas : ∀ Q ∈ {P,S,S\V} ∪ range cell,MeasurableSet Q)
        (hFr : ∀ Q ∈ {P,S,S\V} ∪ range cell,(frontier Q).Countable)
        (hDS : Tendsto (fun n ↦ crossoverArcMarkedMeshDiscrepancy (l n)
          (crossoverArcStepMark (Sₙ n)) (crossoverArcStepMark S)) atTop (𝓝 0))
        (hDR : Tendsto (fun n ↦ crossoverArcMarkedMeshDiscrepancy (l n)
          (crossoverArcStepMark (Sₙ n\V)) (crossoverArcStepMark (S\V))) atTop (𝓝 0))
        (hDC : ∀ j,Tendsto (fun n ↦ crossoverArcMarkedMeshDiscrepancy (l n)
          (crossoverArcStepMark (cellₙ n j)) (crossoverArcStepMark (cell j))) atTop (𝓝 0))
        {r K J₀ δ : ℝ} (hr : 0<r) (hr₁ : r≤1) (hK : 0≤K) (hJ : 2≤J₀) (hδ : 0<δ)
        (hP : ((fun t : ℝ ↦ (t:Circle)) '' P).Nonempty)
        (hFar : ∀ x∈P,∀ y∈S\V,r≤dist (x:Circle) (y:Circle)),
        let e := K₀*Real.exp (-c₀*(3*τ/2)*r)+δ
        ∀ᶠ n in atTop, ∀ (h : Fin (l n+1)→ℂ) (c : E→ℂ),
          (∀ i,‖h i‖≤K) → (∀ j,‖c j‖≤K) →
          (∀ i j,(quadraticRingSiteTime i:ℝ)∈cellₙ n j → h i=c j) →
          let U := crossoverArcSampledSupport (1+k n) (l n+1) (Sₙ n)
          let V' := crossoverArcSampledSupport (1+k n) (l n+1) V
          let H (i : Site (1+k n) (l n+1)) := h i.1
          let ξ (i : Site (1+k n) (l n+1)) := crossoverArcStepMark P (quadraticRingSiteTime i.1)
          let ε : ℂ := (crossoverArcIntervalMicroscopicScale (l n) (k n) : ℂ)
          let f := (planarClosedRectangle a₁ a₂ b₁ b₂).indicator (fun _ ↦ (1:ℂ))
          (∫⁻ X,‖crossoverArcEndpointTrace V' X H ξ ε f-
            crossoverArcEndpointTrace U X H ξ ε f‖ₑ ∂matrixLaw (1+k n) (l n+1)) ≤
            ENNReal.ofReal (B*((Fintype.card E:ℝ)*(D+K)*e)*(14*Real.pi+4*Real.pi*Real.log J₀) +
              C*A*(1/J₀+2*e)*(4*Real.pi*Real.log 2)) := by
  obtain ⟨D,A,B,C,hD,hA,hB,hC,hRec⟩ :=
    exists_crossoverArcEndpointTrace_rectangleComparison_of_marked_bounds a₁ a₂ b₁ b₂ ha hb
  obtain ⟨c₀,K₀,hc₀,hK₀,hSep⟩ := exists_eventually_crossoverArcCenterMarkedBorderProduct_separated_le_of_discrepancy
  refine ⟨D,A,B,C,c₀,K₀,hD,hA,hB,hC,hc₀,hK₀,?_⟩
  intro τ hτ hT l k hl hk hLen hRatio E _ S V P hPV hVS cell hSub Sₙ cellₙ hVSₙ hCellₙ hSubₙ hMeas hFr hDS hDR hDC r K J₀ δ
    hr hr₁ hK hJ hδ hP hFar e
  let F := {P,S,S\V} ∪ range cell
  let η := crossoverArcStepMark P
  let B₀ := (D+K)*(1+2*J₀)
  have hB₀ : 0≤B₀ := by unfold B₀; positivity
  have hMP : P∈F := by simp [F]
  have hMS : S∈F := by simp [F]
  have hMR : S\V∈F := by simp [F]
  have hMC (j : E) : cell j∈F := by simp [F]
  have hUnsep := eventually_crossoverArcCenterMarkedBorderProduct_le_one_of_discrepancy hτ l k hl hk
    hLen hRatio η (crossoverArcStepMark S) (measurable_crossoverArcStepMark (hMeas P hMP))
    (measurable_crossoverArcStepMark (hMeas S hMS))
    (norm_crossoverArcStepMark_le_one P) (norm_crossoverArcStepMark_le_one S)
    (ae_continuousAt_crossoverArcStepMark (hFr P hMP)) (ae_continuousAt_crossoverArcStepMark (hFr S hMS))
    (fun _ ↦ η) (fun n ↦ crossoverArcStepMark (Sₙ n))
    (fun _ ↦ norm_crossoverArcStepMark_le_one P) (fun n ↦ norm_crossoverArcStepMark_le_one (Sₙ n))
    (by simp) hDS hB₀
  have hCover (Q : Set ℝ) (x : Circle) (hx : x∉(fun t : ℝ ↦ (t:Circle)) '' Q) :
      crossoverArcStepMark Q (crossoverRankOneMarkTime x)=0 := by
    apply indicator_of_notMem
    intro hx'
    exact hx ⟨crossoverRankOneMarkTime x,hx',crossoverRankOneMarkTime_coe_circle x⟩
  have hCal {Q : Set ℝ} (hQ : Q∈F) (hQR : Q⊆S\V) (Qₙ : ℕ→Set ℝ)
      (hDisc : Tendsto (fun n ↦ crossoverArcMarkedMeshDiscrepancy (l n)
        (crossoverArcStepMark (Qₙ n)) (crossoverArcStepMark Q)) atTop (𝓝 0)) :
      ∀ᶠ n in atTop,∀ p : Fin (l n+1)→ℂ,(∀ i,‖p i‖≤B₀) →
        crossoverArcCenterMarkedBorderProduct (k n) η (crossoverArcStepMark (Qₙ n)) p≤
          ENNReal.ofReal e := by
    apply hSep hτ hT l k hl hk hLen hRatio η (crossoverArcStepMark Q)
      (measurable_crossoverArcStepMark (hMeas P hMP)) (measurable_crossoverArcStepMark (hMeas Q hQ))
      (norm_crossoverArcStepMark_le_one P) (norm_crossoverArcStepMark_le_one Q)
      (ae_continuousAt_crossoverArcStepMark (hFr P hMP)) (ae_continuousAt_crossoverArcStepMark (hFr Q hQ))
      (fun _ ↦ η) (fun n ↦ crossoverArcStepMark (Qₙ n))
      (fun _ ↦ norm_crossoverArcStepMark_le_one P) (fun n ↦ norm_crossoverArcStepMark_le_one (Qₙ n))
      (by simp) hDisc hP (hCover P) (hCover Q) hr hr₁ ?_ hB₀ hδ
    rintro x ⟨x',hx',rfl⟩ y ⟨y',hy',rfl⟩
    exact hFar x' hx' y' (hQR hy')
  have hAll := Filter.eventually_all.mpr (fun j : E ↦ hCal (hMC j) (hSub j) (fun n ↦ cellₙ n j) (hDC j))
  filter_upwards [hUnsep,hCal hMR Subset.rfl (fun n ↦ Sₙ n\V) hDR,hAll] with n hG hR hB h c hh hc hProf
  have hUV : crossoverArcSampledSupport (1+k n) (l n+1) V ⊆
      crossoverArcSampledSupport (1+k n) (l n+1) (Sₙ n) :=
    fun _ hi ↦ mem_crossoverArcSampledSupport.mpr (hVSₙ n (mem_crossoverArcSampledSupport.mp hi))
  refine hRec _ _ hUV h hK hJ (by unfold e; positivity) hh η (crossoverArcStepMark (Sₙ n))
    (crossoverArcStepMark (Sₙ n\V)) (fun j ↦ crossoverArcStepMark (cellₙ n j)) c hc
    ?_ (crossoverArcRestrictionWeight_sampledSupport (hVSₙ n))
    (crossoverArcRestrictionVelocity_sampledSupport (cellₙ n) (hCellₙ n) (hSubₙ n) h c hProf)
    (fun p hp ↦ ⟨hG p hp,hR p hp,fun j ↦ hB j p hp⟩)
  intro i hi
  exact indicator_of_notMem (fun hm ↦ hi (mem_crossoverArcSampledSupport.mpr (hPV hm))) _

end NHBandPoisson
