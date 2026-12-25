module

public import NHBandPoisson.CrossoverCountVectorTransport
public import NHBandPoisson.MeasureSubcouplingExtension

/-! On count vectors, a large diagonal coupling mass and bounded
second moments control the expected count cost. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I]
local notation "V" => I→ℕ

def crossoverCountVectorSize (v : V) : ℝ := ∑ i,(v i:ℝ)

theorem crossoverCountVectorSize_nonneg (v : V) : 0≤crossoverCountVectorSize v :=
  Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

theorem crossoverCountVectorCost_le_size_add (u v : V) :
    crossoverCountVectorCost u v≤crossoverCountVectorSize u+crossoverCountVectorSize v := by
  unfold crossoverCountVectorCost crossoverCountVectorSize
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦
    (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg _)])

def crossoverCountDiagonalSubcoupling (A : Finset V) (μ ν : Measure V) : Measure (V×V) :=
  ∑ v∈A,min (μ {v}) (ν {v}) • Measure.dirac (v,v)

theorem crossoverCountDiagonalSubcoupling_spec
    (A : Finset V) (μ ν : Measure V) :
    let C := crossoverCountDiagonalSubcoupling A μ ν
    C.map Prod.fst≤μ ∧ C.map Prod.snd≤ν ∧
      C univ=∑ v∈A,min (μ {v}) (ν {v}) ∧ C {p | p.1≠p.2}=0 := by
  classical
  intro C
  have h₁ : C.map Prod.fst=∑ v∈A,min (μ {v}) (ν {v}) • Measure.dirac v := by
    unfold C crossoverCountDiagonalSubcoupling
    rw [Measure.map_finset_sum measurable_fst.aemeasurable]
    simp only [Measure.map_smul _ measurable_fst.aemeasurable,Measure.map_dirac' measurable_fst]
  have h₂ : C.map Prod.snd=∑ v∈A,min (μ {v}) (ν {v}) • Measure.dirac v := by
    unfold C crossoverCountDiagonalSubcoupling
    rw [Measure.map_finset_sum measurable_snd.aemeasurable]
    simp only [Measure.map_smul _ measurable_snd.aemeasurable,Measure.map_dirac' measurable_snd]
  have hDom (ρ : Measure V) (hρ : ∀ v,min (μ {v}) (ν {v})≤ρ {v}) :
      (∑ v∈A,min (μ {v}) (ν {v}) • Measure.dirac v)≤ρ := by
    calc
      _ ≤ ∑ v∈A,ρ {v} • Measure.dirac v := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        apply Measure.le_iff.mpr
        intro E hE
        simp only [Measure.smul_apply,smul_eq_mul]
        exact mul_le_mul' (hρ v) le_rfl
      _ = ρ.restrict (⋃ v∈A,({v}:Set V)) := by
        simp_rw [← Measure.restrict_singleton]
        rw [Measure.restrict_biUnion_finset _ (fun v ↦ measurableSet_singleton v)]
        · exact (Measure.sum_coe_finset A (fun v : V ↦ ρ.restrict {v})).symm
        · intro u hu v hv hne
          exact disjoint_singleton.mpr hne
      _ ≤ ρ := Measure.restrict_le_self
  have hDiag : MeasurableSet {p : V×V | p.1≠p.2} := MeasurableSet.of_discrete
  refine ⟨h₁ ▸ hDom μ (fun _ ↦ min_le_left _ _),h₂ ▸ hDom ν (fun _ ↦ min_le_right _ _),?_,?_⟩
  · simp [C,crossoverCountDiagonalSubcoupling,Measure.coe_finsetSum,Finset.sum_apply]
  · simp only [C,crossoverCountDiagonalSubcoupling,Measure.coe_finsetSum,Finset.sum_apply,
      Measure.smul_apply,Measure.dirac_apply' _ hDiag]
    simp

theorem exists_crossoverCountMomentTransport_of_diagonal
    (μ ν : Measure V) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (A : Finset V)
    {K : ℝ} (hK : 0<K) :
    ∃ Γ : Measure (V×V), Γ.map Prod.fst=μ ∧ Γ.map Prod.snd=ν ∧
      (∫⁻ p,crossoverCountTransportCost p ∂Γ) ≤
        ENNReal.ofReal (2*K)*(1-∑ v∈A,min (μ {v}) (ν {v}))+
          (∫⁻ v,ENNReal.ofReal ((crossoverCountVectorSize v)^2/K) ∂μ)+
          (∫⁻ v,ENNReal.ofReal ((crossoverCountVectorSize v)^2/K) ∂ν) := by
  classical
  let C := crossoverCountDiagonalSubcoupling A μ ν
  obtain ⟨hC₁,hC₂,hMass,hZero⟩ := crossoverCountDiagonalSubcoupling_spec A μ ν
  obtain ⟨Γ,hΓ₁,hΓ₂,_,hOff⟩ := exists_measureCoupling_extending_submeasure μ ν C hC₁ hC₂
  let S : Set (V×V) := {p | p.1≠p.2}
  let e : V→ℝ≥0∞ := fun v ↦ ENNReal.ofReal ((crossoverCountVectorSize v)^2/K)
  let b : V×V→ℝ≥0∞ := S.indicator (fun _ ↦ ENNReal.ofReal (2*K))
  have hS : MeasurableSet S := MeasurableSet.of_discrete
  have he : Measurable e := Measurable.of_discrete
  have hb : Measurable b := measurable_const.indicator hS
  have hE (v : V) : crossoverCountVectorSize v≤K+(crossoverCountVectorSize v)^2/K := by
    have hSize := crossoverCountVectorSize_nonneg v
    have h : crossoverCountVectorSize v-K≤(crossoverCountVectorSize v)^2/K :=
      (le_div_iff₀ hK).mpr (by
        nlinarith only [sq_nonneg (crossoverCountVectorSize v-K),mul_nonneg hSize hK.le])
    linarith only [h]
  have hP (p : V×V) : crossoverCountTransportCost p≤b p+e p.1+e p.2 := by
    by_cases h : p.1=p.2
    · simp [crossoverCountTransportCost,crossoverCountVectorCost,h]
    · have hReal := (crossoverCountVectorCost_le_size_add p.1 p.2).trans
        (show crossoverCountVectorSize p.1+crossoverCountVectorSize p.2≤
          2*K+(crossoverCountVectorSize p.1)^2/K+(crossoverCountVectorSize p.2)^2/K by
            linarith only [hE p.1,hE p.2])
      refine (ENNReal.ofReal_le_ofReal hReal).trans_eq ?_
      unfold b
      rw [indicator_of_mem (show p∈S from h),ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ⟨Γ,hΓ₁,hΓ₂,(lintegral_mono hP).trans ?_⟩
  have hInt₁ : (∫⁻ p,e p.1 ∂Γ)=∫⁻ v,e v ∂μ := by
    rw [← lintegral_map he measurable_fst,hΓ₁]
  have hInt₂ : (∫⁻ p,e p.2 ∂Γ)=∫⁻ v,e v ∂ν := by
    rw [← lintegral_map he measurable_snd,hΓ₂]
  have hMeas : Measurable (fun p : V×V ↦ b p+e p.1) := hb.add (he.comp measurable_fst)
  rw [lintegral_add_left hMeas (fun p ↦ e p.2),lintegral_add_left hb (fun p ↦ e p.1),hInt₁,hInt₂]
  have hbΓ : (∫⁻ p,b p ∂Γ)=ENNReal.ofReal (2*K)*Γ S := by
    unfold b
    rw [lintegral_indicator hS,lintegral_const,Measure.restrict_apply_univ]
  rw [hbΓ]
  exact add_le_add (add_le_add
    (mul_le_mul' le_rfl ((hOff S hS hZero).trans_eq (congrArg (fun m ↦ 1-m) hMass))) le_rfl) le_rfl

theorem exists_finset_crossoverCountVector_measure_gt (ν : Measure V)
    [IsProbabilityMeasure ν] {c : ℝ≥0∞} (hc : c<1) :
    ∃ A : Finset V,c<∑ v∈A,ν {v} := by
  classical
  let S (n : ℕ) := {v : V | ∀ i,v i≤n}
  have hFinite (n : ℕ) : (S n).Finite := Set.Finite.pi' (fun _ ↦ finite_Iic n)
  have hMono : Monotone S := fun _ _ h _ hv i ↦ (hv i).trans h
  have hUnion : (⋃ n,S n)=univ := by
    apply eq_univ_of_forall
    intro v
    refine mem_iUnion.mpr ⟨∑ i,v i,fun i ↦ ?_⟩
    exact Finset.single_le_sum (f:=v) (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hT : Tendsto (fun n ↦ ν (S n)) atTop (𝓝 1) := by
    have h := tendsto_measure_iUnion_atTop (μ:=ν) hMono
    rw [hUnion,measure_univ] at h
    exact h
  obtain ⟨n,hn⟩ := (hT.eventually_const_lt hc).exists
  let A := (hFinite n).toFinset
  have hRead : (⋃ v∈A,({v}:Set V))=S n := by
    ext v
    simp [A]
  refine ⟨A,?_⟩
  rw [← measure_biUnion_finset (s:=A) (f:=fun v : V ↦ ({v}:Set V)) (fun u _ v _ h ↦ disjoint_singleton.mpr h)
    (fun _ _ ↦ measurableSet_singleton _),hRead]
  exact hn

theorem eventually_exists_crossoverCountMomentTransport_of_atom_limits
    (μ : ℕ→Measure V) (ν : Measure V) [∀ n,IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (hAtom : ∀ v,Tendsto (fun n ↦ μ n {v}) atTop (𝓝 (ν {v}))) {B : ℝ} (hB : 0≤B)
    (hμ : ∀ n,(∫⁻ v,ENNReal.ofReal ((crossoverCountVectorSize v)^2) ∂μ n)≤ENNReal.ofReal B)
    (hν : (∫⁻ v,ENNReal.ofReal ((crossoverCountVectorSize v)^2) ∂ν)≤ENNReal.ofReal B)
    {α : ℝ} (hα : 0<α) :
    ∀ᶠ n in atTop,∃ Γ : Measure (V×V),Γ.map Prod.fst=μ n ∧ Γ.map Prod.snd=ν ∧
      (∫⁻ p,crossoverCountTransportCost p ∂Γ)≤ENNReal.ofReal α := by
  let K := (4*B+1)/α
  have hK : 0<K := by unfold K; positivity
  let d := min (1:ℝ) (α/(4*K))
  have hd : 0<d := lt_min zero_lt_one (by positivity)
  have hd₁ : d≤1 := min_le_left _ _
  have hdB : 2*K*d≤α/2 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (α/(4*K))) (show 0≤2*K by positivity)
    refine h.trans_eq ?_
    field_simp
    ring
  let c := ENNReal.ofReal (1-d)
  have hc : c<1 := by
    rw [← ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    linarith only [hd]
  obtain ⟨A,hA⟩ := exists_finset_crossoverCountVector_measure_gt ν hc
  have hT : Tendsto (fun n ↦ ∑ v∈A,min (μ n {v}) (ν {v})) atTop (𝓝 (∑ v∈A,ν {v})) := by
    simpa only [min_self] using
      (tendsto_finsetSum A (fun v _ ↦ (hAtom v).min (tendsto_const_nhds (x:=ν {v}))))
  filter_upwards [hT.eventually_const_lt hA] with n hn
  obtain ⟨Γ,hΓ₁,hΓ₂,hΓ⟩ := exists_crossoverCountMomentTransport_of_diagonal (μ n) ν A hK
  have hDiff : 1-c=ENNReal.ofReal d := by
    unfold c
    calc
      _ = ENNReal.ofReal 1-ENNReal.ofReal (1-d) := by rw [ENNReal.ofReal_one]
      _ = _ := by rw [← ENNReal.ofReal_sub 1 (sub_nonneg.mpr hd₁)]; congr 1; ring
  have hLoss : 1-∑ v∈A,min (μ n {v}) (ν {v})≤ENNReal.ofReal d :=
    (tsub_le_tsub_left hn.le 1).trans_eq hDiff
  have hMoment (ρ : Measure V)
      (hρ : (∫⁻ v,ENNReal.ofReal ((crossoverCountVectorSize v)^2) ∂ρ)≤ENNReal.ofReal B) :
      (∫⁻ v,ENNReal.ofReal ((crossoverCountVectorSize v)^2/K) ∂ρ)≤ENNReal.ofReal (B/K) := by
    have he : Measurable (fun v : V ↦ ENNReal.ofReal ((crossoverCountVectorSize v)^2)) := Measurable.of_discrete
    simp_rw [div_eq_inv_mul,ENNReal.ofReal_mul (inv_nonneg.mpr hK.le)]
    rw [lintegral_const_mul _ he]
    exact mul_le_mul' le_rfl hρ
  refine ⟨Γ,hΓ₁,hΓ₂,hΓ.trans ((add_le_add (add_le_add (mul_le_mul' le_rfl hLoss)
    (hMoment (μ n) (hμ n))) (hMoment ν hν)).trans ?_)⟩
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hBK : B/K≤α/4 := by
    apply (div_le_iff₀ hK).mpr
    unfold K
    have he : α/4*((4*B+1)/α)=B+1/4 := by field_simp
    rw [he]
    linarith
  linarith only [hdB,hBK]

end NHBandPoisson
