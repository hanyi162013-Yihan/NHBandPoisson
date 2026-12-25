module

public import NHBandPoisson.CrossoverBulkDensityCalibration
public import Mathlib.Topology.Sequences

/-! Existence of moving-source limits along every subsequence implies
joint convergence at a fixed bulk source. Local Lipschitz tests then
fix the value from the weak limit. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace NHBandPoisson

private def interleave {α : Type*} (f g : ℕ → α) (n : ℕ) : α :=
  if n%2=0 then f (n/2) else g (n/2)

private theorem tendsto_interleave {α : Type*} {L : Filter α} {f g : ℕ → α}
    (hf : Tendsto f atTop L) (hg : Tendsto g atTop L) :
    Tendsto (interleave f g) atTop L := by
  have hHalf : Tendsto (fun n : ℕ ↦ n/2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro i
    exact eventually_atTop.mpr ⟨2*i,fun n hn ↦ by omega⟩
  intro U hU
  change ∀ᶠ n in atTop, interleave f g n∈U
  filter_upwards [(hf.comp hHalf).eventually hU,(hg.comp hHalf).eventually hU] with n hn hn'
  unfold interleave
  split <;> assumption

/-- If every simultaneous reindexing of the sizes and moving sources
has a limit, interleaving forces a common joint limit. -/
theorem exists_tendsto_crossoverMovingSource_joint {α β : Type*}
    [TopologicalSpace α] [FirstCountableTopology α] [TopologicalSpace β] [T2Space β]
    (F : ℕ → α → β) (x : α)
    (hSeq : ∀ (i : ℕ → ℕ) (a : ℕ → α), Tendsto i atTop atTop → Tendsto a atTop (𝓝 x) →
      ∃ p, Tendsto (fun n ↦ F (i n) (a n)) atTop (𝓝 p)) :
    ∃ p, Tendsto (fun z : ℕ × α ↦ F z.1 z.2) (atTop ×ˢ 𝓝 x) (𝓝 p) := by
  obtain ⟨p,hp⟩ := hSeq id (fun _ ↦ x) tendsto_id tendsto_const_nhds
  refine ⟨p,tendsto_iff_seq_tendsto.mpr ?_⟩
  intro u hu
  let i (n : ℕ) := (u n).1
  let a (n : ℕ) := (u n).2
  have hi : Tendsto i atTop atTop := tendsto_fst.comp hu
  have ha : Tendsto a atTop (𝓝 x) := tendsto_snd.comp hu
  obtain ⟨q,hq⟩ := hSeq (interleave id i) (interleave (fun _ ↦ x) a)
    (tendsto_interleave tendsto_id hi) (tendsto_interleave tendsto_const_nhds ha)
  have hE : Tendsto (fun n : ℕ ↦ 2*n) atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    exact eventually_atTop.mpr ⟨j,fun n hn ↦ by omega⟩
  have hO : Tendsto (fun n : ℕ ↦ 2*n+1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    exact eventually_atTop.mpr ⟨j,fun n hn ↦ by omega⟩
  have hQ : Tendsto (fun n ↦ F n x) atTop (𝓝 q) := by
    have h := hq.comp hE
    refine h.congr (fun n ↦ ?_)
    have h₁ : (2*n)%2=0 := by omega
    have h₂ : (2*n)/2=n := by omega
    simp only [Function.comp_apply,interleave,h₁,h₂,ite_true,id_eq]
  have hPQ : p=q := tendsto_nhds_unique hp hQ
  rw [hPQ]
  refine (hq.comp hO).congr (fun n ↦ ?_)
  have h₁ : (2*n+1)%2≠0 := by omega
  have h₂ : (2*n+1)/2=n := by omega
  simp only [Function.comp_apply,interleave,h₁,h₂,ite_false,i,a]

private theorem exists_lipschitz_density_bump (x : ℂ) {r : ℝ} (hr : 0<r) :
    ∃ φ : ℂ → ℝ, LipschitzWith 1 φ ∧ HasCompactSupport φ ∧
      tsupport φ⊆Metric.ball x r ∧ (∀ z, 0≤φ z ∧ φ z≤1) ∧ 0<∫ z, φ z := by
  let s := min (r/2) 1
  let φ (z : ℂ) := max 0 (s-dist z x)
  have hs : 0<s := lt_min (half_pos hr) zero_lt_one
  have hs' : s<r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hφ : LipschitzWith 1 φ := by
    apply (lipschitzWith_iff_dist_le_mul).mpr
    intro u v
    rw [NNReal.coe_one,one_mul,Real.dist_eq]
    have h₁ := abs_dist_sub_le u v x
    have h₂ : |(s-dist u x)-(s-dist v x)|≤dist u v := by
      have hE : (s-dist u x)-(s-dist v x)=-(dist u x-dist v x) := by ring
      rwa [hE,abs_neg]
    change |max 0 (s-dist u x)-max 0 (s-dist v x)|≤dist u v
    rw [max_comm 0 (s-dist u x),max_comm 0 (s-dist v x)]
    exact (abs_max_sub_max_le_abs _ _ _).trans h₂
  have hSub : Function.support φ⊆Metric.closedBall x s := by
    intro y hy
    apply Metric.mem_closedBall.mpr
    by_contra! hn
    exact hy (max_eq_left (by linarith only [hn]))
  have hc : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) hSub
  have hBound (z : ℂ) : 0≤φ z ∧ φ z≤1 :=
    ⟨le_max_left _ _,max_le zero_le_one
      ((sub_le_self _ dist_nonneg).trans (min_le_right _ _))⟩
  have hφx : 0<φ x := by simp [φ,hs]
  have hP := integral_pos_of_integrable_nonneg_nonzero hφ.continuous
    (hφ.continuous.integrable_of_hasCompactSupport (μ:=volume) hc) (fun z ↦ (hBound z).1) hφx.ne'
  exact ⟨φ,hφ,hc,(closure_minimal hSub Metric.isClosed_closedBall).trans
    (Metric.closedBall_subset_ball hs'),hBound,hP⟩

/-- A joint limit in the size and source variables is identified by weak
convergence against nonnegative bounded Lipschitz tests. -/
theorem crossoverMovingDensityCalibration {U : Set ℂ} (hU : IsOpen U) {x : ℂ} (hx : x∈U)
    (F : ℕ → ℂ → ℝ) (hF : ∀ n, Continuous (F n)) (p c : ℝ)
    (hJoint : Tendsto (fun z : ℕ × ℂ ↦ F z.1 z.2) (atTop ×ˢ 𝓝 x) (𝓝 p))
    (hWeak : ∀ φ : ℂ → ℝ, LipschitzWith 1 φ → HasCompactSupport φ → tsupport φ⊆U →
      (∀ z, 0≤φ z ∧ φ z≤1) →
        Tendsto (fun n ↦ ∫ z, φ z*F n z) atTop (𝓝 (c*∫ z, φ z))) :
    p=c := by
  apply eq_of_abs_sub_le_all
  intro ε hε
  have hLoc := hJoint.eventually (Metric.ball_mem_nhds p hε)
  obtain ⟨A,hA,B,hB,h⟩ := eventually_prod_iff.mp hLoc
  have hNear : {z | B z}∈𝓝 x := hB
  obtain ⟨r,hr,hrB⟩ := Metric.mem_nhds_iff.mp (inter_mem hNear (hU.mem_nhds hx))
  obtain ⟨φ,hφ,hComp,hS,hBd,hPos⟩ := exists_lipschitz_density_bump x hr
  have hW := hWeak φ hφ hComp (hS.trans (hrB.trans inter_subset_right)) hBd
  have hBounds : ∀ᶠ n in atTop, (p-ε)*(∫ z, φ z) ≤ (∫ z, φ z*F n z) ∧
      (∫ z, φ z*F n z) ≤ (p+ε)*(∫ z, φ z) := by
    filter_upwards [hA] with n hn
    have hInt : Integrable (fun z ↦ φ z*F n z) :=
      (hφ.continuous.mul (hF n)).integrable_of_hasCompactSupport hComp.mul_right
    have hφI : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hComp
    have hb (z : ℂ) : (p-ε)*φ z ≤ φ z*F n z ∧ φ z*F n z ≤ (p+ε)*φ z := by
      by_cases hz : φ z=0
      · simp [hz]
      · have hM : dist (F n z) p<ε :=
          h hn (hrB (hS (subset_closure (show z∈Function.support φ from hz)))).1
        rw [Real.dist_eq,abs_lt] at hM
        rw [mul_comm (p-ε),mul_comm (p+ε)]
        exact ⟨mul_le_mul_of_nonneg_left (by linarith only [hM.1]) (hBd z).1,
          mul_le_mul_of_nonneg_left (by linarith only [hM.2]) (hBd z).1⟩
    rw [← integral_const_mul,← integral_const_mul]
    exact ⟨integral_mono (hφI.const_mul _) hInt (fun z ↦ (hb z).1),
      integral_mono hInt (hφI.const_mul _) (fun z ↦ (hb z).2)⟩
  have hLow := ge_of_tendsto hW (hBounds.mono fun _ hn ↦ hn.1)
  have hHigh := le_of_tendsto hW (hBounds.mono fun _ hn ↦ hn.2)
  have h₁ := le_of_mul_le_mul_right hLow hPos
  have h₂ := le_of_mul_le_mul_right hHigh hPos
  exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩

end NHBandPoisson
