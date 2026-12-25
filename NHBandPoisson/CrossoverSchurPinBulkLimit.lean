module

public import NHBandPoisson.CrossoverSchurPinBulkTranslation
public import NHBandPoisson.CrossoverSchurPinFourValues
public import NHBandPoisson.CrossoverRankTwoPinProbability
public import NHBandPoisson.CrossoverSourcePositiveActualShift

/-! At a nonzero bulk center the exact rank-two positive pin densities
converge on the entire complex plane in exponentially weighted L¹ in
probability. The two marks are centered about their midpoint. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal NNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "X" => C(unitInterval, Fin 2 → ℝ) × C(unitInterval, Fin 2 → Fin 2 → ℂ)
local notation "U[" l "]" => (GinibreHermitianComponent 2 → RingIncrements (l+1))

def crossoverRankTwoBulkPinError {l : ℕ} (W L : ℝ) (s z : ℂ) (v : U[l]) : ℝ :=
  ∫ u : ℂ, Real.exp (L*‖u‖) * |Real.exp (crossoverSourcePositiveShiftedExponent W s !![z,u;0,-z] v) -
    Real.exp (-crossoverSourcePositiveContinuumCost !![z,u;0,-z] (crossoverClosedTangentStatePath 2 l v))|

private theorem bulkPin_reconstruct {l : ℕ} {W : ℝ} (hW : 0 < W) (s z : ℂ) (v : U[l]) :
    let E := fun u : ℂ ↦ -crossoverSourcePositiveShiftedExponent W s !![z,u;0,-z] v
    ∀ u, crossoverSchurPinForm (crossoverSchurPinCoefficients (E ∘ crossoverSchurPinProbe)) u = E u := by
  intro E
  obtain ⟨p,a,b,_,h⟩ := exists_crossoverRankTwo_bulkPin_gaussian hW v
  let d := a*(-z)-b*z+(a-b)*(Real.sqrt (W*(l+1:ℝ)) * s)
  have hf (u : ℂ) : E u = E (-d) + p*Complex.normSq (u+d) := by
    dsimp only [E]
    linarith only [(h s z (-z)).1 u]
  exact fun u ↦ (crossoverSchurPinForm_of_square E _ _ _ hf u).1

private theorem continuumPin_reconstruct (x : X) (z : ℂ) :
    let E := fun u : ℂ ↦ crossoverSourcePositiveContinuumCost !![z,u;0,-z] x
    (∀ u, crossoverSchurPinForm (crossoverSchurPinCoefficients (E ∘ crossoverSchurPinProbe)) u = E u) ∧
      0 < crossoverSchurPinCoefficients (E ∘ crossoverSchurPinProbe) 3 := by
  intro E
  obtain ⟨p,m,V,hp,_,h,_⟩ := exists_integral_crossoverSourcePositiveContinuumWeight_rankTwo x
  have hh := crossoverSchurPinForm_of_square E _ _ _ (h z (-z))
  exact ⟨fun u ↦ (hh u).1,(hh 0).2.symm ▸ hp⟩

theorem tendsto_quadraticFrame_crossoverRankTwoBulkPinError_gt
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hWide : Tendsto W atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure 1 (l n) (q n) (W n) univ < ⊤)
    (s : ℕ → ℂ) (hs : ∀ᶠ n in atTop, ‖s n‖ ≤ 1) (z : ℂ) (L : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let μ n := ((crossoverQuadraticFrameArrayMeasure 1 (l n) (q n) (W n) (hFin n)).normalize :
      Measure U[l n])
    Tendsto (fun n ↦ (μ n).real {v | ε < crossoverRankTwoBulkPinError (W n) L (s n) z v}) atTop (𝓝 0) := by
  intro μ
  let A n := (crossoverQuadraticFrameArrayMeasure 1 (l n) (q n) (W n) (hFin n)).normalize
  let Y n := crossoverClosedTangentStatePath 2 (l n)
  let ν n := (A n).map (Y n)
  let : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (A n : Measure U[l n]))
  let T (i : Fin 4) := !![z,crossoverSchurPinProbe i;0,-z]
  let g (x : X) (i : Fin 4) := crossoverSourcePositiveContinuumCost (T i) x
  let f (n : ℕ) (v : U[l n]) (i : Fin 4) := -crossoverSourcePositiveShiftedExponent (W n) (s n) (T i) v
  have hg : Continuous g := continuous_pi fun i ↦ continuous_crossoverSourcePositiveContinuumCost (T i)
  have hq₀' : q₀ ≤ 1-δ := le_of_tendsto hQL (.of_forall hBulk)
  obtain ⟨_,_,_,Q,hQ,_⟩ := exists_tendsto_crossoverPositiveClippedLikelihoodTests_and_reference
    1 q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hWide hτ hRatio hFin
  have ht := isTightMeasureSet_of_isCompact_closure (hQ.isCompact_insert_range).closure
  apply tendsto_order.2
  refine ⟨fun _ hp ↦ .of_forall fun _ ↦ hp.trans_le measureReal_nonneg,?_⟩
  intro p hp
  obtain ⟨K,hK,hTail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
    (ENNReal.ofReal (p/3)) (ENNReal.ofReal_pos.mpr (by positivity))
  have hY (n : ℕ) : (μ n).real {v | Y n v ∉ K} ≤ p/3 := by
    change ((μ n) (Y n ⁻¹' Kᶜ)).toReal ≤ _
    rw [← Measure.map_apply (measurable_crossoverClosedTangentStatePath 2 (l n)) hK.isClosed.measurableSet.compl]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hTail (ν n : Measure X) ⟨ν n,mem_insert_of_mem _ (mem_range_self n),rfl⟩)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  obtain ⟨r,hr,hClose⟩ := exists_crossoverSchurPinFourValues_radius (g '' K) (hK.image hg)
    (by rintro _ ⟨x,_,rfl⟩; exact (continuumPin_reconstruct x z).2) L hε
  let B (n : ℕ) (i : Fin 4) := {v : U[l n] | r < |f n v i - g (Y n v) i|}
  have hB (i : Fin 4) : Tendsto (fun n ↦ (μ n).real (B n i)) atTop (𝓝 0) := by
    have hT : (T i).trace = 0 := by simp [T,Matrix.trace,Fin.sum_univ_two]
    have hh := tendsto_measureReal_crossoverSourcePositive_shiftedExponent_gt q hq₀ hδ hδ' hq hBulk
      hQL l hL W hW hWide hτ hRatio 1 hFin (T i) hT s hs hr
    have he (y t : ℝ) : |-y-t| = |y+t| := by rw [show -y-t = -(y+t) by ring,abs_neg]
    simpa only [B,f,g,Y,he] using hh
  have hSum : Tendsto (fun n ↦ ∑ i, (μ n).real (B n i)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ ↦ hB i)
  filter_upwards [hSum.eventually_le_const (show 0 < p/3 by positivity)] with n hn
  have inc : {v | ε < crossoverRankTwoBulkPinError (W n) L (s n) z v} ⊆
      {v | Y n v ∉ K} ∪ ⋃ i, B n i := by
    intro v hv
    by_contra hn
    have hx : Y n v ∈ K := by by_contra h; exact hn (Or.inl h)
    have hdist : dist (f n v) (g (Y n v)) ≤ r := by
      apply (dist_pi_le_iff hr.le).mpr
      intro i
      rw [Real.dist_eq]
      exact le_of_not_gt fun hi ↦ hn (Or.inr (mem_iUnion.mpr ⟨i,hi⟩))
    have hh := hClose _ _ ⟨_,hx,rfl⟩ hdist
    have h₁ (u : ℂ) := bulkPin_reconstruct (hW n) (s n) z v u
    have h₂ (u : ℂ) := (continuumPin_reconstruct (Y n v) z).1 u
    change ∀ u, crossoverSchurPinForm (crossoverSchurPinCoefficients (f n v)) u = _ at h₁
    change ∀ u, crossoverSchurPinForm (crossoverSchurPinCoefficients (g (Y n v))) u = _ at h₂
    simp_rw [h₁,h₂,neg_neg] at hh
    exact (not_lt_of_ge hh) hv
  exact ((measureReal_mono inc).trans ((measureReal_union_le _ _).trans
    (add_le_add (hY n) ((measureReal_iUnion_fintype_le (B n)).trans hn)))).trans_lt (by linarith)

/-- The full nonlinear normalized positive law inherits the weighted
pin replacement for the physical bulk exponent. -/
theorem tendsto_trueFrame_crossoverRankTwoBulkPinError_gt
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (hW : ∀ n, 0 < W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hτ : 0 < τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    (s : ℕ → ℂ) (hs : ∀ᶠ n in atTop, ‖s n‖ ≤ 1) (z : ℂ) (L : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ ginibreFrameNormalizedTrueTangentMeasure 1 (l n) (W n) (q n)
      {v | ε < crossoverRankTwoBulkPinError (W n) L (s n) z v}) atTop (𝓝 0) := by
  have hw n : 0 < (W n:ℝ) := by exact_mod_cast hW n
  let hFin n := ginibreFrameQuadraticTangentMeasure_mass_lt_top 1 (l n) hδ hδ' (hq n) (hBulk n) (hw n)
  apply tendsto_ginibreFrameNormalizedTrueTangentMeasure_of_quadratic_null 1 q hq₀ hδ hδ'
    hq hBulk hQL l W hL hW hWide hτ hRatio hFin
  exact tendsto_quadraticFrame_crossoverRankTwoBulkPinError_gt q hq₀ hδ hδ' hq hBulk hQL l hL
    (fun n ↦ (W n:ℝ)) hw hWide hτ hRatio hFin s hs z L hε

end NHBandPoisson
