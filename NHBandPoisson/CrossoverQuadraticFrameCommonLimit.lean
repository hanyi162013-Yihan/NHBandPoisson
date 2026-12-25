module

public import NHBandPoisson.CrossoverQuadraticFrameAllRankLimit

/-! The fixed-rank quadratic reference has the same limiting finite
measure for every sequence with the prescribed bulk center and aspect ratio. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)

private def alternate {α : Type*} (f g : ℕ→α) (n : ℕ) : α :=
  if n%2=0 then f (n/2) else g (n/2)

private theorem tendsto_alternate {α : Type*} {F : Filter α} {f g : ℕ→α}
    (hf : Tendsto f atTop F) (hg : Tendsto g atTop F) : Tendsto (alternate f g) atTop F := by
  have hHalf : Tendsto (fun n : ℕ ↦ n/2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro i
    exact eventually_atTop.mpr ⟨2*i,fun n hn ↦ by omega⟩
  intro U hU
  change ∀ᶠ n in atTop,alternate f g n∈U
  filter_upwards [(hf.comp hHalf).eventually hU,(hg.comp hHalf).eventually hU] with n hn hn'
  unfold alternate
  split <;> assumption

set_option maxHeartbeats 5100000 in
theorem exists_crossoverQuadraticFrameCommonLimit (k : ℕ)
    {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hδ : 0<δ) (hqδ : q₀≤1-δ) (hτ : 0<τ) :
    ∃ A : FiniteMeasure X[k+1], A≠0 ∧
      ∀ (q : ℕ→ℝ), (∀ n,0≤q n) → (∀ n,q n≤1-δ) → Tendsto q atTop (𝓝 q₀) →
      ∀ (l : ℕ→ℕ),Tendsto l atTop atTop →
      ∀ (W : ℕ→ℝ),(∀ n,0<W n) → Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ) →
      ∀ hFin : ∀ n,ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ<⊤,
      Tendsto (fun n ↦ crossoverQuadraticFramePathMeasure k (l n) (q n) (W n) (hFin n)) atTop (𝓝 A) := by
  let q' (_ : ℕ) := q₀
  let l' (n : ℕ) := n
  let W' (n : ℕ) := (n+1:ℝ)/τ
  have hq' (n : ℕ) : 0≤q' n := hq₀
  have hq'δ (n : ℕ) : q' n≤1-δ := hqδ
  have hW' (n : ℕ) : 0<W' n := div_pos (by positivity) hτ
  have hRatio' : Tendsto (fun n ↦ (l' n+1:ℝ)/W' n) atTop (𝓝 τ) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    change τ=(n+1:ℝ)/((n+1:ℝ)/τ)
    rw [div_div_eq_mul_div,mul_comm, mul_div_cancel_right₀ _ (by positivity : (n+1:ℝ)≠0)]
  have hδ' : δ≤1 := by linarith only [hq₀,hqδ]
  have hq₀' : q₀<1 := by linarith only [hqδ,hδ]
  obtain ⟨A,hA,hLim⟩ := exists_limit_crossoverQuadraticFramePathMeasure q' hq₀ hq₀' hδ hδ' hq' hq'δ
    tendsto_const_nhds l' tendsto_id W' hW' hτ hRatio' k
  refine ⟨A,hA,?_⟩
  intro q hq hqδSeq hqLim l hl W hW hRatio hFin
  let Q := alternate q' q
  let L := alternate l' l
  let V := alternate W' W
  have hQ (n : ℕ) : 0≤Q n := by unfold Q alternate; split; exacts [hq' (n/2),hq (n/2)]
  have hQδ (n : ℕ) : Q n≤1-δ := by unfold Q alternate; split; exacts [hq'δ (n/2),hqδSeq (n/2)]
  have hV (n : ℕ) : 0<V n := by unfold V alternate; split; exacts [hW' (n/2),hW (n/2)]
  have hR : Tendsto (fun n ↦ (L n+1:ℝ)/V n) atTop (𝓝 τ) := by
    refine (tendsto_alternate hRatio' hRatio).congr fun n ↦ ?_
    by_cases h : n%2=0 <;> simp [L,V,alternate,h]
  obtain ⟨B,_,hB⟩ := exists_limit_crossoverQuadraticFramePathMeasure Q hq₀ hq₀' hδ hδ' hQ hQδ
    (tendsto_alternate tendsto_const_nhds hqLim) L (tendsto_alternate tendsto_id hl)
    V hV hτ hR k
  have hFin' (n : ℕ) : ginibreFrameQuadraticTangentMeasure k (L n) (Q n) (V n) univ<⊤ := by
    obtain ⟨C,hC,H⟩ := exists_ginibreFrameQuadraticTangentMeasure_univ_le (H:=(L n+1:ℝ)/V n) hδ hδ' k
    exact (H (hQ n) (hQδ n) (hV n) le_rfl).trans_lt (lt_top_iff_ne_top.mpr hC)
  have hE : Tendsto (fun n : ℕ ↦ 2*n) atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    exact eventually_atTop.mpr ⟨j,fun n hn ↦ by omega⟩
  have hO : Tendsto (fun n : ℕ ↦ 2*n+1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    exact eventually_atTop.mpr ⟨j,fun n hn ↦ by omega⟩
  have hEven (n : ℕ) :
      (L (2*n),Q (2*n),V (2*n))=(l' n,q' n,W' n) := by
    have h₁ : (2*n)%2=0 := by omega
    have h₂ : (2*n)/2=n := by omega
    simp only [L,Q,V,alternate,h₁,h₂,ite_true]
  have hOdd (n : ℕ) :
      (L (2*n+1),Q (2*n+1),V (2*n+1))=(l n,q n,W n) := by
    have h₁ : (2*n+1)%2≠0 := by omega
    have h₂ : (2*n+1)/2=n := by omega
    simp only [L,Q,V,alternate,h₁,h₂,ite_false]
  have hFinish (p : ℕ×ℝ×ℝ) (h : ginibreFrameQuadraticTangentMeasure k p.1 p.2.1 p.2.2 univ<⊤)
      (p' : ℕ×ℝ×ℝ) (h' : ginibreFrameQuadraticTangentMeasure k p'.1 p'.2.1 p'.2.2 univ<⊤)
      (he : p=p') :
      crossoverQuadraticFramePathMeasure k p.1 p.2.1 p.2.2 h=
        crossoverQuadraticFramePathMeasure k p'.1 p'.2.1 p'.2.2 h' := by
    subst p'
    rfl
  have hFin'' (n : ℕ) : ginibreFrameQuadraticTangentMeasure k (l' n) (q' n) (W' n) univ<⊤ := by
    have hh := hFin' (2*n)
    have he := hEven n
    rw [Prod.mk.injEq,Prod.mk.injEq] at he
    rw [he.1,he.2.1,he.2.2] at hh
    exact hh
  have hbEven := ((hB hFin').1.comp hE).congr fun n ↦ hFinish _ _ _ (hFin'' n) (hEven n)
  have hbOdd := ((hB hFin').1.comp hO).congr fun n ↦ hFinish _ _ _ (hFin n) (hOdd n)
  exact (tendsto_nhds_unique (hLim hFin'').1 hbEven) ▸ hbOdd

end NHBandPoisson
