module

public import NHBandPoisson.CrossoverCompactBridgeCubicGrid
public import NHBandPoisson.GinibreSpectralBridgeClosedSupport

/-! The pinned endpoint is the identity and can be included in
continuous tests of the finite observation grid. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)

def crossoverAppendPinnedEndpoint {G : Type*} [One G] {r : ℕ}
    (g : Fin (r+1)→G) : Fin (r+2)→G :=
  Fin.lastCases 1 g

theorem continuous_crossoverAppendPinnedEndpoint {G : Type*} [TopologicalSpace G]
    [One G] (r : ℕ) : Continuous (crossoverAppendPinnedEndpoint (G:=G) (r:=r)) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa only [crossoverAppendPinnedEndpoint,Fin.lastCases_last] using
      (continuous_const : Continuous (fun _ : Fin (r+1)→G ↦ (1:G)))
  · simpa only [crossoverAppendPinnedEndpoint,Fin.lastCases_castSucc] using
      (continuous_apply j : Continuous (fun g : Fin (r+1)→G ↦ g j))

theorem ae_crossoverCompactFreeHeatGrid_append_pinned {k l r : ℕ} (t : ℝ)
    (v : Fin (r+2)→unitInterval) (hv : v (Fin.last (r+1))=1) :
    ∀ᵐ x ∂ginibreSpectralHeatBridge k t l,
      crossoverCompactFreeHeatGrid v x =
        crossoverAppendPinnedEndpoint (crossoverCompactFreeHeatGrid (v ∘ Fin.castSucc) x) := by
  filter_upwards [ae_ginibreSpectralHeatBridge_product_one k t l] with x hx
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · change crossoverCompactFreeHeatGrid v x (Fin.last (r+1))=
      Fin.lastCases 1 (crossoverCompactFreeHeatGrid (v ∘ Fin.castSucc) x) (Fin.last (r+1))
    rw [Fin.lastCases_last]
    change ginibreGroupIntervalProduct x 0 (crossoverBlockGridIndex (l+1) 1 (v (Fin.last (r+1)))*1)=1
    rw [hv,crossoverBlockGridIndex_one,Nat.div_one,Nat.mul_one,ginibreGroupIntervalProduct_prefix x le_rfl]
    exact hx
  · simp only [crossoverAppendPinnedEndpoint,Fin.lastCases_castSucc]
    rfl

theorem tendsto_crossoverCompactBridgeCubicGrid_add_endpoint {k : ℕ}
    (l : ℕ→ℕ) (t : ℕ→ℝ) {r : ℕ} (v : Fin (r+2)→unitInterval)
    (hv : v (Fin.last (r+1))=1) (c : ∀ n,(Fin (l n+1)→G[k])→ℂ)
    (g : C(Fin (r+2)→G[k],ℂ)) :
    let μ n := ginibreSpectralHeatBridge k (t n) (l n)
    let u n (x : Fin (l n+1)→G[k]) := crossoverCompactFreeHeatGrid (v ∘ Fin.castSucc) x
    let U n (x : Fin (l n+1)→G[k]) := crossoverCompactFreeHeatGrid v x
    let g' := g.comp ⟨crossoverAppendPinnedEndpoint,continuous_crossoverAppendPinnedEndpoint r⟩
    Tendsto (fun n ↦ (∫ x,c n x*g' (u n x) ∂μ n)-
      (∫ x,c n x ∂μ n)*(∫ x,g' (u n x) ∂μ n)) atTop (𝓝 0) →
    Tendsto (fun n ↦ (∫ x,c n x*g (U n x) ∂μ n)-
      (∫ x,c n x ∂μ n)*(∫ x,g (U n x) ∂μ n)) atTop (𝓝 0) := by
  intro μ u U g' h
  refine h.congr fun n ↦ ?_
  have hEq : ∀ᵐ x ∂μ n,g' (u n x)=g (U n x) := by
    filter_upwards [ae_crossoverCompactFreeHeatGrid_append_pinned (k:=k) (l:=l n) (t n) v hv] with x hx
    exact congrArg g hx.symm
  have hProd : ∀ᵐ x ∂μ n,c n x*g' (u n x)=c n x*g (U n x) :=
    hEq.mono fun x hx ↦ by rw [hx]
  rw [integral_congr_ae hEq,integral_congr_ae hProd]

end NHBandPoisson
