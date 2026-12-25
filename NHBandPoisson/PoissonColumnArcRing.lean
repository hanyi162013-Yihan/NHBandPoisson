module

public import NHBandPoisson.PoissonColumnArc
public import NHBandPoisson.PoissonColumnArcOpen

/-! Section 6.2, equation (6.9) on the ring. A cyclic relabeling places
the selected block in the interior of the arc. The ambient test matrix
and the restricted column are relabeled by the same equivalence. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

theorem poisson_arc_actions_ring {W L : ℕ} (hw : 0 < W) (hL : 3 ≤ L)
    (w : ℂ) {c ε B : ℝ} (hc : 0<c) (hc' : c≤1) (hε : 0<ε) (hε' : ε≤2)
    (hB : 1≤B) (hbound : 3*directionBound c ≤ B)
    (hreg : ∀ i : Site W L, ∀ a : Fin L, matrixLaw W L
      {X | 1-c < periodicColumnEnergy w (revisedCoreColumn X w i) a} ≤ ENNReal.ofReal (ε^3)) :
    PoissonArcActions (matrixLaw W L) Adjacent w ε B := by
  intro i a I _ A hT hA
  obtain ⟨P,b,k,hb,rfl,rfl⟩ := exists_directionRingArc hL a i
  let v := directionColumn (P.site W) k b w
  let u (X : BandMatrix W L) := revisedCoreColumn X w (P.site W k)
  let V (X : BandMatrix W L) := poissonArcWindow Adjacent (P.block b) (u X)
  let T (X : BandMatrix W L) := P.directionTest hb (A X)
  have hnorm (X) : ‖v X‖ = ‖V X‖ := by
    have he : ‖v X‖^2 = ‖V X‖^2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact (P.directionEquiv W hb).sum_comp (fun j ↦ ‖V X j‖^2)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he
  have hEnergy (X) : directionEnergy w (v X) = periodicColumnEnergy w (u X) (P.block b) := by
    rw [directionEnergy, hnorm,
      show ‖V X‖^2 = _ from directionRingWindow_sq hw hL (P.block b) (u X)]
    rfl
  have hAct (X) : (T X).toEuclideanLin (v X) = (A X).toEuclideanLin (V X) := by
    ext l : 1
    exact (P.directionEquiv W hb).sum_comp (fun j ↦ A X l j * V X j)
  have hTail : RevisedCoreTail (matrixLaw W L) W T ε B := by
    constructor
    · apply Measurable.of_eval_matrix
      intro l j
      exact hT.1.eval_matrix (i:=l) (j:=P.directionEquiv W hb j)
    · simpa only [T,revisedCoreHS,P.directionTest_mass] using hT.2
  have hRows : RevisedCoreUsesRows {P.block b}ᶜ T :=
    fun X Y h ↦ congrArg (P.directionTest hb) (hA X Y h)
  have hReg : matrixLaw W L {X | 1-c < directionEnergy w (v X)} ≤ ENNReal.ofReal (ε^3) := by
    simp_rw [hEnergy]
    exact hreg _ _
  have h := poisson_arc_action hw w hc hc' hε hε' hB hbound
    (directionRefresh_matrixLaw (P.block b)) v (measurable_directionColumn _ _ _ _)
    (P.directionLine hw k hb w) hReg T hTail hRows
  simp_rw [hAct,hnorm] at h
  exact h

end NHBandPoisson
