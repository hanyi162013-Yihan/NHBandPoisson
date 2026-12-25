module

public import NHBandPoisson.CrossoverArcCutFibreIntegral
public import NHBandPoisson.CrossoverArcCutBridgeSpan
public import NHBandPoisson.CrossoverArcCyclicConfigurationCoefficient

/-! Both chronological sectors combine into one exterior heat span
over the common ordered interior tuple. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

local notation "Y[" n "]" => (Fin (2*n+1)→ℝ)
local notation "V[" n "]" => (Fin (2*(n+1))→ℝ)

def crossoverArcCyclicInteriorGapB (n : ℕ) (t : Y[n]) : ℝ :=
  t (Fin.last (2*n))-t 0-crossoverArcCyclicInteriorGapA n t

theorem continuous_crossoverArcCyclicInteriorGapB (n : ℕ) :
    Continuous (crossoverArcCyclicInteriorGapB n) := by
  change Continuous (fun t : Y[n] ↦ t (Fin.last (2*n))-t 0-crossoverArcCyclicInteriorGapA n t)
  exact ((continuous_apply (Fin.last (2*n))).sub (continuous_apply 0)).sub
    (continuous_crossoverArcCyclicInteriorGapA n)

theorem crossoverArc_chronologicalCut_heat_sum_eq_interior (n : ℕ) (k : ℝ→ℝ)
    (hk : Continuous k) (hp : Function.Periodic k 1) {d : ℝ} (hd : d≤1) :
    (∫ u in crossoverArcChronologicalCut n false d,k (1/2+crossoverArcOrderedBridgeSpan false u))+
      (∫ u in crossoverArcChronologicalCut n true d,k (1/2+crossoverArcOrderedBridgeSpan true u)) =
      ∫ t in crossoverArcOrderedTimeSimplex (2*n+1) 0 d,
        crossoverArcHeatSpan k (crossoverArcCyclicInteriorGapA n t) (crossoverArcCyclicInteriorGapB n t) := by
  let A := crossoverArcCyclicInteriorGapA n
  let B := crossoverArcCyclicInteriorGapB n
  let F (reverse : Bool) (u : V[n]) := k (1/2+crossoverArcOrderedBridgeSpan reverse u)
  let G (t : Y[n]) (y : ℝ) := k (1/2+A t+(y-t (Fin.last (2*n))))
  let U (t : Y[n]) := ∫ y in t (Fin.last (2*n))..1,G t y
  let L (t : Y[n]) := ∫ y in (0:ℝ)..t 0,G t y
  have hF (reverse : Bool) : IntegrableOn (F reverse) (crossoverArcChronologicalCut n reverse d) :=
    ((hk.comp (continuous_const.add (continuous_crossoverArcOrderedBridgeSpan reverse)
      )).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      (fun u hu ↦ crossoverArcOrderedTimeSimplex_subset_cube _ _ _ hu.1)
  have hG : Continuous (Function.uncurry G) := hk.comp
    ((continuous_const.add ((continuous_crossoverArcCyclicInteriorGapA n).comp continuous_fst)).add
      (continuous_snd.sub ((continuous_apply (Fin.last (2*n))).comp continuous_fst)))
  have hU (t : Y[n]) : U t=∫ y in (0:ℝ)..(1-t (Fin.last (2*n))),G t (1-y) := by
    simpa only [sub_sub_cancel,sub_zero] using
      (intervalIntegral.integral_comp_sub_left (G t) (a:=0) (b:=1-t (Fin.last (2*n))) 1).symm
  have hUc : Continuous U := by
    rw [funext hU]
    have hMap : Continuous (fun p : Y[n]×ℝ ↦ (p.1,1-p.2)) :=
      continuous_fst.prodMk (continuous_const.sub continuous_snd)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f:=fun t y ↦ G t (1-y)) (hG.comp hMap)
      (continuous_const.sub (continuous_apply _))
  have hLc : Continuous L := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    hG (continuous_apply 0)
  have hSupport := crossoverArcOrderedTimeSimplex_subset_cube (2*n+1) 0 d
  have hUi : IntegrableOn U (crossoverArcOrderedTimeSimplex (2*n+1) 0 d) :=
    (hUc.continuousOn.integrableOn_compact isCompact_Icc).mono_set hSupport
  have hLi : IntegrableOn L (crossoverArcOrderedTimeSimplex (2*n+1) 0 d) :=
    (hLc.continuousOn.integrableOn_compact isCompact_Icc).mono_set hSupport
  change (∫ u in crossoverArcChronologicalCut n false d,F false u)+
    (∫ u in crossoverArcChronologicalCut n true d,F true u)=_
  rw [crossoverArc_integral_chronologicalCut_snoc d _ (hF false),
    crossoverArc_integral_chronologicalCut_cons hd _ (hF true)]
  have hUpper : (∫ t in crossoverArcOrderedTimeSimplex (2*n+1) 0 d,
      ∫ y in Icc (t (Fin.last (2*n))) 1,F false (Fin.snoc t y)) =
      ∫ t in crossoverArcOrderedTimeSimplex (2*n+1) 0 d,U t := by
    apply setIntegral_congr_fun (measurableSet_crossoverArcOrderedTimeSimplex _ _ _)
    intro t ht
    change (∫ y in Icc (t (Fin.last (2*n))) 1,F false (Fin.snoc t y)) = U t
    have hEq : (∫ y in Icc (t (Fin.last (2*n))) 1,F false (Fin.snoc t y))=
        ∫ y in Icc (t (Fin.last (2*n))) 1,G t y := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro y hy
      have hCut := (crossoverArcChronologicalCut_snoc n d t y).mpr ⟨ht,hy⟩
      change k (1/2+crossoverArcOrderedBridgeSpan (n:=n+1) false (Fin.snoc t y))=
        k (1/2+crossoverArcCyclicInteriorGapA n t+(y-t (Fin.last (2*n))))
      rw [crossoverArcOrderedBridgeSpan_snoc n t y hCut.1.2,add_assoc]
    rw [hEq,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
      ((ht.2 (Fin.last (2*n))).2.trans hd)]
  have hLower : (∫ t in crossoverArcOrderedTimeSimplex (2*n+1) 0 d,
      ∫ y in Icc 0 (t 0),F true (Fin.cons y t)) =
      ∫ t in crossoverArcOrderedTimeSimplex (2*n+1) 0 d,L t := by
    apply setIntegral_congr_fun (measurableSet_crossoverArcOrderedTimeSimplex _ _ _)
    intro t ht
    change (∫ y in Icc 0 (t 0),F true (Fin.cons y t)) = L t
    have hEq : (∫ y in Icc 0 (t 0),F true (Fin.cons y t))=
        ∫ y in Icc 0 (t 0),G t y := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro y hy
      have hCut := (crossoverArcChronologicalCut_cons n hd t y).mpr ⟨ht,hy⟩
      change k (1/2+crossoverArcOrderedBridgeSpan (n:=n+1) true (Fin.cons y t))=
        k (1/2+crossoverArcCyclicInteriorGapA n t+(y-t (Fin.last (2*n))))
      rw [crossoverArcOrderedBridgeSpan_cons n t y hCut.1.2,add_assoc]
    rw [hEq,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (ht.2 0).1]
  rw [hUpper,hLower,← integral_add hUi hLi]
  apply setIntegral_congr_fun (measurableSet_crossoverArcOrderedTimeSimplex _ _ _)
  intro t _
  change U t+L t=crossoverArcHeatSpan k (A t) (B t)
  rw [add_comm]
  exact crossoverArc_cyclicExteriorHeatGap_eq k hk hp
    (u:=t 0) (v:=t (Fin.last (2*n))) (a:=A t) (b:=B t) (by dsimp only [B,crossoverArcCyclicInteriorGapB,A]; ring)

end NHBandPoisson
