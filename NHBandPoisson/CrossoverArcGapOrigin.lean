module

public import NHBandPoisson.CrossoverArcGapOrder

/-! The location of the first insertion is free through an interval
whose length is the part of the arc unused by the interior gaps. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

local notation "S" => ℝ×ℝ×ℝ

def crossoverArcOrderedInteriorIntegral (first d : ℝ) (F : ℝ→ℝ→ℝ) :
    List Bool → ℝ → ℝ → ℝ
  | [], a, b => F a b
  | second::rest, a, b =>
    let x := first+a+b
    ∫ y in x..d, if second then
      crossoverArcOrderedInteriorIntegral first d F rest a (b+(y-x))
    else crossoverArcOrderedInteriorIntegral first d F rest (a+(y-x)) b

theorem crossoverArcOrderedInteriorIntegral_eq_gapSteps (first d : ℝ) (F : ℝ→ℝ→ℝ)
    (words : List Bool) (a b : ℝ) :
    crossoverArcOrderedInteriorIntegral first d F words a b =
      crossoverArcGapSteps words (fun p ↦ F p.1 p.2.1) (a,b,d-(first+a+b)) := by
  induction words generalizing a b with
  | nil => rfl
  | cons second rest ih =>
    let x := first+a+b
    let G (p : S) := crossoverArcGapSteps rest (fun q ↦ F q.1 q.2.1) p
    let g (t : ℝ) := G (crossoverArcGapShift second (a,b,d-x) t)
    have hInt : (∫ y in x..d, g (y-x))=∫ t in (0:ℝ)..(d-x),g t := by
      have h := intervalIntegral.integral_comp_add_left (a:=0) (b:=d-x)
        (f:=fun y ↦ g (y-x)) x
      simpa only [add_zero,show x+(d-x)=d by ring,show ∀ t : ℝ, x+t-x=t by intros; ring]
        using h.symm
    change _ = ∫ t in (0:ℝ)..(d-x),g t
    rw [← hInt]
    unfold crossoverArcOrderedInteriorIntegral
    change (∫ y in x..d, _) = _
    apply intervalIntegral.integral_congr
    intro y _
    cases second <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · rw [ih]
      change G (a+(y-x),b,d-(first+(a+(y-x))+b))=G (a+(y-x),b,d-x-(y-x))
      rw [show d-(first+(a+(y-x))+b)=d-x-(y-x) by dsimp only [x]; ring]
    · rw [ih]
      change G (a,b+(y-x),d-(first+a+(b+(y-x))))=G (a,b+(y-x),d-x-(y-x))
      rw [show d-(first+a+(b+(y-x)))=d-x-(y-x) by dsimp only [x]; ring]

theorem crossoverArc_integral_gapOrigin_eq (words : List Bool) (F : ℝ→ℝ→ℝ)
    (hF : Continuous (Function.uncurry F)) (a b : ℝ) {d : ℝ} (hd : 0≤d) :
    (∫ x in (0:ℝ)..d, crossoverArcGapSteps words (fun p ↦ F p.1 p.2.1) (a,b,d-x)) =
      crossoverArcGapSteps words (fun p ↦ p.2.2*F p.1 p.2.1) (a,b,d) := by
  let U (p : S) := F p.1 p.2.1
  let V (p : S) := p.2.2*F p.1 p.2.1
  have hU : Continuous U := hF.comp (continuous_fst.prodMk continuous_snd.fst)
  change (∫ x in (0:ℝ)..d,crossoverArcGapSteps words U (a,b,d-x)) =
      crossoverArcGapSteps words V (a,b,d)
  induction words generalizing a b d with
  | nil =>
    simp [crossoverArcGapSteps, U, V, intervalIntegral.integral_const, smul_eq_mul]
  | cons second rest ih =>
    let G (q : ℝ×ℝ) :=
      crossoverArcGapSteps rest U (crossoverArcGapShift second (a,b,d-q.1) q.2)
    have hBase : Continuous (fun q : ℝ×ℝ ↦ (a,b,d-q.1)) :=
      continuous_const.prodMk (continuous_const.prodMk (continuous_const.sub continuous_fst))
    have hG : Continuous G := (continuous_crossoverArcGapSteps rest U hU).comp
      ((continuous_crossoverArcGapShift second).comp (hBase.prodMk continuous_snd))
    change (∫ x in (0:ℝ)..d, ∫ t in (0:ℝ)..(d-x), G (x,t)) =
      ∫ t in (0:ℝ)..d, crossoverArcGapSteps rest V (crossoverArcGapShift second (a,b,d) t)
    rw [crossoverArc_integral_triangle_swap G hG hd]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hd] at ht
    cases second
    · change (∫ x in (0:ℝ)..(d-t), crossoverArcGapSteps rest U (a+t,b,d-x-t)) =
        crossoverArcGapSteps rest V (a+t,b,d-t)
      simpa only [show ∀ x : ℝ, d-x-t=d-t-x by intros; ring] using
        ih (a+t) b (sub_nonneg.mpr ht.2)
    · change (∫ x in (0:ℝ)..(d-t), crossoverArcGapSteps rest U (a,b+t,d-x-t)) =
        crossoverArcGapSteps rest V (a,b+t,d-t)
      simpa only [show ∀ x : ℝ, d-x-t=d-t-x by intros; ring] using
        ih a (b+t) (sub_nonneg.mpr ht.2)

end NHBandPoisson
