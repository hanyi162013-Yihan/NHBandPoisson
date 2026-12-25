module

public import NHBandPoisson.CrossoverArcInteriorGapReadout

/-! The ordered volume integral agrees with the iterated integration
of the two sums of adjacent gaps. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

private theorem integrableOn_orderedTimeSimplex_of_continuous {n : ℕ}
    {G : (Fin n→ℝ)→ℝ} (hG : Continuous G) (x d : ℝ) :
    IntegrableOn G (crossoverArcOrderedTimeSimplex n x d) :=
  (hG.continuousOn.integrableOn_compact isCompact_Icc).mono_set
    (crossoverArcOrderedTimeSimplex_subset_cube _ _ _)

private theorem continuous_interiorGapPayoff (n : ℕ) (F : ℝ→ℝ→ℝ)
    (hF : Continuous (Function.uncurry F)) (x a b : ℝ) :
    Continuous (fun t : (Fin (2*n)→ℝ) ↦ F
      (a+crossoverArcCyclicInteriorGapA n (Fin.cons x t))
      (b+crossoverArcCyclicInteriorGapB n (Fin.cons x t))) :=
  hF.comp
    ((continuous_const.add ((continuous_crossoverArcCyclicInteriorGapA n).comp
       (continuous_crossoverArc_cons_left x))).prodMk
      (continuous_const.add ((continuous_crossoverArcCyclicInteriorGapB n).comp
       (continuous_crossoverArc_cons_left x))))

theorem crossoverArcOrderedInteriorIntegral_eq_chronological (n : ℕ) (first d : ℝ)
    (F : ℝ→ℝ→ℝ) (hF : Continuous (Function.uncurry F))
    (x a b : ℝ) (hx : x=first+a+b) (hd : x≤d) :
    crossoverArcOrderedInteriorIntegral first d F (crossoverArcAlternatingGapWord n) a b =
      ∫ t in crossoverArcOrderedTimeSimplex (2*n) x d, F
        (a+crossoverArcCyclicInteriorGapA n (Fin.cons x t))
        (b+crossoverArcCyclicInteriorGapB n (Fin.cons x t)) := by
  induction n generalizing x a b with
  | zero =>
    have h : crossoverArcOrderedTimeSimplex 0 x d=univ := by
      ext t
      simp [crossoverArcOrderedTimeSimplex,Monotone]
    simp only [crossoverArcAlternatingGapWord,crossoverArcOrderedInteriorIntegral,
      crossoverArcCyclicInteriorGapA_zero,crossoverArcCyclicInteriorGapB_zero,add_zero]
    rw [show crossoverArcOrderedTimeSimplex (2*0) x d=univ from h,Measure.restrict_univ]
    change F a b=∫ _ : Fin 0→ℝ, F a b ∂Measure.pi (fun _ : Fin 0 ↦ volume)
    rw [Measure.pi_of_empty (fun _ : Fin 0 ↦ (volume:Measure ℝ)) 0,integral_dirac]
  | succ n ih =>
    let G (t : Fin (2*(n+1))→ℝ) := F
      (a+crossoverArcCyclicInteriorGapA (n+1) (Fin.cons x t))
      (b+crossoverArcCyclicInteriorGapB (n+1) (Fin.cons x t))
    have hG : Continuous G := continuous_interiorGapPayoff (n+1) F hF x a b
    have hGᵢ : IntegrableOn G (crossoverArcOrderedTimeSimplex (2*(n+1)) x d) :=
      integrableOn_orderedTimeSimplex_of_continuous hG _ _
    have hSlice :
        (∫ t in crossoverArcOrderedTimeSimplex (2*n+1+1) x d,G t) =
          ∫ y in x..d, ∫ t in crossoverArcOrderedTimeSimplex (2*n+1) y d,G (Fin.cons y t) :=
      crossoverArc_integral_orderedTimeSimplex_cons (n:=2*n+1) hd G hGᵢ
    change _ = ∫ t in crossoverArcOrderedTimeSimplex (2*n+1+1) x d,G t
    rw [hSlice]
    simp only [crossoverArcAlternatingGapWord,crossoverArcOrderedInteriorIntegral,
      Bool.false_eq_true,ite_false,ite_true,← hx]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hd] at hy
    let a' := a+(y-x)
    have hy' : first+a'+b=y := by dsimp only [a']; linarith
    change (∫ z in (first+a'+b)..d,
      crossoverArcOrderedInteriorIntegral first d F (crossoverArcAlternatingGapWord n) a'
        (b+(z-(first+a'+b)))) =
      ∫ t in crossoverArcOrderedTimeSimplex (2*n+1) y d,G (Fin.cons y t)
    have hGi : IntegrableOn (fun t : (Fin (2*n+1)→ℝ) ↦ G (Fin.cons y t))
        (crossoverArcOrderedTimeSimplex (2*n+1) y d) :=
      integrableOn_orderedTimeSimplex_of_continuous
        (hG.comp (continuous_crossoverArc_cons_left y)) _ _
    have hSlice' :
        (∫ t in crossoverArcOrderedTimeSimplex (2*n+1) y d,G (Fin.cons y t)) =
          ∫ z in y..d, ∫ t in crossoverArcOrderedTimeSimplex (2*n) z d,G (Fin.cons y (Fin.cons z t)) :=
      crossoverArc_integral_orderedTimeSimplex_cons (n:=2*n) hy.2 (fun t ↦ G (Fin.cons y t)) hGi
    rw [hy',hSlice']
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le hy.2] at hz
    dsimp only
    let b' := b+(z-y)
    have hz' : z=first+a'+b' := by dsimp only [a',b']; linarith
    rw [ih z a' b' hz' hz.2]
    apply setIntegral_congr_fun (measurableSet_crossoverArcOrderedTimeSimplex _ _ _)
    intro t _
    change F (a'+crossoverArcCyclicInteriorGapA n (Fin.cons z t))
        (b'+crossoverArcCyclicInteriorGapB n (Fin.cons z t))=
      G (Fin.cons y (Fin.cons z t))
    change _=F (a+crossoverArcCyclicInteriorGapA (n+1) (Fin.cons x (Fin.cons y (Fin.cons z t))))
      (b+crossoverArcCyclicInteriorGapB (n+1) (Fin.cons x (Fin.cons y (Fin.cons z t))))
    rw [crossoverArcCyclicInteriorGapA_cons_cons,crossoverArcCyclicInteriorGapB_cons_cons,Fin.cons_zero]
    simp only [a',b',add_assoc]

end NHBandPoisson
