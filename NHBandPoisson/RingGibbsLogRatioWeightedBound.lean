module

public import NHBandPoisson.RingGibbsLogRatioCubeLipschitz

/-! The log-density change along a direction depends on the neighboring
squares at the sites where that direction is large. -/

@[expose] public noncomputable section

open Set
open scoped BigOperators

namespace NHBandPoisson

def ringNeighborSquare {L : ℕ} (x : Fin L → ℝ) (i : Fin L) : ℝ :=
  (x ((finRotate L).symm i))^2 + (x i)^2 + (x (finRotate L i))^2

theorem ringNeighborSquare_nonneg {L : ℕ} (x : Fin L → ℝ) (i : Fin L) :
    0 ≤ ringNeighborSquare x i := by unfold ringNeighborSquare; positivity

theorem exists_periodicScore_error_le_neighborSquare :
    ∃ C > (0 : ℝ), ∀ {L : ℕ} {q : ℝ}, 0 ≤ q → q ≤ 1 →
      ∀ (x : Fin L → ℝ) (i : Fin L), (∀ j, |x j| ≤ 1) →
        |periodicScore q x i - flatScoreLinear q L x i| ≤ C * ringNeighborSquare x i := by
  obtain ⟨C,hC,hErr⟩ := exists_localScore_quadratic_error
  refine ⟨C,hC,?_⟩
  intro L q hq hq' x i hCube
  let a := x ((finRotate L).symm i)
  let b := x i
  let c := x (finRotate L i)
  let r := max |a| (max |b| |c|)
  have ha : |a| ≤ r := le_max_left _ _
  have hb : |b| ≤ r := (le_max_left _ _).trans (le_max_right _ _)
  have hc : |c| ≤ r := (le_max_right _ _).trans (le_max_right _ _)
  have hr : 0 ≤ r := (abs_nonneg _).trans ha
  have hr' : r ≤ 1 := max_le (hCube _) (max_le (hCube _) (hCube _))
  have hSq : r^2 ≤ ringNeighborSquare x i := by
    have he (t : ℝ) : |t|^2 = t^2 := sq_abs _
    unfold r ringNeighborSquare a b c
    rcases max_cases |x ((finRotate L).symm i)| (max |x i| |x (finRotate L i)|) with h | h
    · rw [h.1,he]
      nlinarith only [sq_nonneg (x i),sq_nonneg (x (finRotate L i))]
    · rw [h.1]
      rcases max_cases |x i| |x (finRotate L i)| with h' | h'
      · rw [h'.1,he]
        nlinarith only [sq_nonneg (x ((finRotate L).symm i)),sq_nonneg (x (finRotate L i))]
      · rw [h'.1,he]
        nlinarith only [sq_nonneg (x ((finRotate L).symm i)),sq_nonneg (x i)]
  rw [periodicScore,flatScoreLinear_apply]
  exact (hErr q a b c r hq hq' hr hr' ha hb hc).trans (mul_le_mul_of_nonneg_left hSq hC.le)

set_option maxHeartbeats 6000000 in
theorem exists_ringGibbsLogRatio_cube_abs_sub_le_weighted :
    ∃ C > (0:ℝ), ∀ {L : ℕ} (q W M : ℝ), 0 ≤ q → q ≤ 1 → 0 ≤ W →
      ∀ H : RingIncrements L → ℝ,
        (∀ y z, H y-H z ≤ M*∑ i, |y.val i-z.val i|) →
        ∀ x y : RingIncrements L, (∀ i, |x.val i| ≤ 1) → (∀ i, |y.val i| ≤ 1) →
          |ringGibbsLogRatio q W H y-ringGibbsLogRatio q W H x| ≤
            W*C*(∑ i, |y.val i-x.val i| * (ringNeighborSquare x.val i + ringNeighborSquare y.val i)) +
              M*(∑ i, |y.val i-x.val i|) := by
  obtain ⟨C,hC,hScore⟩ := exists_periodicScore_error_le_neighborSquare
  refine ⟨C,hC,?_⟩
  intro L q W M hq hq' hW H hLip x y hx hy
  let v (i : Fin L) := y.val i-x.val i
  let z (t : ℝ) (i : Fin L) := x.val i+t*v i
  let F (t : ℝ) := periodicEnergy q (z t)-quadraticRingEnergy q (z t)
  let D (t : ℝ) (i : Fin L) := periodicScore q (z t) i-flatScoreLinear q L (z t) i
  have hDer (t : ℝ) : HasDerivAt F (∑ i, v i*D t i) t := by
    have h := (periodicEnergy_firstDerivative q x.val v t).sub
      (hasDerivAt_quadraticRingEnergy_along q x.val v t)
    rw [show (∑ i, v i*D t i) = (∑ i, v i*periodicScore q (z t) i)-
      (∑ i, v i*flatScoreLinear q L (z t) i) by simp only [D,mul_sub,Finset.sum_sub_distrib]]
    exact h
  have hBound (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      |∑ i, v i*D t i| ≤ C*(∑ i, |v i| * (ringNeighborSquare x.val i + ringNeighborSquare y.val i)) := by
    have hZ (i : Fin L) : |z t i| ≤ 1 := by
      have he : z t i = (1-t)*x.val i+t*y.val i := by unfold z v; ring
      rw [he]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
      exact (add_le_add (mul_le_mul_of_nonneg_left (hx i) (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left (hy i) ht.1)).trans_eq (by ring)
    have hs (j : Fin L) : (z t j)^2 ≤ (x.val j)^2+(y.val j)^2 := by
      have ht' := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
      have hd := mul_nonneg ht' (sq_nonneg (x.val j-y.val j))
      have hx' := mul_nonneg ht.1 (sq_nonneg (x.val j))
      have hy' := mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg (y.val j))
      dsimp [z,v]
      nlinarith only [hd,hx',hy']
    have hSq (i : Fin L) :
        ringNeighborSquare (z t) i ≤ ringNeighborSquare x.val i+ringNeighborSquare y.val i := by
      unfold ringNeighborSquare
      linarith only [hs ((finRotate L).symm i),hs i,hs (finRotate L i)]
    calc
      _ ≤ ∑ i, |v i * D t i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, C*(|v i| *(ringNeighborSquare x.val i+ringNeighborSquare y.val i)) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul,mul_left_comm]
        exact mul_le_mul_of_nonneg_left
          ((hScore hq hq' (z t) i hZ).trans (mul_le_mul_of_nonneg_left (hSq i) hC.le)) (abs_nonneg _)
      _ = _ := by rw [Finset.mul_sum]
  have hE := abs_sub_le_of_derivativeBound_on_segment (f:=F) (h:=1) zero_le_one
    (fun t ht ↦ ⟨_,hDer t,hBound t ht⟩)
  have h₀ : z 0 = x.val := by funext i; simp [z]
  have h₁ : z 1 = y.val := by funext i; simp [z,v]
  simp only [F,h₀,h₁,mul_one] at hE
  have hH : |H y-H x| ≤ M*∑ i, |v i| := by
    have hp := hLip y x
    have hn := hLip x y
    simp_rw [abs_sub_comm (x.val _)] at hn
    exact abs_le.mpr ⟨by linarith only [hn],hp⟩
  have he : ringGibbsLogRatio q W H y-ringGibbsLogRatio q W H x =
      -W*((periodicEnergy q y.val-quadraticRingEnergy q y.val)-
        (periodicEnergy q x.val-quadraticRingEnergy q x.val))+(H y-H x) := by
    unfold ringGibbsLogRatio
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_neg,abs_of_nonneg hW]
  exact (add_le_add (mul_le_mul_of_nonneg_left hE hW) hH).trans_eq (by unfold v; ring)

end NHBandPoisson
