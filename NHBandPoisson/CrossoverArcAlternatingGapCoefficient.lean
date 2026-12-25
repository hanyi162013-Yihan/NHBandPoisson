module

public import NHBandPoisson.CrossoverArcGapOrder
public import NHBandPoisson.CrossoverArcCyclicExteriorHeatGap

/-! The two interleaved families of interior gaps have independent
Dirichlet factors after they are grouped by their sums. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

local notation "S" => ℝ×ℝ×ℝ

def crossoverArcAlternatingGapWord : ℕ→List Bool
  | 0 => []
  | n+1 => false::true::crossoverArcAlternatingGapWord n

theorem crossoverArcAlternatingGapWord_perm (n : ℕ) :
    (crossoverArcAlternatingGapWord n).Perm (List.replicate n false++List.replicate n true) := by
  apply List.perm_iff_count.mpr
  intro a
  cases a <;> induction n <;>
    simp_all [crossoverArcAlternatingGapWord,List.count_append,List.count_replicate]

theorem crossoverArcGapSteps_grouped (m n : ℕ) (F : S→ℝ) (hF : Continuous F)
    {d : ℝ} (hd : 0≤d) :
    crossoverArcGapSteps (List.replicate (m+1) false++List.replicate (n+1) true) F (0,0,d) =
      ∫ a in (0:ℝ)..d, (a^m/(m.factorial:ℝ))*
        (∫ b in (0:ℝ)..(d-a), (b^n/(n.factorial:ℝ))*F (a,b,d-a-b)) := by
  let G := crossoverArcGapSteps (List.replicate (n+1) true) F
  have hG : Continuous G := continuous_crossoverArcGapSteps _ F hF
  rw [crossoverArcGapSteps_append,crossoverArcGapSteps_replicate_false]
  have hₒ : Continuous (fun x : ℝ ↦ G (x,0,0+d-x)) :=
    hG.comp (continuous_id.prodMk (continuous_const.prodMk (continuous_const.sub continuous_id)))
  rw [crossoverArcGapSumIntegral_succ m _ hₒ 0 hd]
  simp only [zero_add]
  apply intervalIntegral.integral_congr
  intro a ha
  rw [uIcc_of_le hd] at ha
  have hᵢ : Continuous (fun y : ℝ ↦ F (a,y,0+(d-a)-y)) :=
    hF.comp (continuous_const.prodMk (continuous_id.prodMk (continuous_const.sub continuous_id)))
  have h := crossoverArcGapSteps_replicate_true (n+1) F a 0 (d-a)
  rw [crossoverArcGapSumIntegral_succ n _ hᵢ 0 (sub_nonneg.mpr ha.2)] at h
  simp only [zero_add] at h
  change (a^m/(m.factorial:ℝ))*G (a,0,d-a) = _
  exact congrArg ((a^m/(m.factorial:ℝ))*·) h

theorem crossoverArcShortArcCoefficient_succ_eq_alternatingGaps (m : ℕ)
    (k : ℝ→ℝ) (hk : Continuous k) {d : ℝ} (hd : 0≤d) :
    crossoverArcShortArcCoefficient k d (m+1) =
      crossoverArcGapSteps (crossoverArcAlternatingGapWord (m+1))
        (fun p ↦ p.2.2*crossoverArcHeatSpan k p.1 p.2.1) (0,0,d) := by
  let F (p : S) := p.2.2*crossoverArcHeatSpan k p.1 p.2.1
  have hF : Continuous F := continuous_snd.snd.mul
    ((continuous_crossoverArcHeatSpan hk).comp (continuous_fst.prodMk continuous_snd.fst))
  change _ = crossoverArcGapSteps _ F _
  rw [crossoverArcGapSteps_eq_of_perm (crossoverArcAlternatingGapWord_perm (m+1)) F hF _ hd,
    crossoverArcGapSteps_grouped m m F hF hd]
  let c : ℝ := (m.factorial:ℝ)⁻¹
  let G (a : ℝ) := ∫ b in (0:ℝ)..(d-a), b^m*(d-a-b)*crossoverArcHeatSpan k a b
  have hInner (a : ℝ) :
      (∫ b in (0:ℝ)..(d-a), (b^m/(m.factorial:ℝ))*F (a,b,d-a-b))=c*G a := by
    change _ = c*(∫ b in (0:ℝ)..(d-a), b^m*(d-a-b)*crossoverArcHeatSpan k a b)
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro b _
    dsimp only [F,c]
    ring
  simp_rw [hInner]
  have hOuter (a : ℝ) : (a^m/(m.factorial:ℝ))*(c*G a)=(c*c)*(a^m*G a) := by
    dsimp only [c]
    ring
  simp_rw [hOuter,intervalIntegral.integral_const_mul]
  change (∫ a in (0:ℝ)..d, a^m*G a)/(m.factorial:ℝ)^2 =
      (c*c)*(∫ a in (0:ℝ)..d,a^m*G a)
  dsimp only [c]
  ring

end NHBandPoisson
