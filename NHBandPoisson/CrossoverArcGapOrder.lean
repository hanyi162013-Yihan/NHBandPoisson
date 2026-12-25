module

public import NHBandPoisson.CrossoverArcGapSimplexMass
public import Mathlib.Data.List.Perm.Basic

/-! The interior gaps may be integrated in any order while recording
the two alternating gap sums and the unused length of the arc. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

local notation "S" => ℝ×ℝ×ℝ

def crossoverArcGapShift (second : Bool) (p : S) (t : ℝ) : S :=
  if second then (p.1,p.2.1+t,p.2.2-t) else (p.1+t,p.2.1,p.2.2-t)

def crossoverArcGapSteps : List Bool → (S→ℝ) → S → ℝ
  | [], F, p => F p
  | second::rest, F, p => ∫ t in (0:ℝ)..p.2.2,
      crossoverArcGapSteps rest F (crossoverArcGapShift second p t)

theorem continuous_crossoverArcGapShift (second : Bool) :
    Continuous (fun p : S×ℝ ↦ crossoverArcGapShift second p.1 p.2) := by
  have h₁ : Continuous (fun p : S×ℝ ↦ p.1.1) := continuous_fst.fst
  have h₂ : Continuous (fun p : S×ℝ ↦ p.1.2.1) := continuous_fst.snd.fst
  have h₃ : Continuous (fun p : S×ℝ ↦ p.1.2.2-p.2) :=
    continuous_fst.snd.snd.sub continuous_snd
  cases second with
  | false => exact (h₁.add continuous_snd).prodMk (h₂.prodMk h₃)
  | true => exact h₁.prodMk ((h₂.add continuous_snd).prodMk h₃)

theorem continuous_crossoverArcGapSteps (words : List Bool) (F : S→ℝ) (hF : Continuous F) :
    Continuous (crossoverArcGapSteps words F) := by
  induction words with
  | nil => exact hF
  | cons second rest ih =>
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f:=fun (p : S) t ↦ crossoverArcGapSteps rest F (crossoverArcGapShift second p t))
      (ih.comp (continuous_crossoverArcGapShift second)) continuous_snd.snd

private theorem crossoverArcGapShift_comm (a b : Bool) (p : S) (x y : ℝ) :
    crossoverArcGapShift b (crossoverArcGapShift a p x) y =
      crossoverArcGapShift a (crossoverArcGapShift b p y) x := by
  cases a <;> cases b <;> simp [crossoverArcGapShift,Prod.mk.injEq] <;>
    (repeat' apply And.intro) <;> ring

private theorem crossoverArcGapShift_budget (a : Bool) (p : S) (x : ℝ) :
    (crossoverArcGapShift a p x).2.2=p.2.2-x := by cases a <;> rfl

theorem crossoverArcGapSteps_eq_of_perm {words rest : List Bool} (h : words.Perm rest)
    (F : S→ℝ) (hF : Continuous F) (p : S) (hp : 0≤p.2.2) :
    crossoverArcGapSteps words F p=crossoverArcGapSteps rest F p := by
  induction h generalizing p with
  | nil => rfl
  | cons a h ih =>
    simp only [crossoverArcGapSteps]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hp] at hx
    apply ih
    rw [crossoverArcGapShift_budget]
    exact sub_nonneg.mpr hx.2
  | swap a b rest =>
    let G (q : ℝ×ℝ) := crossoverArcGapSteps rest F
      (crossoverArcGapShift a (crossoverArcGapShift b p q.1) q.2)
    have hG1 : Continuous (fun q : ℝ×ℝ ↦ crossoverArcGapShift b p q.1) :=
      (continuous_crossoverArcGapShift b).comp (continuous_const.prodMk continuous_fst)
    have hG : Continuous G := (continuous_crossoverArcGapSteps rest F hF).comp
      ((continuous_crossoverArcGapShift a).comp (hG1.prodMk continuous_snd))
    simp only [crossoverArcGapSteps,crossoverArcGapShift_budget]
    calc
      _ = ∫ y in (0:ℝ)..p.2.2, ∫ x in (0:ℝ)..(p.2.2-y), G (x,y) :=
        crossoverArc_integral_triangle_swap G hG hp
      _ = _ := by simp_rw [G, crossoverArcGapShift_comm a b p]
  | trans _ _ ih₁ ih₂ => exact (ih₁ p hp).trans (ih₂ p hp)

theorem crossoverArcGapSteps_append (words rest : List Bool) (F : S→ℝ) (p : S) :
    crossoverArcGapSteps (words++rest) F p =
      crossoverArcGapSteps words (crossoverArcGapSteps rest F) p := by
  induction words generalizing p with
  | nil => rfl
  | cons a words ih => simp only [List.cons_append,crossoverArcGapSteps,ih]

theorem crossoverArcGapSteps_replicate_false (n : ℕ) (F : S→ℝ) (a b d : ℝ) :
    crossoverArcGapSteps (List.replicate n false) F (a,b,d) =
      crossoverArcGapSumIntegral n (fun x ↦ F (x,b,a+d-x)) a d := by
  induction n generalizing a d with
  | zero => simp [crossoverArcGapSteps,crossoverArcGapSumIntegral]
  | succ n ih =>
    simp only [List.replicate_succ,crossoverArcGapSteps,crossoverArcGapShift,
      Bool.false_eq_true,ite_false,crossoverArcGapSumIntegral]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [ih,show a+t+(d-t)=a+d by ring]

theorem crossoverArcGapSteps_replicate_true (n : ℕ) (F : S→ℝ) (a b d : ℝ) :
    crossoverArcGapSteps (List.replicate n true) F (a,b,d) =
      crossoverArcGapSumIntegral n (fun y ↦ F (a,y,b+d-y)) b d := by
  induction n generalizing b d with
  | zero => simp [crossoverArcGapSteps,crossoverArcGapSumIntegral]
  | succ n ih =>
    simp only [List.replicate_succ,crossoverArcGapSteps,crossoverArcGapShift,ite_true,
      crossoverArcGapSumIntegral]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [ih,show b+t+(d-t)=b+d by ring]

end NHBandPoisson
