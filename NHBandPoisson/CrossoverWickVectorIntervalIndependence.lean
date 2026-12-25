module

public import NHBandPoisson.CrossoverWickBlockVectorIntervalProjection

/-! The Gaussian limiting cubic is independent of all linear
coordinate readouts, including their joint grid values. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace NHBandPoisson

local notation "E[" J "]" => EuclideanSpace ℝ (Option J)

theorem indepFun_crossoverWickBlockVectorIntervalProjection {I J D : Type*}
    [Fintype I] [Fintype J] [DecidableEq J] [Fintype D]
    {K : Type*} {d : ℕ}
    (B : Finset K) (u : K → Fin 3 → Fin d) (c : K → ℝ) (v : J → Fin d → ℝ)
    (w : I → ℝ) (A : D → I → ℝ) :
    let ν := multivariateGaussian (0 : E[J]) (crossoverWickBlockJointVectorCovariance B u c v)
    IndepFun (fun x ↦ (crossoverWickVectorIntervalProjection w A x).1)
      (fun x ↦ (crossoverWickVectorIntervalProjection w A x).2)
      (Measure.pi fun _ : I ↦ ν) := by
  intro ν
  classical
  let μ := Measure.pi (fun _ : I ↦ ν)
  let f (i : I) (j : Option J) (x : I → E[J]) := x i j
  have hEval (j : Option J) : Measurable (fun a : E[J] ↦ a j) := (PiLp.continuous_apply 2 _ j).measurable
  have hf (i : I) (j : Option J) : Measurable (f i j) := (hEval j).comp (measurable_pi_apply i)
  have hI : iIndepFun (fun i (x : I → E[J]) j ↦ f i j x) μ :=
    iIndepFun_pi (μ:=fun _ : I ↦ ν) (X:=fun _ ↦ fun x : E[J] ↦ fun j : Option J ↦ x j)
      (fun _ ↦ (measurable_pi_iff.mpr hEval).aemeasurable)
  have hLocal : iIndepFun (fun j (x : E[J]) ↦ x j) ν := iIndepFun_crossoverWickBlockJointVectorLimit B u c v
  have hRow (i : I) : iIndepFun (f i) μ := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ (hf i j).aemeasurable)).mpr
    have hMP : MeasurePreserving (fun x : I → E[J] ↦ x i) μ ν :=
      measurePreserving_eval (fun _ : I ↦ ν) i
    have hVec : Measurable (fun a : E[J] ↦ fun j : Option J ↦ a j) := measurable_pi_iff.mpr hEval
    change μ.map ((fun a : E[J] ↦ fun j : Option J ↦ a j) ∘ (fun x ↦ x i)) =
      Measure.pi fun j : Option J ↦ μ.map ((fun a : E[J] ↦ a j) ∘ (fun x ↦ x i))
    rw [← Measure.map_map hVec hMP.measurable, hMP.map_eq,
      hLocal.map_fun_eq_pi_map (fun j ↦ (hEval j).aemeasurable)]
    congr 1
    funext j
    rw [← Measure.map_map (hEval j) hMP.measurable, hMP.map_eq]
  have hAll := iIndepFun_uncurry' hf hI hRow
  let S : Set (I × Option J) := {p | p.2 = none}
  let T : Set (I × Option J) := {p | p.2 ≠ none}
  have hST : Disjoint S T := Set.disjoint_left.mpr fun p hp hq ↦ hq hp
  let F (g : S → ℝ) := ∑ i : I, w i * g ⟨(i, none), rfl⟩
  let G (g : T → ℝ) (a : D) (j : J) := ∑ i : I, A a i * w i * g ⟨(i, some j), by simp [T]⟩
  have hF : Measurable F := by unfold F; fun_prop
  have hG : Measurable G := measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun j ↦ by unfold G; fun_prop
  exact (hAll.indepFun_set S T hST (fun p ↦ hf p.1 p.2)).comp hF hG

end NHBandPoisson
