module

public import NHBandPoisson.GinibreOrbitalInterlacingChart

/-! The inverse residue chart gives measurable ordered roots and the corner integration rule. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {n : ℕ}
local notation "V" => (Fin n → ℝ)
local notation "I" => Fin (n+1)

theorem nonempty_ginibreInterlaceDomain (a : I → ℝ) (ha : StrictMono a) :
    Nonempty (ginibreInterlaceDomain a) := by
  refine ⟨⟨fun i ↦ (a i.castSucc+a i.succ)/2,?_⟩⟩
  intro i
  have h := ha (show i.castSucc < i.succ from i.val.lt_succ_self)
  constructor <;> linarith

theorem embedding_ginibreInterlaceChart (a : I → ℝ) (ha : StrictMono a) :
    MeasurableEmbedding ((ginibreInterlaceDomain a).domRestrict (ginibreInterlaceChart a)) :=
  measurableEmbedding_of_fderivWithin (isOpen_ginibreInterlaceDomain a).measurableSet
    (fun b _ ↦ (hasFDerivAt_ginibreInterlaceChart a b).hasFDerivWithinAt)
    (injOn_ginibreInterlaceChart a ha)

def ginibreInterlaceRoots (a : I → ℝ) (ha : StrictMono a) (p : V) : V :=
  let : Nonempty (ginibreInterlaceDomain a) := nonempty_ginibreInterlaceDomain a ha
  ((embedding_ginibreInterlaceChart a ha).invFun p).val

theorem measurable_ginibreInterlaceRoots (a : I → ℝ) (ha : StrictMono a) :
    Measurable (ginibreInterlaceRoots a ha) := by
  let : Nonempty (ginibreInterlaceDomain a) := nonempty_ginibreInterlaceDomain a ha
  exact measurable_subtype_coe.comp (embedding_ginibreInterlaceChart a ha).measurable_invFun

theorem ginibreInterlaceRoots_chart (a : I → ℝ) (ha : StrictMono a)
    {b : V} (hb : b ∈ ginibreInterlaceDomain a) :
    ginibreInterlaceRoots a ha (ginibreInterlaceChart a b)=b := by
  let : Nonempty (ginibreInterlaceDomain a) := nonempty_ginibreInterlaceDomain a ha
  exact congrArg Subtype.val ((embedding_ginibreInterlaceChart a ha).leftInverse_invFun ⟨b,hb⟩)

theorem ginibreInterlaceRoots_mem (a : I → ℝ) (ha : StrictMono a) (p : V) :
    ginibreInterlaceRoots a ha p ∈ ginibreInterlaceDomain a := by
  let : Nonempty (ginibreInterlaceDomain a) := nonempty_ginibreInterlaceDomain a ha
  exact ((embedding_ginibreInterlaceChart a ha).invFun p).property

theorem ginibreInterlaceChart_roots (a : I → ℝ) (ha : StrictMono a) {p : V}
    (hp : p ∈ ginibreOpenSimplex n) :
    ginibreInterlaceChart a (ginibreInterlaceRoots a ha p)=p := by
  rw [← image_ginibreInterlaceChart a ha] at hp
  obtain ⟨b,hb,rfl⟩ := hp
  rw [ginibreInterlaceRoots_chart a ha hb]

theorem lintegral_ginibreInterlaceRoots (a : I → ℝ) (ha : StrictMono a) (F : V → ℝ≥0∞) :
    (∫⁻ p in ginibreOpenSimplex n, F (ginibreInterlaceRoots a ha p)) =
      ∫⁻ b in ginibreInterlaceDomain a,
        ENNReal.ofReal ((Matrix.vandermonde b).det/(Matrix.vandermonde a).det)*F b := by
  rw [lintegral_ginibreInterlaceChart a ha]
  apply setLIntegral_congr_fun (isOpen_ginibreInterlaceDomain a).measurableSet
  intro b hb
  dsimp only
  rw [ginibreInterlaceRoots_chart a ha hb]

end NHBandPoisson
