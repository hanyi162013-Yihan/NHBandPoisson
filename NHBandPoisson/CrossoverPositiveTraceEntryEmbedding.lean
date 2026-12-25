module

public import NHBandPoisson.CrossoverPositiveTraceEntryReadout

/-! Inserting additional matrix indices by an order embedding preserves
each positive chart entry's coefficient and real coordinate label. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent k

def crossoverFlagLowerEntryEmbedding {m n : ℕ} (e : Fin m ↪o Fin n) :
    FlagLowerEntry m ↪ FlagLowerEntry n :=
  e.toEmbedding.sigmaMap fun _j ↦
    ⟨fun i ↦ ⟨e i.val,e.lt_iff_lt.mpr i.property⟩,fun _ _ h ↦
      Subtype.ext (e.injective (congrArg Subtype.val h))⟩

def crossoverTraceComponentEmbedding {m n : ℕ} (e : Fin m ↪o Fin n) : K[m] ↪ K[n] :=
  e.toEmbedding.sumMap ((crossoverFlagLowerEntryEmbedding e).sumMap (crossoverFlagLowerEntryEmbedding e))

private theorem crossoverOrientedComponentRealLabel_embedding {m n : ℕ} (e : Fin m ↪o Fin n)
    (p : K[m]) (b : Fin 2) :
    crossoverOrientedComponentRealLabel (crossoverTraceComponentEmbedding e p) b=
      crossoverTraceComponentEmbedding e (crossoverOrientedComponentRealLabel p b) := by
  rcases p with p | (p | p) <;> fin_cases b <;> rfl

private theorem crossoverOrientedComponentRealWeight_embedding {m n : ℕ} (e : Fin m ↪o Fin n)
    (p : K[m]) (b : Fin 2) :
    crossoverOrientedComponentRealWeight (crossoverTraceComponentEmbedding e p) b=
      crossoverOrientedComponentRealWeight p b := by
  rcases p with p | (p | p) <;> rfl

private theorem crossoverPositiveTraceEntry_embedding {m n : ℕ} (e : Fin m ↪o Fin n)
    (d : Fin 3) (i j : Fin m) :
    crossoverPositiveTraceEntry d (e i) (e j)=
      Prod.map id (crossoverTraceComponentEmbedding e) (crossoverPositiveTraceEntry d i j) := by
  fin_cases d
  · have hEq : e i=e j ↔ i=j := e.injective.eq_iff
    simp only [crossoverPositiveTraceEntry,hEq]
    rfl
  · have hLt : e j < e i ↔ j < i := e.lt_iff_lt
    by_cases h : j < i
    · have he : e j < e i := hLt.mpr h
      simp [crossoverPositiveTraceEntry,h,he]
      rfl
    · have he : ¬e j < e i := fun he ↦ h (hLt.mp he)
      simp [crossoverPositiveTraceEntry,h,he]
      rfl
  · have hLt : e i < e j ↔ i < j := e.lt_iff_lt
    by_cases h : i < j
    · have he : e i < e j := hLt.mpr h
      simp [crossoverPositiveTraceEntry,h,he]
      rfl
    · have he : ¬e i < e j := fun he ↦ h (hLt.mp he)
      simp [crossoverPositiveTraceEntry,h,he]
      rfl

theorem crossoverPositiveWordEntryWeight_embedding {m n : ℕ} (e : Fin m ↪o Fin n)
    (l : Fin 6) (i j : Fin m) (b : Fin 2) :
    crossoverPositiveWordEntryWeight l (e i) (e j) b=crossoverPositiveWordEntryWeight l i j b := by
  unfold crossoverPositiveWordEntryWeight
  dsimp only
  rw [crossoverPositiveTraceEntry_embedding e]
  let p := crossoverPositiveTraceEntry (crossoverPositiveWordShape l) i j
  change p.1*crossoverOrientedComponentRealWeight (crossoverTraceComponentEmbedding e p.2) b=
    p.1*crossoverOrientedComponentRealWeight p.2 b
  rw [crossoverOrientedComponentRealWeight_embedding]

theorem crossoverPositiveWordEntryIndex_embedding {m n : ℕ} (e : Fin m ↪o Fin n)
    (l : Fin 6) (i j : Fin m) (b : Fin 2) :
    crossoverPositiveWordEntryIndex l (e i) (e j) b=
      Prod.map id (crossoverTraceComponentEmbedding e) (crossoverPositiveWordEntryIndex l i j b) := by
  unfold crossoverPositiveWordEntryIndex
  rw [crossoverPositiveTraceEntry_embedding e]
  let p := crossoverPositiveTraceEntry (crossoverPositiveWordShape l) i j
  change (crossoverPositiveWordSite l,crossoverOrientedComponentRealLabel (crossoverTraceComponentEmbedding e p.2) b)=
    (crossoverPositiveWordSite l,crossoverTraceComponentEmbedding e (crossoverOrientedComponentRealLabel p.2 b))
  rw [crossoverOrientedComponentRealLabel_embedding]

theorem crossoverAdjacentFrameCovariance_embedding {m n : ℕ} (e : Fin m ↪o Fin n)
    (v c : ℝ) (x y : K[m]×Fin 2) :
    crossoverAdjacentFrameCovariance K[n] v c
      (Prod.map (crossoverTraceComponentEmbedding e) id x)
      (Prod.map (crossoverTraceComponentEmbedding e) id y)=
      crossoverAdjacentFrameCovariance K[m] v c x y := by
  unfold crossoverAdjacentFrameCovariance
  let E := crossoverTraceComponentEmbedding e
  change (if E x.1=E y.1 then crossoverAdjacentCovarianceMatrix v c x.2 y.2 else 0)=_
  by_cases h : x.1=y.1
  · rw [ite_eq_left (congrArg E h),ite_eq_left h]
  · rw [ite_eq_right (fun he ↦ h (E.injective he)),ite_eq_right h]

end NHBandPoisson
