/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou, Blake Farman
-/
module

public import HoveyModelStructure.MorphismProperty.IsStableUnderFilteredColimits
public import HoveyModelStructure.SolutionSetCondition
public import Mathlib.AlgebraicTopology.ModelCategory.SmithTheorem.Basic
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Algebra.Homology.Pullbacks
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Monomorphisms
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.QuasiIsoFilteredColimits
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.CategoryTheory.Presentable.EnoughPureSubobjects
public import Mathlib.CategoryTheory.Presentable.SolutionSetCondition

/-!
# The Hovey model category structure

## References

* {cite "beke-2000"}[Tibor Beke, _Sheafifiable homotopy model categories_]

-/

@[expose] public section

namespace HomologicalComplex

open CategoryTheory

instance {C ι : Type*} [Category* C] [Abelian C] [IsLocallyPresentable.{w} C]
    [Small.{w} ι] {c : ComplexShape ι} [c.HasNoLoop] :
    IsLocallyPresentable.{w} (HomologicalComplex C c) := sorry

end HomologicalComplex

namespace CategoryTheory.IsGrothendieckAbelian

open HomotopicalAlgebra HomologicalComplex MorphismProperty Limits

namespace modelCategoryHovey

variable (C : Type*) [Category* C] [Abelian C] {ι : Type*} (c : ComplexShape ι)

scoped instance : CategoryWithWeakEquivalences (HomologicalComplex C c) where
  weakEquivalences := quasiIso _ _

lemma weakEquivalence_eq :
    weakEquivalences (HomologicalComplex C c) = quasiIso C c := rfl

variable {C c} in
lemma weakEquivalence_iff {K L : HomologicalComplex C c} (f : K ⟶ L) :
    WeakEquivalence f ↔ QuasiIso f := by
  rw [HomotopicalAlgebra.weakEquivalence_iff, weakEquivalence_eq]

instance {K L : HomologicalComplex C c} (f : K ⟶ L) [QuasiIso f] :
    WeakEquivalence f := by
  rwa [weakEquivalence_iff]

instance : (weakEquivalences (HomologicalComplex C c)).IsStableUnderRetracts := by
  rw [weakEquivalence_eq]
  infer_instance

instance : (weakEquivalences (HomologicalComplex C c)).HasTwoOutOfThreeProperty := by
  rw [weakEquivalence_eq]
  infer_instance

instance : (weakEquivalences (HomologicalComplex C c)).IsMultiplicative := by
  rw [weakEquivalence_eq]
  infer_instance

scoped instance : CategoryWithCofibrations (HomologicalComplex C c) where
  cofibrations := .monomorphisms _

lemma cofibrations_eq :
    cofibrations (HomologicalComplex C c) = .monomorphisms _ := rfl

variable {C c} in
lemma cofibration_iff {K L : HomologicalComplex C c} (f : K ⟶ L) :
    Cofibration f ↔ Mono f := by
  rw [HomotopicalAlgebra.cofibration_iff, cofibrations_eq]

instance {K L : HomologicalComplex C c} (f : K ⟶ L) [Mono f] :
    Cofibration f := by
  rwa [cofibration_iff]

instance : (cofibrations (HomologicalComplex C c)).IsMultiplicative := by
  rw [cofibrations_eq]
  infer_instance

instance : (trivialCofibrations (HomologicalComplex C c)).IsMultiplicative := by
  rw [trivialCofibrations]
  infer_instance

instance : (trivialCofibrations (HomologicalComplex C c)).IsStableUnderCobaseChange := by
  rw [trivialCofibrations, cofibrations_eq, weakEquivalence_eq]
  infer_instance

instance [IsGrothendieckAbelian.{w} C] :
    IsStableUnderFilteredColimits.{w, w} (cofibrations (HomologicalComplex C c)) := by
  rw [cofibrations_eq]
  infer_instance

instance [IsGrothendieckAbelian.{w} C] :
    IsStableUnderFilteredColimits.{w, w} (weakEquivalences (HomologicalComplex C c)) := by
  rw [weakEquivalence_eq]
  infer_instance

instance [IsGrothendieckAbelian.{w} C] :
    IsStableUnderFilteredColimits.{w, w} (trivialCofibrations (HomologicalComplex C c)) := by
  rw [trivialCofibrations]
  infer_instance

scoped instance : CategoryWithFibrations (HomologicalComplex C c) where
  fibrations := (trivialCofibrations _).rlp

lemma fibrations_eq :
    fibrations (HomologicalComplex C c) = (trivialCofibrations _).rlp := rfl

variable {C c} in
lemma fibration_iff {K L : HomologicalComplex C c} (f : K ⟶ L) :
    Fibration f ↔ (trivialCofibrations _).rlp f := by
  rw [HomotopicalAlgebra.fibration_iff, fibrations_eq]

lemma cofibrations_eq_llp_rlp_generatingMonomorphisms
    [c.HasNoLoop] [Small.{w} ι]
    [IsGrothendieckAbelian.{w} C] {K : HomologicalComplex C c} (hK : IsSeparator K) :
    cofibrations (HomologicalComplex C c) = (generatingMonomorphisms K).rlp.llp := by
  rw [cofibrations_eq, generatingMonomorphisms_rlp.{w} hK, llp_rlp_monomorphisms hK]

lemma monomorphisms_rlp_le_quasiIso [c.HasNoLoop] :
    (monomorphisms (HomologicalComplex C c)).rlp ≤ quasiIso _ _ := by
  sorry

lemma solutionSetCondition_weakEquivalence
    [Small.{w} ι] [c.HasNoLoop]
    [IsGrothendieckAbelian.{w} C] [IsLocallyPresentable.{w} C] :
    solutionSetCondition.{w} (weakEquivalences (HomologicalComplex C c)) = ⊤ := by
  rw [weakEquivalence_eq, solutionSetCondition_quasiIso_eq_top]

@[instance_reducible]
scoped instance modelCategory
    [c.HasNoLoop] [Small.{w} ι]
    [IsGrothendieckAbelian.{w} C] [IsLocallyPresentable.{w} C] :
    ModelCategory (HomologicalComplex C c) :=
  smithTheorem (generatingMonomorphisms (separator _)) ?_ ?_ ?_ ?_
where finally
  · rw [cofibrations_eq, generatingMonomorphisms_rlp (isSeparator_separator _),
      llp_rlp_monomorphisms (isSeparator_separator _)]
  · rw [fibrations_eq]
  · rw [generatingMonomorphisms_rlp (isSeparator_separator _), weakEquivalence_eq]
    exact monomorphisms_rlp_le_quasiIso C c
  · simp [solutionSetCondition_weakEquivalence]

end modelCategoryHovey

end CategoryTheory.IsGrothendieckAbelian
