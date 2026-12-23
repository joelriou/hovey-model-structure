/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou, Blake Farman
-/
module

public import HoveyModelStructure.MorphismProperty.IsStableUnderFilteredColimits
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

namespace CochainComplex

open CategoryTheory

instance {C : Type*} [Category* C] [Abelian C] [IsLocallyPresentable.{w} C] :
    IsLocallyPresentable.{w} (CochainComplex C ℤ) := sorry

end CochainComplex

namespace CategoryTheory.IsGrothendieckAbelian

open HomotopicalAlgebra HomologicalComplex MorphismProperty Limits

namespace modelCategoryHovey

variable {C : Type*} [Category* C] [Abelian C]

scoped instance : CategoryWithWeakEquivalences (CochainComplex C ℤ) where
  weakEquivalences := quasiIso _ _

lemma weakEquivalence_eq :
    weakEquivalences (CochainComplex C ℤ) = quasiIso C (.up ℤ) := rfl

lemma weakEquivalence_iff {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    WeakEquivalence f ↔ QuasiIso f := by
  rw [HomotopicalAlgebra.weakEquivalence_iff, weakEquivalence_eq]

instance {K L : CochainComplex C ℤ} (f : K ⟶ L) [QuasiIso f] :
    WeakEquivalence f := by
  rwa [weakEquivalence_iff]

instance : (weakEquivalences (CochainComplex C ℤ)).IsStableUnderRetracts := by
  rw [weakEquivalence_eq]
  infer_instance

instance : (weakEquivalences (CochainComplex C ℤ)).HasTwoOutOfThreeProperty := by
  rw [weakEquivalence_eq]
  infer_instance

instance : (weakEquivalences (CochainComplex C ℤ)).IsMultiplicative := by
  rw [weakEquivalence_eq]
  infer_instance

scoped instance : CategoryWithCofibrations (CochainComplex C ℤ) where
  cofibrations := .monomorphisms _

lemma cofibrations_eq :
    cofibrations (CochainComplex C ℤ) = .monomorphisms _ := rfl

lemma cofibration_iff {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    Cofibration f ↔ Mono f := by
  rw [HomotopicalAlgebra.cofibration_iff, cofibrations_eq]

instance {K L : CochainComplex C ℤ} (f : K ⟶ L) [Mono f] :
    Cofibration f := by
  rwa [cofibration_iff]

instance : (cofibrations (CochainComplex C ℤ)).IsMultiplicative := by
  rw [cofibrations_eq]
  infer_instance

instance : (trivialCofibrations (CochainComplex C ℤ)).IsMultiplicative := by
  rw [trivialCofibrations]
  infer_instance

instance : (trivialCofibrations (CochainComplex C ℤ)).IsStableUnderCobaseChange := by
  rw [trivialCofibrations, cofibrations_eq, weakEquivalence_eq]
  infer_instance

instance [IsGrothendieckAbelian.{w} C] :
    IsStableUnderFilteredColimits.{w, w} (cofibrations (CochainComplex C ℤ)) := by
  rw [cofibrations_eq]
  infer_instance

instance [IsGrothendieckAbelian.{w} C] :
    IsStableUnderFilteredColimits.{w, w} (weakEquivalences (CochainComplex C ℤ)) := by
  rw [weakEquivalence_eq]
  infer_instance

instance [IsGrothendieckAbelian.{w} C] :
    IsStableUnderFilteredColimits.{w, w} (trivialCofibrations (CochainComplex C ℤ)) := by
  rw [trivialCofibrations]
  infer_instance

scoped instance : CategoryWithFibrations (CochainComplex C ℤ) where
  fibrations := (trivialCofibrations _).rlp

lemma fibrations_eq :
    fibrations (CochainComplex C ℤ) = (trivialCofibrations _).rlp := rfl

lemma fibration_iff {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    Fibration f ↔ (trivialCofibrations _).rlp f := by
  rw [HomotopicalAlgebra.fibration_iff, fibrations_eq]

lemma cofibrations_eq_llp_rlp_generatingMonomorphisms
    [IsGrothendieckAbelian.{w} C] {K : CochainComplex C ℤ} (hK : IsSeparator K) :
    cofibrations (CochainComplex C ℤ) = (generatingMonomorphisms K).rlp.llp := by
  rw [cofibrations_eq, generatingMonomorphisms_rlp hK, llp_rlp_monomorphisms hK]

lemma monomorphisms_rlp_le_quasiIso :
    (monomorphisms (CochainComplex C ℤ)).rlp ≤ quasiIso _ _ := sorry

lemma solutionSetCondition_quasiIso_eq_top
    [IsGrothendieckAbelian.{w} C] [IsLocallyPresentable.{w} C] :
    solutionSetCondition.{w} (quasiIso C (.up ℤ )) = ⊤ := by
  -- The idea is that quasi-isomorphisms are the intersection
  -- of the inverse images of isomorphisms by the homology funtors.
  -- use `ObjectProperty.isCardinalAccessibleCategory_inverseImage_and` and
  -- `SolutionSetCondition.of_isCardinalAccessible`
  sorry

lemma solutionSetCondition_weakEquivalence
    [IsGrothendieckAbelian.{w} C] [IsLocallyPresentable.{w} C] :
    solutionSetCondition.{w} (weakEquivalences (CochainComplex C ℤ)) = ⊤ := by
  rw [weakEquivalence_eq, solutionSetCondition_quasiIso_eq_top]

@[instance_reducible]
scoped instance modelCategory [IsGrothendieckAbelian.{w} C] [IsLocallyPresentable.{w} C] :
    ModelCategory (CochainComplex C ℤ) :=
  smithTheorem (generatingMonomorphisms (separator _)) ?_ ?_ ?_ ?_
where finally
  · rw [cofibrations_eq, generatingMonomorphisms_rlp (isSeparator_separator _),
      llp_rlp_monomorphisms (isSeparator_separator _)]
  · rw [fibrations_eq]
  · rw [generatingMonomorphisms_rlp (isSeparator_separator _), weakEquivalence_eq]
    exact monomorphisms_rlp_le_quasiIso
  · simp [solutionSetCondition_weakEquivalence]

end modelCategoryHovey

end CategoryTheory.IsGrothendieckAbelian
