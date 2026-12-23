/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou, Blake Farman
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.ObjectProperty.SolutionSetCondition
public import Mathlib.CategoryTheory.Presentable.EnoughPureSubobjects

import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HomologyFunctorAccessible
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.QuasiIsoFilteredColimits
import Mathlib.CategoryTheory.Presentable.SolutionSetCondition

/-!
# The solution set condition for quasi-isomorphisms

## References

* {cite "beke-2000"}[Tibor Beke, _Sheafifiable homotopy model categories_]

-/

@[expose] public section

universe w

open CategoryTheory MorphismProperty Limits

namespace CategoryTheory.Arrow

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)

instance {J : Type*} [Category* J] [PreservesColimitsOfShape J F] [HasColimitsOfShape J C] :
    PreservesColimitsOfShape J F.mapArrow where
  preservesColimit :=
    ⟨fun hc ↦ ⟨Comma.fstSndJointlyReflectColimit
      -- TODO: add `Arrow.leftFuncRightFuncReflectColimit`
      (isColimitOfPreserves (Arrow.leftFunc ⋙ F) hc)
      (isColimitOfPreserves (Arrow.rightFunc ⋙ F) hc)⟩⟩

instance (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [F.IsCardinalAccessible κ] [HasCardinalFilteredColimits C κ] :
    F.mapArrow.IsCardinalAccessible  κ where
  preservesColimitOfShape J _ _ := by
    have := HasCardinalFilteredColimits.hasColimitsOfShape C κ J
    have := F.preservesColimitsOfShape_of_isCardinalAccessible κ J
    infer_instance

instance [HasFilteredColimitsOfSize.{w, w} C] (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    HasCardinalFilteredColimits C κ where
  hasColimitsOfShape' J _ _ := by
    have := isFiltered_of_isCardinalFiltered J κ
    infer_instance

instance [F.IsAccessible.{w}] [HasFilteredColimitsOfSize.{w, w} C] :
    F.mapArrow.IsAccessible.{w} where
  exists_cardinal := by
    obtain ⟨κ, _, _⟩ := Functor.IsAccessible.exists_cardinal.{w} F
    exact ⟨κ, inferInstance, inferInstance⟩

end CategoryTheory.Arrow

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C]

open IsClosedUnderCardinalFilteredColimits in
instance {ι : Type*} (P : ι → ObjectProperty C)
    (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [∀ i, (P i).IsClosedUnderCardinalFilteredColimits κ] :
    (⨅ i, P i).IsClosedUnderCardinalFilteredColimits κ where
  isCardinalClosedUnderColimitsOfShape' J _ _ := by
    have (i : ι) := isCardinalClosedUnderColimitsOfShape' (P i) κ J
    infer_instance

instance {ι : Type*} (P : ι → ObjectProperty C)
    (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [∀ i, (P i).IsClosedUnderCardinalPureSubobjects κ] :
    (⨅ i, P i).IsClosedUnderCardinalPureSubobjects κ where
  prop_of_isCardinalPure f hf hY := by
    simp only [iInf_apply, iInf_Prop_eq] at hY ⊢
    intro i
    exact (P i).prop_of_isCardinalPure κ f (hY i)

instance isAccessibleCategory_fullSubcategory_iInf
    {ι : Type*} [Small.{w} ι] (P : ι → ObjectProperty C)
    [IsAccessibleCategory.{w} C] [∀ i, IsAccessiblyEmbedded.{w} (P i)]
    [∀ i, IsAccessibleCategory.{w} (P i).FullSubcategory] :
    IsAccessibleCategory.{w} (⨅ i, P i).FullSubcategory := by
  obtain ⟨κ, _, _⟩ := IsAccessibleCategory.exists_cardinal.{w} C
  choose κ₁ _ _ using fun i ↦ IsAccessiblyEmbedded.exists_cardinal.{w} (P i)
  obtain ⟨κ₂, _, hκ₂⟩  := Cardinal.SharplyLT.exists_of_small κ₁
  obtain ⟨κ₃, _, hκ₃, hκ₃'⟩ := Cardinal.SharplyLT.exists_of_pair κ κ₂
  have := hκ₃.isCardinalAccessibleCategory C
  have (i : ι) : (P i).IsClosedUnderCardinalFilteredColimits κ₃ := .of_le ((hκ₂ i).trans hκ₃').le
  rw [isAccessibleCategory_fullSubcategory_iff _ κ₃]
  choose κ₄ _ _ _ using
    fun i ↦ (isAccessibleCategory_fullSubcategory_iff (P i) κ₃).1 inferInstance
  obtain ⟨κ₅, _, hκ₅⟩  := Cardinal.SharplyLT.exists_of_small κ₄
  obtain ⟨κ₆, _, hκ₆, hκ₆'⟩  := Cardinal.SharplyLT.exists_of_pair κ₃ κ₅
  refine ⟨κ₆, inferInstance, hκ₆, ?_⟩
  have (i : ι) : (P i).IsClosedUnderCardinalPureSubobjects κ₆ := .of_le (((hκ₅ i).trans hκ₆').le)
  infer_instance

end CategoryTheory.ObjectProperty

namespace CategoryTheory.MorphismProperty

variable {C J : Type*} [Category* C] [Category* J]

instance [IsAccessibleCategory.{w} C] :
    IsAccessibleCategory.{w} (isomorphisms C).objectPropertyArrow.FullSubcategory :=
  (isomorphisms.fullSubcategoryObjectPropertyArrowEquivalence C).symm.isAccessibleCategory

instance (P : MorphismProperty C) [HasColimitsOfShape J C] [P.IsStableUnderColimitsOfShape J] :
    P.objectPropertyArrow.IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    intro f ⟨p⟩
    exact P.colimitsOfShape_le _ (.mk' _ _ _ _ (isColimitOfPreserves _ p.isColimit)
      (isColimitOfPreserves _ p.isColimit) (Functor.whiskerLeft p.diag Arrow.leftToRight)
      p.prop_diag_obj _ (by cat_disch))

instance [HasFilteredColimitsOfSize.{w, w} C] :
    (isomorphisms C).objectPropertyArrow.IsAccessiblyEmbedded.{w} where
  exists_cardinal := ⟨.aleph0, inferInstance, ⟨fun J _ _ ↦ by
    have := isFiltered_of_isCardinalFiltered J Cardinal.aleph0
    infer_instance⟩⟩

@[simp]
lemma objectPropertyArrow_iInf {ι : Type*} (P : ι → MorphismProperty C) :
    (⨅ i, P i).objectPropertyArrow =⨅ i, (P i).objectPropertyArrow := by
  cat_disch

lemma objectPropertyArrow_inverseImage
    {D : Type*} [Category* D] (P : MorphismProperty D) (F : C ⥤ D) :
    (P.inverseImage F).objectPropertyArrow = P.objectPropertyArrow.inverseImage F.mapArrow := by
  cat_disch

end CategoryTheory.MorphismProperty

namespace HomologicalComplex

variable {C ι : Type*} [Category* C] {c : ComplexShape ι}

variable (C c) in
lemma quasiIso_eq_iInf_inverseImage [HasZeroMorphisms C] [CategoryWithHomology C] :
    quasiIso C c = ⨅ (i : ι), (isomorphisms C).inverseImage (homologyFunctor C c i) := by
  ext _ _ f
  simp [quasiIso_iff, quasiIsoAt_iff_isIso_homologyMap]

variable [Abelian C] [IsGrothendieckAbelian.{w} C]
  [IsLocallyPresentable.{w} C] [IsLocallyPresentable.{w} (HomologicalComplex C c)]

instance : Functor.IsFinitelyAccessible.{w} (quasiIso C c).objectPropertyArrow.ι where
  preservesColimitOfShape J _ _ := by
    have := isFiltered_of_isCardinalFiltered J .aleph0
    infer_instance

instance : Functor.IsAccessible.{w} (quasiIso C c).objectPropertyArrow.ι where
  exists_cardinal := ⟨.aleph0, inferInstance, inferInstance⟩

instance (i : ι) :
    ObjectProperty.IsAccessiblyEmbedded.{w} ((isomorphisms C).objectPropertyArrow.inverseImage
      (homologyFunctor C c i).mapArrow) where
  exists_cardinal := ⟨.aleph0, inferInstance, ⟨fun J _ _ ↦ by
    have := isFiltered_of_isCardinalFiltered J Cardinal.aleph0
    infer_instance⟩⟩

example (i : ι) : IsAccessibleCategory.{w}
    ((isomorphisms C).objectPropertyArrow.inverseImage
      (homologyFunctor C c i).mapArrow).FullSubcategory := by
  infer_instance

instance [Small.{w} ι] :
    IsAccessibleCategory.{w} (quasiIso C c).objectPropertyArrow.FullSubcategory := by
  have : (quasiIso C c).objectPropertyArrow =
      ⨅ i, (isomorphisms C).objectPropertyArrow.inverseImage (homologyFunctor C c i).mapArrow := by
    simp [quasiIso_eq_iInf_inverseImage, objectPropertyArrow_inverseImage]
  rw [this]
  apply ObjectProperty.isAccessibleCategory_fullSubcategory_iInf

variable (C c) in
lemma solutionSetCondition_quasiIso_eq_top [Small.{w} ι] :
    solutionSetCondition.{w} (quasiIso C c) = ⊤ :=
  solutionSetCondition_eq_top (SolutionSetCondition.of_isCardinalAccessible _)

end HomologicalComplex
