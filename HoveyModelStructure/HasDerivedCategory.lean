/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou, Blake Farman
-/
module

public import HoveyModelStructure.ModelCategory
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.BifibrantObjectHomotopy

/-!
# The derived category is locally small

## References

* {cite "beke-2000"}[Tibor Beke, _Sheafifiable homotopy model categories_]

-/

@[expose] public section

universe w

namespace CategoryTheory.IsGrothendieckAbelian

open HomotopicalAlgebra modelCategoryHovey

variable {C : Type*} [Category* C] [Abelian C] [IsGrothendieckAbelian.{w} C]
  [IsLocallyPresentable.{w} C]

noncomputable instance : HasDerivedCategory.{w} C :=
  ModelCategory.hasLocalization.{w} (CochainComplex C ℤ)

example (X Y : DerivedCategory C) : Type w := X ⟶ Y

end CategoryTheory.IsGrothendieckAbelian
