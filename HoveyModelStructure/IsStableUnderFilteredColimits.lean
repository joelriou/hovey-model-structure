/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# ...

-/

public section

universe w w'

namespace CategoryTheory.MorphismProperty

variable {C : Type*} [Category* C] {W₁ W₂ : MorphismProperty C}

instance (J : Type*) [Category* J] [W₁.IsStableUnderColimitsOfShape J]
    [W₂.IsStableUnderColimitsOfShape J] :
    (W₁ ⊓ W₂).IsStableUnderColimitsOfShape J where
  condition _ _ _ _ h₁ h₂ f hf _ hφ :=
    ⟨colimitsOfShape_le _ (.mk' _ _ _ _ h₁ h₂ f (fun j ↦ (hf j).1) _ hφ),
      colimitsOfShape_le _ (.mk' _ _ _ _ h₁ h₂ f (fun j ↦ (hf j).2) _ hφ)⟩

instance [IsStableUnderFilteredColimits.{w, w'} W₁] [IsStableUnderFilteredColimits.{w, w'} W₂] :
    IsStableUnderFilteredColimits.{w, w'} (W₁ ⊓ W₂) where

end CategoryTheory.MorphismProperty
