module

public import PermAnticoncentration.PublicAPI

/-!
# Proved Solution Module for Palomar Verification

This module publicly re-exports the complete, `sorry`-free proofs of all seven headline theorems
stated in `Challenge.lean` (along with the matching definitions in namespace
`PermAnticoncentration`) from `PermAnticoncentration.PublicAPI`. Every compared declaration
depends exclusively on Lean's three standard logical axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/
