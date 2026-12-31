/-
Copyright (c) 2026 Ulrich Thiel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ulrich Thiel
Written with Claude Code (claude-opus-5-5).
-/
import Ulthiel
import Lean

/-!
# Check of the axioms

Every declaration of the modules `Ulthiel.*` may depend only on the axioms `propext`,
`Classical.choice` and `Quot.sound`. A `sorry` appears as the axiom `sorryAx`, a use of
`native_decide` as an auxiliary axiom. Run with `lake env lean scripts/CheckAxioms.lean` after
`lake build`; it fails and lists the offending declarations if one depends on another axiom.
-/

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let names := env.constants.fold (init := #[]) fun acc n _ =>
    match env.getModuleIdxFor? n with
    | some i =>
      if (`Ulthiel).isPrefixOf env.header.moduleNames[i.toNat]! then acc.push n else acc
    | none => acc
  let mut bad : Array (Name × Array Name) := #[]
  for n in names do
    let other := (← collectAxioms n).filter (· ∉ standard)
    unless other.isEmpty do bad := bad.push (n, other)
  IO.println s!"Checked the axioms of {names.size} declarations."
  unless bad.isEmpty do
    for (n, axs) in bad do
      IO.println s!"{n} depends on {axs}"
    throwError "{bad.size} declarations depend on axioms other than propext, Classical.choice and Quot.sound"
