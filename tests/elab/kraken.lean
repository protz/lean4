module

import Lean
import Lean.Meta.Sym

/-!
Tests the behavior of sym tactic and register_sym_dsimp.
-/

inductive Effects where
  | done_val : BitVec 64 → Effects
  | other : Effects
  | require_exec_access : (Unit → Effects) → Effects

def Effects.All (post : Effects → Prop) : Effects → Prop
  | .done_val v => post (.done_val v)
  | .other => False
  | .require_exec_access cont => (cont ()).All post

structure MyState where
  zf : Bool

register_sym_dsimp myVariant where
  pre := proj

theorem test_error (x : BitVec 64) (post : Effects → Prop) (h: x = 0):
    let v := x + 1
    let status := MyState.mk (v == 0)
    ¬ (Effects.All post (Effects.require_exec_access (fun _unit => if status.zf then Effects.done_val v else Effects.other))) := by
  sym =>
  dsimp myVariant
  tactic =>
  simp [Effects.All,h]

