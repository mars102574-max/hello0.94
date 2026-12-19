import Direct300.Schedule

namespace Direct300.S8451

def slice : Slice := ⟨29084296577, 29087583883, 98390190761, 98401834713, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205457 := by decide +kernel

def plan : Schedule 29084296577 29087583883 98390190761 98401834713 :=
  .leaf slice bounds.1

end Direct300.S8451
