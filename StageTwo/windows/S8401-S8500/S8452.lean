import Direct300.Schedule

namespace Direct300.S8452

def slice : Slice := ⟨29087583883, 29090871171, 98401834713, 98413478661, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205456 := by decide +kernel

def plan : Schedule 29087583883 29090871171 98401834713 98413478661 :=
  .leaf slice bounds.1

end Direct300.S8452
