import Direct300.Schedule

namespace Direct300.S8696

def slice : Slice := ⟨29889192495, 29892475774, 101242958365, 101254602317, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205205 := by decide +kernel

def plan : Schedule 29889192495 29892475774 101242958365 101254602317 :=
  .leaf slice bounds.1

end Direct300.S8696
