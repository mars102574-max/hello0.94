import Direct300.Schedule

namespace Direct300.S8695

def slice : Slice := ⟨29885909201, 29889192495, 101231314417, 101242958365, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205206 := by decide +kernel

def plan : Schedule 29885909201 29889192495 101231314417 101242958365 :=
  .leaf slice bounds.1

end Direct300.S8695
