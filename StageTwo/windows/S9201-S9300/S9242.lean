import Direct300.Schedule

namespace Direct300.S9242

def slice : Slice := ⟨31679507167, 31682781896, 107600554742, 107612198690, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204671 := by decide +kernel

def plan : Schedule 31679507167 31682781896 107600554742 107612198690 :=
  .leaf slice bounds.1

end Direct300.S9242
