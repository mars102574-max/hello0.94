import Direct300.Schedule

namespace Direct300.S9265

def slice : Slice := ⟨31754822114, 31758096495, 107868365579, 107880009527, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204649 := by decide +kernel

def plan : Schedule 31754822114 31758096495 107868365579 107880009527 :=
  .leaf slice bounds.1

end Direct300.S9265
