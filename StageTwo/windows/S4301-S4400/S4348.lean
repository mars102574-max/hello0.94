import Direct300.Schedule

namespace Direct300.S4348

def slice : Slice := ⟨15422175336, 15425559394, 50615041971, 50626686980, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211504 := by decide +kernel

def plan : Schedule 15422175336 15425559394 50615041971 50626686980 :=
  .leaf slice bounds.1

end Direct300.S4348
