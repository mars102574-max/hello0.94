import Direct300.Schedule

namespace Direct300.S2560

def slice : Slice := ⟨9305990687, 9309455687, 29793765111, 29805410120, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216563 := by decide +kernel

def plan : Schedule 9305990687 9309455687 29793765111 29805410120 :=
  .leaf slice bounds.1

end Direct300.S2560
