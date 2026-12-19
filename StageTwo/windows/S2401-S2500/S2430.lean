import Direct300.Schedule

namespace Direct300.S2430

def slice : Slice := ⟨8855010625, 8858483794, 28279913885, 28291558894, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217074 := by decide +kernel

def plan : Schedule 8855010625 8858483794 28279913885 28291558894 :=
  .leaf slice bounds.1

end Direct300.S2430
