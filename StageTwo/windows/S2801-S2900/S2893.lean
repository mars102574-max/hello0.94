import Direct300.Schedule

namespace Direct300.S2893

def slice : Slice := ⟨10456608106, 10460054085, 33671553253, 33683198260, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 215374 := by decide +kernel

def plan : Schedule 10456608106 10460054085 33671553253 33683198260 :=
  .leaf slice bounds.1

end Direct300.S2893
