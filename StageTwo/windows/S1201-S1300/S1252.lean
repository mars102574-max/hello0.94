import Direct300.Schedule

namespace Direct300.S1252

def slice : Slice := ⟨4707901440, 4711481949, 14562092780, 14573737787, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 223782 := by decide +kernel

def plan : Schedule 4707901440 4711481949 14562092780 14573737787 :=
  .leaf slice bounds.1

end Direct300.S1252
