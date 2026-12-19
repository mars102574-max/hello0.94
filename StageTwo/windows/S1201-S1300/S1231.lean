import Direct300.Schedule

namespace Direct300.S1231

def slice : Slice := ⟨4632679776, 4636263108, 14317547583, 14329192590, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 223959 := by decide +kernel

def plan : Schedule 4632679776 4636263108 14317547583 14329192590 :=
  .leaf slice bounds.1

end Direct300.S1231
