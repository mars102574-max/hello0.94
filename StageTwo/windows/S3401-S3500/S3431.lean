import Direct300.Schedule

namespace Direct300.S3431

def slice : Slice := ⟨12303295448, 12306715237, 39936568325, 39948213332, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213737 := by decide +kernel

def plan : Schedule 12303295448 12306715237 39936568325 39948213332 :=
  .leaf slice bounds.1

end Direct300.S3431
