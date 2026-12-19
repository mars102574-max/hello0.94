import Direct300.Schedule

namespace Direct300.S1379

def slice : Slice := ⟨5161597600, 5165162067, 16041008976, 16052653985, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 222780 := by decide +kernel

def plan : Schedule 5161597600 5165162067 16041008976 16052653985 :=
  .leaf slice bounds.1

end Direct300.S1379
