import Direct300.Schedule

namespace Direct300.S1378

def slice : Slice := ⟨5158033013, 5161597600, 16029363969, 16041008976, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 222787 := by decide +kernel

def plan : Schedule 5158033013 5161597600 16029363969 16041008976 :=
  .leaf slice bounds.1

end Direct300.S1378
