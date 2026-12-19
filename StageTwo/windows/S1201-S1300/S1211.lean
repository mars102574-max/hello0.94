import Direct300.Schedule

namespace Direct300.S1211

def slice : Slice := ⟨4560984452, 4564570523, 14084647394, 14096292403, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 224130 := by decide +kernel

def plan : Schedule 4560984452 4564570523 14084647394 14096292403 :=
  .leaf slice bounds.1

end Direct300.S1211
