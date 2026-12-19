import Direct300.Schedule

namespace Direct300.S2197

def slice : Slice := ⟨8043935020, 8047424096, 25566626689, 25578271698, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218068 := by decide +kernel

def plan : Schedule 8043935020 8047424096 25566626689 25578271698 :=
  .leaf slice bounds.1

end Direct300.S2197
