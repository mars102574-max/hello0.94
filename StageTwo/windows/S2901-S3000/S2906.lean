import Direct300.Schedule

namespace Direct300.S2906

def slice : Slice := ⟨10501401675, 10504846961, 33822938373, 33834583382, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215331 := by decide +kernel

def plan : Schedule 10501401675 10504846961 33822938373 33834583382 :=
  .leaf slice bounds.1

end Direct300.S2906
