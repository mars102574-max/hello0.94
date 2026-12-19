import Direct300.Schedule

namespace Direct300.S7001

def slice : Slice := ⟨24298944338, 24302258411, 81506464123, 81518108075, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207130 := by decide +kernel

def plan : Schedule 24298944338 24302258411 81506464123 81518108075 :=
  .leaf slice bounds.1

end Direct300.S7001
