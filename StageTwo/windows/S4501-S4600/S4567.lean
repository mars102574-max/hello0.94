import Direct300.Schedule

namespace Direct300.S4567

def slice : Slice := ⟨16162418621, 16165795051, 53165091269, 53176735221, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 211027 := by decide +kernel

def plan : Schedule 16162418621 16165795051 53165091269 53176735221 :=
  .leaf slice bounds.1

end Direct300.S4567
