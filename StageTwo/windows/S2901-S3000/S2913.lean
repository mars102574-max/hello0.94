import Direct300.Schedule

namespace Direct300.S2913

def slice : Slice := ⟨10525517561, 10528962475, 33904453440, 33916098449, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215308 := by decide +kernel

def plan : Schedule 10525517561 10528962475 33904453440 33916098449 :=
  .leaf slice bounds.1

end Direct300.S2913
