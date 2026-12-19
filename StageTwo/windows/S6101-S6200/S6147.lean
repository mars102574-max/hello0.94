import Direct300.Schedule

namespace Direct300.S6147

def slice : Slice := ⟨21460899669, 21464232490, 71562531333, 71574175281, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208302 := by decide +kernel

def plan : Schedule 21460899669 21464232490 71562531333 71574175281 :=
  .leaf slice bounds.1

end Direct300.S6147
