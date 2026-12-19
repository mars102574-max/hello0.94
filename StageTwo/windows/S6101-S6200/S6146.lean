import Direct300.Schedule

namespace Direct300.S6146

def slice : Slice := ⟨21457566824, 21460899669, 71550887383, 71562531333, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208303 := by decide +kernel

def plan : Schedule 21457566824 21460899669 71550887383 71562531333 :=
  .leaf slice bounds.1

end Direct300.S6146
