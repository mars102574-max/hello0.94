import Direct300.Schedule

namespace Direct300.S5428

def slice : Slice := ⟨19058223273, 19061574217, 63190531709, 63202175657, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209434 := by decide +kernel

def plan : Schedule 19058223273 19061574217 63190531709 63202175657 :=
  .leaf slice bounds.1

end Direct300.S5428
