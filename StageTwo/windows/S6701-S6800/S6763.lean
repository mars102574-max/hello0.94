import Direct300.Schedule

namespace Direct300.S6763

def slice : Slice := ⟨23509605583, 23512924620, 78735204166, 78746848116, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207440 := by decide +kernel

def plan : Schedule 23509605583 23512924620 78735204166 78746848116 :=
  .leaf slice bounds.1

end Direct300.S6763
