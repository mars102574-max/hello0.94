import Direct300.Schedule

namespace Direct300.S6638

def slice : Slice := ⟨23094557457, 23097879178, 77279710490, 77291354440, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207608 := by decide +kernel

def plan : Schedule 23094557457 23097879178 77279710490 77291354440 :=
  .leaf slice bounds.1

end Direct300.S6638
