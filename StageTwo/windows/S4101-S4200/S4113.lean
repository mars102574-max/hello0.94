import Direct300.Schedule

namespace Direct300.S4113

def slice : Slice := ⟨14625950209, 14629342583, 47878464755, 47890109764, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212024 := by decide +kernel

def plan : Schedule 14625950209 14629342583 47878464755 47890109764 :=
  .leaf slice bounds.1

end Direct300.S4113
