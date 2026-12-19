import Direct300.Schedule

namespace Direct300.S1648

def slice : Slice := ⟨6116396419, 6119931665, 19173516512, 19185161521, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220953 := by decide +kernel

def plan : Schedule 6116396419 6119931665 19173516512 19185161521 :=
  .leaf slice bounds.1

end Direct300.S1648
