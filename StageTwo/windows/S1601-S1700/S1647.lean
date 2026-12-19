import Direct300.Schedule

namespace Direct300.S1647

def slice : Slice := ⟨6112861075, 6116396419, 19161871506, 19173516512, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 220959 := by decide +kernel

def plan : Schedule 6112861075 6116396419 19161871506 19173516512 :=
  .leaf slice bounds.1

end Direct300.S1647
