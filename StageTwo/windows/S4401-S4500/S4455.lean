import Direct300.Schedule

namespace Direct300.S4455

def slice : Slice := ⟨15784050668, 15787430793, 51860968936, 51872612888, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 211258 := by decide +kernel

def plan : Schedule 15784050668 15787430793 51860968936 51872612888 :=
  .leaf slice bounds.1

end Direct300.S4455
