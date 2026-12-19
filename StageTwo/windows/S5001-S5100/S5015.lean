import Direct300.Schedule

namespace Direct300.S5015

def slice : Slice := ⟨17671910037, 17675272612, 58381580605, 58393224554, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210161 := by decide +kernel

def plan : Schedule 17671910037 17675272612 58381580605 58393224554 :=
  .leaf slice bounds.1

end Direct300.S5015
