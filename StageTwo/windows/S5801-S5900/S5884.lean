import Direct300.Schedule

namespace Direct300.S5884

def slice : Slice := ⟨20583536195, 20586875365, 68500172639, 68511816587, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208699 := by decide +kernel

def plan : Schedule 20583536195 20586875365 68500172639 68511816587 :=
  .leaf slice bounds.1

end Direct300.S5884
