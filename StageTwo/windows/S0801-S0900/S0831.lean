import Direct300.Schedule

namespace Direct300.S0831

def slice : Slice := ⟨3188383050, 3192029051, 9664277261, 9675909231, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 227876 := by decide +kernel

def plan : Schedule 3188383050 3192029051 9664277261 9675909231 :=
  .leaf slice bounds.1

end Direct300.S0831
