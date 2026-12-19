import Direct300.Schedule

namespace Direct300.S8244

def slice : Slice := ⟨28403461799, 28406752606, 95979893237, 95991537185, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205676 := by decide +kernel

def plan : Schedule 28403461799 28406752606 95979893237 95991537185 :=
  .leaf slice bounds.1

end Direct300.S8244
