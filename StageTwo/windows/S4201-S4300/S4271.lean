import Direct300.Schedule

namespace Direct300.S4271

def slice : Slice := ⟨15161499067, 15164885795, 49718376246, 49730021255, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211671 := by decide +kernel

def plan : Schedule 15161499067 15164885795 49718376246 49730021255 :=
  .leaf slice bounds.1

end Direct300.S4271
