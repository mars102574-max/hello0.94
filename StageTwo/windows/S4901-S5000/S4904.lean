import Direct300.Schedule

namespace Direct300.S4904

def slice : Slice := ⟨17298479947, 17301845826, 57089102218, 57100746170, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210368 := by decide +kernel

def plan : Schedule 17298479947 17301845826 57089102218 57100746170 :=
  .leaf slice bounds.1

end Direct300.S4904
