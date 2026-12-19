import Direct300.Schedule

namespace Direct300.S5437

def slice : Slice := ⟨19088380804, 19091731506, 63295327254, 63306971203, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209419 := by decide +kernel

def plan : Schedule 19088380804 19091731506 63295327254 63306971203 :=
  .leaf slice bounds.1

end Direct300.S5437
