import Direct300.Schedule

namespace Direct300.S5080

def slice : Slice := ⟨17890416533, 17893777210, 59138437316, 59150081265, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210043 := by decide +kernel

def plan : Schedule 17890416533 17893777210 59138437316 59150081265 :=
  .leaf slice bounds.1

end Direct300.S5080
