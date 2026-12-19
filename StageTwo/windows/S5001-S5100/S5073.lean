import Direct300.Schedule

namespace Direct300.S5073

def slice : Slice := ⟨17866890981, 17870251861, 59056929668, 59068573618, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210055 := by decide +kernel

def plan : Schedule 17866890981 17870251861 59056929668 59068573618 :=
  .leaf slice bounds.1

end Direct300.S5073
