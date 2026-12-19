import Direct300.Schedule

namespace Direct300.S8744

def slice : Slice := ⟨30046771625, 30050054129, 101801867936, 101813511888, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205157 := by decide +kernel

def plan : Schedule 30046771625 30050054129 101801867936 101813511888 :=
  .leaf slice bounds.1

end Direct300.S8744
