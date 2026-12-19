import Direct300.Schedule

namespace Direct300.S2211

def slice : Slice := ⟨8092775533, 8096263602, 25729656822, 25741301829, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 218005 := by decide +kernel

def plan : Schedule 8092775533 8096263602 25729656822 25741301829 :=
  .leaf slice bounds.1

end Direct300.S2211
