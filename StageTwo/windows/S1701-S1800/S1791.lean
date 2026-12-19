import Direct300.Schedule

namespace Direct300.S1791

def slice : Slice := ⟨6620964633, 6624486394, 20838752863, 20850397870, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 220111 := by decide +kernel

def plan : Schedule 6620964633 6624486394 20838752863 20850397870 :=
  .leaf slice bounds.1

end Direct300.S1791
