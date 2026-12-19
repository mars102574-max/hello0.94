import Direct300.Schedule

namespace Direct300.S1183

def slice : Slice := ⟨4460562119, 4464148086, 13758730567, 13770362537, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 224123 := by decide +kernel

def plan : Schedule 4460562119 4464148086 13758730567 13770362537 :=
  .leaf slice bounds.1

end Direct300.S1183
