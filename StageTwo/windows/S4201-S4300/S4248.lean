import Direct300.Schedule

namespace Direct300.S4248

def slice : Slice := ⟨15083594639, 15086982174, 49450541028, 49462186035, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 211721 := by decide +kernel

def plan : Schedule 15083594639 15086982174 49450541028 49462186035 :=
  .leaf slice bounds.1

end Direct300.S4248
