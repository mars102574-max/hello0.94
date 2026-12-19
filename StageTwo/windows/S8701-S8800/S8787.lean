import Direct300.Schedule

namespace Direct300.S8787

def slice : Slice := ⟨30187904777, 30191186591, 102302557762, 102314201713, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205114 := by decide +kernel

def plan : Schedule 30187904777 30191186591 102302557762 102314201713 :=
  .leaf slice bounds.1

end Direct300.S8787
