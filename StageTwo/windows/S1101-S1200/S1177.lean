import Direct300.Schedule

namespace Direct300.S1177

def slice : Slice := ⟨4439043344, 4442630161, 13688938748, 13700570718, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 224177 := by decide +kernel

def plan : Schedule 4439043344 4442630161 13688938748 13700570718 :=
  .leaf slice bounds.1

end Direct300.S1177
