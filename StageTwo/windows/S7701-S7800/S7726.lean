import Direct300.Schedule

namespace Direct300.S7726

def slice : Slice := ⟨26696464230, 26699764237, 89948327444, 89959971394, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206251 := by decide +kernel

def plan : Schedule 26696464230 26699764237 89948327444 89959971394 :=
  .leaf slice bounds.1

end Direct300.S7726
