import Direct300.Schedule

namespace Direct300.S5700

def slice : Slice := ⟨19968703248, 19972047046, 66357685948, 66369329897, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208988 := by decide +kernel

def plan : Schedule 19968703248 19972047046 66357685948 66369329897 :=
  .leaf slice bounds.1

end Direct300.S5700
