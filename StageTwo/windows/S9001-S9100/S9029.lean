import Direct300.Schedule

namespace Direct300.S9029

def slice : Slice := ⟨30981641573, 30984919571, 105120393517, 105132037468, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204875 := by decide +kernel

def plan : Schedule 30981641573 30984919571 105120393517 105132037468 :=
  .leaf slice bounds.1

end Direct300.S9029
