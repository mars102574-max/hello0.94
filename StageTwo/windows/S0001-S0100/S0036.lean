import Direct300.Schedule

namespace Direct300.S0036

def slice : Slice := ⟨160770921, 165075594, 410873986, 422569419, 11695433⟩

theorem bounds : slice.Valid ∧ slice.pages = 269043 := by decide +kernel

def plan : Schedule 160770921 165075594 410873986 422569419 :=
  .leaf slice bounds.1

end Direct300.S0036
