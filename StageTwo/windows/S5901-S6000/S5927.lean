import Direct300.Schedule

namespace Direct300.S5927

def slice : Slice := ⟨20727098251, 20730436362, 69000862463, 69012506411, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208632 := by decide +kernel

def plan : Schedule 20727098251 20730436362 69000862463 69012506411 :=
  .leaf slice bounds.1

end Direct300.S5927
