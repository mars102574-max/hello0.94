import Direct300.Schedule

namespace Direct300.S5847

def slice : Slice := ⟨20459969475, 20463309563, 68069346509, 68080990458, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208756 := by decide +kernel

def plan : Schedule 20459969475 20463309563 68069346509 68080990458 :=
  .leaf slice bounds.1

end Direct300.S5847
