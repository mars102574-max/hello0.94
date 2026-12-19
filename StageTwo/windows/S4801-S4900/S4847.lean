import Direct300.Schedule

namespace Direct300.S4847

def slice : Slice := ⟨17106574848, 17109942455, 56425397105, 56437041055, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210476 := by decide +kernel

def plan : Schedule 17106574848 17109942455 56425397105 56437041055 :=
  .leaf slice bounds.1

end Direct300.S4847
