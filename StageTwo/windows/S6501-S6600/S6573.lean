import Direct300.Schedule

namespace Direct300.S6573

def slice : Slice := ⟨22878598913, 22881922051, 76522853779, 76534497726, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207697 := by decide +kernel

def plan : Schedule 22878598913 22881922051 76522853779 76534497726 :=
  .leaf slice bounds.1

end Direct300.S6573
