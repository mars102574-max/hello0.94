import Direct300.Schedule

namespace Direct300.S2371

def slice : Slice := ⟨8649978190, 8653455224, 27592858332, 27604503338, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 217315 := by decide +kernel

def plan : Schedule 8649978190 8653455224 27592858332 27604503338 :=
  .leaf slice bounds.1

end Direct300.S2371
