import Direct300.Schedule

namespace Direct300.S7442

def slice : Slice := ⟨25758507587, 25761812925, 86641445813, 86653089760, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206584 := by decide +kernel

def plan : Schedule 25758507587 25761812925 86641445813 86653089760 :=
  .leaf slice bounds.1

end Direct300.S7442
