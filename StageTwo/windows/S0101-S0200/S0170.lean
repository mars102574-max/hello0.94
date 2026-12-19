import Direct300.Schedule

namespace Direct300.S0170

def slice : Slice := ⟨705565415, 709513205, 1969262584, 1980911096, 11648512⟩

theorem bounds : slice.Valid ∧ slice.pages = 246737 := by decide +kernel

def plan : Schedule 705565415 709513205 1969262584 1980911096 :=
  .leaf slice bounds.1

end Direct300.S0170
