import Direct300.Schedule

namespace Direct300.S2904

def slice : Slice := ⟨10494510943, 10497956336, 33799648353, 33811293365, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 215338 := by decide +kernel

def plan : Schedule 10494510943 10497956336 33799648353 33811293365 :=
  .leaf slice bounds.1

end Direct300.S2904
