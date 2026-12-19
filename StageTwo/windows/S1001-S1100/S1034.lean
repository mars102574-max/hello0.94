import Direct300.Schedule

namespace Direct300.S1034

def slice : Slice := ⟨3924595245, 3928203867, 12025567094, 12037199064, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 225539 := by decide +kernel

def plan : Schedule 3924595245 3928203867 12025567094 12037199064 :=
  .leaf slice bounds.1

end Direct300.S1034
