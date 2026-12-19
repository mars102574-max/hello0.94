import Direct300.Schedule

namespace Direct300.S6980

def slice : Slice := ⟨24229344089, 24232658591, 81261941187, 81273585134, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207157 := by decide +kernel

def plan : Schedule 24229344089 24232658591 81261941187 81273585134 :=
  .leaf slice bounds.1

end Direct300.S6980
