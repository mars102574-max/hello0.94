import Direct300.Schedule

namespace Direct300.S6981

def slice : Slice := ⟨24232658591, 24235973074, 81273585134, 81285229086, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207156 := by decide +kernel

def plan : Schedule 24232658591 24235973074 81273585134 81285229086 :=
  .leaf slice bounds.1

end Direct300.S6981
