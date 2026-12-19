import Direct300.Schedule

namespace Direct300.S7320

def slice : Slice := ⟨25355111610, 25358419308, 85220883983, 85232527934, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206732 := by decide +kernel

def plan : Schedule 25355111610 25358419308 85220883983 85232527934 :=
  .leaf slice bounds.1

end Direct300.S7320
