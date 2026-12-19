import Direct300.Schedule

namespace Direct300.S1259

def slice : Slice := ⟨4732962215, 4736541794, 14643607848, 14655252853, 11645005⟩

theorem bounds : slice.Valid ∧ slice.pages = 223724 := by decide +kernel

def plan : Schedule 4732962215 4736541794 14643607848 14655252853 :=
  .leaf slice bounds.1

end Direct300.S1259
