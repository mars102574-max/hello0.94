import Direct300.Schedule

namespace Direct300.S2097

def slice : Slice := ⟨7694656852, 7698153328, 24402125746, 24413770757, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 218530 := by decide +kernel

def plan : Schedule 7694656852 7698153328 24402125746 24413770757 :=
  .leaf slice bounds.1

end Direct300.S2097
