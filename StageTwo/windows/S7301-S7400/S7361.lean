import Direct300.Schedule

namespace Direct300.S7361

def slice : Slice := ⟨25490711247, 25494018147, 85698285910, 85709929858, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206682 := by decide +kernel

def plan : Schedule 25490711247 25494018147 85698285910 85709929858 :=
  .leaf slice bounds.1

end Direct300.S7361
