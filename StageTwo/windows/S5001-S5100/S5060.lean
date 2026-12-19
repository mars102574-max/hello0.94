import Direct300.Schedule

namespace Direct300.S5060

def slice : Slice := ⟨17823196894, 17826558152, 58905558327, 58917202275, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210079 := by decide +kernel

def plan : Schedule 17823196894 17826558152 58905558327 58917202275 :=
  .leaf slice bounds.1

end Direct300.S5060
