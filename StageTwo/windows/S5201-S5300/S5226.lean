import Direct300.Schedule

namespace Direct300.S5226

def slice : Slice := ⟨18380771592, 18384128100, 60838453929, 60850097876, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209782 := by decide +kernel

def plan : Schedule 18380771592 18384128100 60838453929 60850097876 :=
  .leaf slice bounds.1

end Direct300.S5226
