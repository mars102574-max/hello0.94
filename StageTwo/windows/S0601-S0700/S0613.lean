import Direct300.Schedule

namespace Direct300.S0613

def slice : Slice := ⟨2388039392, 2391738697, 7128507885, 7140139855, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 231207 := by decide +kernel

def plan : Schedule 2388039392 2391738697 7128507885 7140139855 :=
  .leaf slice bounds.1

end Direct300.S0613
