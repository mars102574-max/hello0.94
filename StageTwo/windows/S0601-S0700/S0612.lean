import Direct300.Schedule

namespace Direct300.S0612

def slice : Slice := ⟨2384339797, 2388039392, 7116875916, 7128507885, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 231225 := by decide +kernel

def plan : Schedule 2384339797 2388039392 7116875916 7128507885 :=
  .leaf slice bounds.1

end Direct300.S0612
