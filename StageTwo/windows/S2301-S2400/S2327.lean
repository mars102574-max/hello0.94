import Direct300.Schedule

namespace Direct300.S2327

def slice : Slice := ⟨8496922466, 8500402452, 27080477916, 27092122923, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 217500 := by decide +kernel

def plan : Schedule 8496922466 8500402452 27080477916 27092122923 :=
  .leaf slice bounds.1

end Direct300.S2327
