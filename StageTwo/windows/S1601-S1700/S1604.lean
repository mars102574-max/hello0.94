import Direct300.Schedule

namespace Direct300.S1604

def slice : Slice := ⟨5960746909, 5964286562, 18661136098, 18672781107, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 221229 := by decide +kernel

def plan : Schedule 5960746909 5964286562 18661136098 18672781107 :=
  .leaf slice bounds.1

end Direct300.S1604
