import Direct300.Schedule

namespace Direct300.S5609

def slice : Slice := ⟨19664309888, 19667656035, 65298086551, 65309730501, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209135 := by decide +kernel

def plan : Schedule 19664309888 19667656035 65298086551 65309730501 :=
  .leaf slice bounds.1

end Direct300.S5609
