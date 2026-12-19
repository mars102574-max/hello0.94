import Direct300.Schedule

namespace Direct300.S1108

def slice : Slice := ⟨4191201983, 4194798938, 12886332846, 12897964817, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 224810 := by decide +kernel

def plan : Schedule 4191201983 4194798938 12886332846 12897964817 :=
  .leaf slice bounds.1

end Direct300.S1108
