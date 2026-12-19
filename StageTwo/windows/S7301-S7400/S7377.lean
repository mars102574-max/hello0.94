import Direct300.Schedule

namespace Direct300.S7377

def slice : Slice := ⟨25543619325, 25546925915, 85884589101, 85896233049, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206662 := by decide +kernel

def plan : Schedule 25543619325 25546925915 85884589101 85896233049 :=
  .leaf slice bounds.1

end Direct300.S7377
