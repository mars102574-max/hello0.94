import Direct300.Schedule

namespace Direct300.S0333

def slice : Slice := ⟨1337645131, 1341465376, 3869603920, 3881264186, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 238766 := by decide +kernel

def plan : Schedule 1337645131 1341465376 3869603920 3881264186 :=
  .leaf slice bounds.1

end Direct300.S0333
