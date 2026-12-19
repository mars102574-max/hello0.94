import Direct300.Schedule

namespace Direct300.S6384

def slice : Slice := ⟨22250127995, 22253455343, 74322147340, 74333791290, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207960 := by decide +kernel

def plan : Schedule 22250127995 22253455343 74322147340 74333791290 :=
  .leaf slice bounds.1

end Direct300.S6384
