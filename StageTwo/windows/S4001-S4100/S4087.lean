import Direct300.Schedule

namespace Direct300.S4087

def slice : Slice := ⟨14537735646, 14541128971, 47575694511, 47587339517, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 212083 := by decide +kernel

def plan : Schedule 14537735646 14541128971 47575694511 47587339517 :=
  .leaf slice bounds.1

end Direct300.S4087
