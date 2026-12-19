import Direct300.Schedule

namespace Direct300.S1636

def slice : Slice := ⟨6073965747, 6077502183, 19033776398, 19045421412, 11645014⟩

theorem bounds : slice.Valid ∧ slice.pages = 221028 := by decide +kernel

def plan : Schedule 6073965747 6077502183 19033776398 19045421412 :=
  .leaf slice bounds.1

end Direct300.S1636
