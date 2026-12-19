import Direct300.Schedule

namespace Direct300.S5011

def slice : Slice := ⟨17658459443, 17661822135, 58335004808, 58346648756, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210169 := by decide +kernel

def plan : Schedule 17658459443 17661822135 58335004808 58346648756 :=
  .leaf slice bounds.1

end Direct300.S5011
