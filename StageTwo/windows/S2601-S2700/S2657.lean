import Direct300.Schedule

namespace Direct300.S2657

def slice : Slice := ⟨9641815100, 9645274294, 30923331027, 30934976036, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216200 := by decide +kernel

def plan : Schedule 9641815100 9645274294 30923331027 30934976036 :=
  .leaf slice bounds.1

end Direct300.S2657
