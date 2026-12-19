import Direct300.Schedule

namespace Direct300.S1147

def slice : Slice := ⟨4331372080, 4334963223, 13339979660, 13351611629, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 224447 := by decide +kernel

def plan : Schedule 4331372080 4334963223 13339979660 13351611629 :=
  .leaf slice bounds.1

end Direct300.S1147
