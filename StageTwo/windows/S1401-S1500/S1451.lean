import Direct300.Schedule

namespace Direct300.S1451

def slice : Slice := ⟨5417938479, 5421494553, 16879449654, 16891094665, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 222255 := by decide +kernel

def plan : Schedule 5417938479 5421494553 16879449654 16891094665 :=
  .leaf slice bounds.1

end Direct300.S1451
