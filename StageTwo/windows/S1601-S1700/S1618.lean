import Direct300.Schedule

namespace Direct300.S1618

def slice : Slice := ⟨6010292832, 6013831069, 18824166231, 18835811240, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 221140 := by decide +kernel

def plan : Schedule 6010292832 6013831069 18824166231 18835811240 :=
  .leaf slice bounds.1

end Direct300.S1618
