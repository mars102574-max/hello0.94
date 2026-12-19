import Direct300.Schedule

namespace Direct300.S2988

def slice : Slice := ⟨10783740176, 10787181164, 34777829149, 34789474158, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215062 := by decide +kernel

def plan : Schedule 10783740176 10787181164 34777829149 34789474158 :=
  .leaf slice bounds.1

end Direct300.S2988
