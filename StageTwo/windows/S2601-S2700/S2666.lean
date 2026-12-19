import Direct300.Schedule

namespace Direct300.S2666

def slice : Slice := ⟨9672945735, 9676404402, 31028136112, 31039781121, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216167 := by decide +kernel

def plan : Schedule 9672945735 9676404402 31028136112 31039781121 :=
  .leaf slice bounds.1

end Direct300.S2666
