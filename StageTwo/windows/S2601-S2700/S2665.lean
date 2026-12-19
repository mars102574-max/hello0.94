import Direct300.Schedule

namespace Direct300.S2665

def slice : Slice := ⟨9669487010, 9672945735, 31016491103, 31028136112, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216171 := by decide +kernel

def plan : Schedule 9669487010 9672945735 31016491103 31028136112 :=
  .leaf slice bounds.1

end Direct300.S2665
