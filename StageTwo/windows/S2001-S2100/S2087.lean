import Direct300.Schedule

namespace Direct300.S2087

def slice : Slice := ⟨7659687910, 7663185147, 24285675652, 24297320661, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218578 := by decide +kernel

def plan : Schedule 7659687910 7663185147 24285675652 24297320661 :=
  .leaf slice bounds.1

end Direct300.S2087
