import Direct300.Schedule

namespace Direct300.S2491

def slice : Slice := ⟨9066756676, 9070225954, 28990259461, 29001904470, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216830 := by decide +kernel

def plan : Schedule 9066756676 9070225954 28990259461 29001904470 :=
  .leaf slice bounds.1

end Direct300.S2491
