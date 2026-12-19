import Direct300.Schedule

namespace Direct300.S2568

def slice : Slice := ⟨9333708980, 9337173492, 29886925187, 29898570196, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216532 := by decide +kernel

def plan : Schedule 9333708980 9337173492 29886925187 29898570196 :=
  .leaf slice bounds.1

end Direct300.S2568
